import Mathlib
import Theorems.Vojta
import Theorems.Bridge.ProjectiveLine
import Theorems.Bridge.ProjectiveLineHeights
import Lib.NumberField.Place.LogBound
import M16.Statement

/-!
# Homogeneous Binary-Form Radical Lower Bound via `Theorems.vojta_truncated` (`M16.VojtaHomog`)

Applies `Theorems.vojta_truncated` (`lsernau/abc-lean`) on `ℙ¹_ℚ` to the reduced divisor
`D = div(p(t)) + deg(p) * [∞]` (of degree `deg p`, without `[∞]` in its support since the
leading coefficient is nonzero!) evaluated at rational points `P = [x : y] ∈ ℙ¹(ℚ)` with
`IsCoprime x y`, proving the logarithmic Granville–Langevin bound:
```
  (d - 2 - ε) * log max(|x|, |y|) - C ≤ log (intRad (binaryFormEval f x y)).
```
-/

open scoped BigOperators
open AlgebraicGeometry Filter Height IsDedekindDomain IsLocalRing Module NumberField
open Polynomial Real SmoothProperVariety TopologicalSpace Theorems Theorems.Bridge
open FunctionField (partials)

noncomputable section

namespace M16

lemma intRad_pos (z : ℤ) : 0 < intRad z :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma natAbs_dvd_intRad_pow {z : ℤ} (hz : z ≠ 0) : z.natAbs ∣ (intRad z) ^ z.natAbs := by
  have hne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hlist : ∀ l : List ℕ, (∀ p ∈ l, p ∈ z.natAbs.primeFactors) →
      l.prod ∣ (intRad z) ^ l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.prod_cons, List.length_cons, pow_succ']
      exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (hl a List.mem_cons_self))
        (ih fun p hp => hl p (List.mem_cons_of_mem a hp))
  have hlen : z.natAbs.primeFactorsList.length ≤ z.natAbs := by
    have hpow : 2 ^ z.natAbs.primeFactorsList.length ≤ z.natAbs := by
      have h1 : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (hl a List.mem_cons_self)
            (ih fun p hp => hl p (List.mem_cons_of_mem a hp))
      calc 2 ^ z.natAbs.primeFactorsList.length
          ≤ z.natAbs.primeFactorsList.prod :=
            h1 _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
        _ = z.natAbs := Nat.prod_primeFactorsList hne
    exact le_trans Nat.lt_two_pow_self.le hpow
  have hstep1 : z.natAbs.primeFactorsList.prod ∣ (intRad z) ^ z.natAbs.primeFactorsList.length :=
    hlist z.natAbs.primeFactorsList fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,
        Nat.dvd_of_mem_primeFactorsList hp, hne⟩
  rw [Nat.prod_primeFactorsList hne] at hstep1
  exact hstep1.trans (pow_dvd_pow (intRad z) hlen)

lemma intRad_mul_le (a b : ℤ) : intRad (a * b) ≤ intRad a * intRad b := by
  have h0 : intRad 0 = 1 := by simp [intRad]
  by_cases ha : a = 0
  · subst ha; rw [zero_mul, h0, one_mul]; exact Nat.succ_le_of_lt (intRad_pos b)
  by_cases hb : b = 0
  · subst hb; rw [mul_zero, h0, mul_one]; exact Nat.succ_le_of_lt (intRad_pos a)
  unfold intRad
  rw [Int.natAbs_mul, Nat.primeFactors_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)]
  calc ∏ p ∈ a.natAbs.primeFactors ∪ b.natAbs.primeFactors, p
      ≤ (∏ p ∈ a.natAbs.primeFactors, p) * (∏ p ∈ b.natAbs.primeFactors, p) := by
        rw [← Finset.prod_union_inter]
        exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun _ hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)

lemma binaryFormEval_eq_scaleRoots (f : Polynomial ℤ) (x y : ℤ) :
    binaryFormEval f x y = (f.scaleRoots y).eval x := by
  unfold binaryFormEval
  simp [Polynomial.homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    MvPolynomial.eval_monomial, Finsupp.prod_fintype, Polynomial.eval_eq_sum_range,
    mul_assoc, mul_comm (x ^ _)]

lemma binaryFormEval_rat_eq_mul_eval_div (f : Polynomial ℤ) (x y : ℤ) (hy : y ≠ 0) :
    ((binaryFormEval f x y : ℤ) : ℚ) =
      (y : ℚ) ^ f.natDegree * (f.map (Int.castRingHom ℚ)).eval ((x : ℚ) / (y : ℚ)) := by
  rw [binaryFormEval_eq_scaleRoots]
  have h1 := Polynomial.scaleRoots_eval₂_mul (p := f) (Int.castRingHom ℚ) ((x : ℚ) / (y : ℚ)) y
  have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  simp only [Int.coe_castRingHom] at h1
  rw [mul_div_cancel₀ _ hyq] at h1
  have h2 : Polynomial.eval₂ (Int.castRingHom ℚ) (x : ℚ) (f.scaleRoots y) =
      (((f.scaleRoots y).eval x : ℤ) : ℚ) := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    push_cast
    simp only [Int.coe_castRingHom]
  have h3 : Polynomial.eval₂ (Int.castRingHom ℚ) ((x : ℚ) / (y : ℚ)) f =
      (f.map (Int.castRingHom ℚ)).eval ((x : ℚ) / (y : ℚ)) := by
    rw [Polynomial.eval_map]
  rw [← h2, ← h3, h1]

private lemma aeval_t_ne_zero {k : Type} [Field k] {V : SmoothProperVariety k} (L : LineCharts V)
    {p : Polynomial k} (hp : p ≠ 0) : Polynomial.aeval L.t p ≠ 0 :=
  fun h => L.transcendental ⟨p, hp, h⟩

/-- The effective reduced divisor `D_p = div(p(t)) + deg(p) * ∞` on `ℙ¹_k` (supported strictly at
the finite zeroes of `p`, NOT at `[∞]`). -/
private def polyZeroDivisor {k : Type} [Field k] {V : SmoothProperVariety k} (L : LineCharts V)
    (p : Polynomial k) (hp : p ≠ 0) : V.Divisor :=
  L.divisor (Polynomial.aeval L.t p) (aeval_t_ne_zero L hp) (p.natDegree : ℤ)

private lemma derivation_aeval_eq_derivative {k : Type*} [CommRing k] {A : Type*} [CommRing A]
    [Algebra k A] (δ : Derivation k A A) {a : A} (ha : δ a = 1) (q : Polynomial k) :
    δ (Polynomial.aeval a q) = Polynomial.aeval a q.derivative := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, Polynomial.derivative_add, map_add, ihp, ihq]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    rw [← Algebra.smul_def, δ.map_smul, δ.leibniz_pow, ha, smul_eq_mul, mul_one, Algebra.smul_def]
    simp [Algebra.smul_def, mul_comm, mul_left_comm, mul_assoc]

private lemma aeval_div_pow_eq_aeval_reverse {k : Type*} [Field k] {K : Type*} [Field K]
    [Algebra k K] (p : Polynomial k) {t : K} (ht : t ≠ 0) :
    Polynomial.aeval t p / t ^ p.natDegree = Polynomial.aeval t⁻¹ p.reverse := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range' (n := p.natDegree + 1)
    (Nat.lt_succ_of_le (by rw [Polynomial.reverse]; simpa using Polynomial.natDegree_reflect_le (N := p.natDegree) (p := p)))]
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun i _ => p.natDegree - i)
    (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h => by
      have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
    (fun j hj => ⟨p.natDegree - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
      by have := Finset.mem_range.mp hj; omega⟩)
    (fun i hi => ?_)
  have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hrev : p.reverse.coeff (p.natDegree - i) = p.coeff i := by
    have h := Polynomial.coeff_reverse p (p.natDegree - i)
    rw [revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hi_le] at h
    exact h
  rw [hrev, Algebra.smul_def, Algebra.smul_def, inv_pow, mul_div_assoc]
  congr 1
  rw [div_eq_mul_inv, ← zpow_natCast t i, ← zpow_natCast t p.natDegree, ← zpow_neg,
    ← zpow_add₀ ht, ← zpow_natCast t (p.natDegree - i), ← zpow_neg]
  congr 1; omega

private theorem isNormalCrossings_polyZeroDivisor {k : Type} [Field k] [CharZero k]
    {V : SmoothProperVariety k} (L : LineCharts V)
    {p : Polynomial k} (hsqf : Squarefree p) :
    (polyZeroDivisor L p hsqf.ne_zero).IsNormalCrossings := by
  have hp : p ≠ 0 := hsqf.ne_zero
  intro x _
  let i : Fin V.dim := ⟨0, L.dim_eq ▸ one_pos⟩
  let ι : V.X.presheaf.stalk x ≃+* localRing x := stalkEquivLocalRing x
  have hnoeth := isNoetherianRing_of_ringEquiv _ ι
  let 𝔪 := maximalIdeal (localRing x)
  by_cases hx : x ∈ L.U.1
  · rw [polyZeroDivisor, L.eqn_of_mem hx]
    have hz := isLocalCoordinates_localRing_const L.coordinates hx
    let a : localRing x := ⟨L.t, L.mem_iff.1 hx⟩
    let h : localRing x := Polynomial.aeval a p
    have hval : algebraMap (V.X.presheaf.stalk x) V.K (ι.symm h) = Polynomial.aeval L.t p := by
      have h1 : (h : V.K) = Polynomial.aeval L.t p := by
        change (localRing x).val (Polynomial.aeval a p) = _
        rw [← Polynomial.aeval_algHom_apply]
        rfl
      exact (congrArg Subtype.val (ι.apply_symm_apply h)).trans h1
    refine ⟨ι.symm h, hval, ?_⟩
    suffices HasNormalCrossings h from this.map ι.symm Associated.rfl
    refine hasNormalCrossings_of_notMem_sq fun mem_sq => ?_
    let δ : Derivation k (localRing x) (localRing x) :=
      (partials k (fun _ : Fin V.dim => L.t) i).restrictSubalgebra (localRing x) fun _ => hz.partials_mem i
    have hδa : δ a = 1 := Subtype.ext ((hz.basis.1.partials_apply i i).trans (ite_eq_left rfl))
    have hδh : δ h = Polynomial.aeval a p.derivative := derivation_aeval_eq_derivative δ hδa p
    have hder_mem : Polynomial.aeval a p.derivative ∈ 𝔪 := by
      simpa only [hδh, pow_one] using δ.apply_mem_pow 𝔪 1 mem_sq
    have hsep : p.Separable := (PerfectField.separable_iff_squarefree (g := p)).2 hsqf
    obtain ⟨u, v, huv⟩ := hsep
    have h1 : (1 : localRing x) =
        Polynomial.aeval a u * h + Polynomial.aeval a v * Polynomial.aeval a p.derivative := by
      have := congrArg (Polynomial.aeval a) huv
      simpa [h, map_add, map_mul, map_one] using this.symm
    exact 𝔪.one_notMem <| h1 ▸
      add_mem (𝔪.mul_mem_left _ (Ideal.pow_le_self two_ne_zero mem_sq))
        (𝔪.mul_mem_left _ hder_mem)
  · rw [polyZeroDivisor, L.eqn_of_notMem hx]
    have hx' : x ∈ L.U'.1 := L.covers hx
    let s : localRing x := ⟨L.t⁻¹, L.mem_iff'.1 hx'⟩
    have hs_mem : s ∈ 𝔪 := by
      rw [mem_maximalIdeal]
      intro hunit
      apply hx
      rw [L.mem_iff]
      have hinv : IsUnitIn (localRing x) L.t⁻¹ := isUnitIn_iff_isUnit.2 hunit
      simpa using hinv.inv_mem
    let rev : localRing x := Polynomial.aeval s p.reverse
    have hrev_unit : IsUnit rev := by
      by_contra hnu
      have hrev_mem : rev ∈ 𝔪 := (mem_maximalIdeal rev).2 hnu
      have hsplit : p.reverse = Polynomial.C p.leadingCoeff + Polynomial.X * p.reverse.divX := by
        have h := Polynomial.divX_mul_X_add p.reverse
        rw [Polynomial.coeff_zero_reverse] at h
        rw [mul_comm]; linear_combination -h
      have hrev_eq : rev = algebraMap k (localRing x) p.leadingCoeff + s * Polynomial.aeval s p.reverse.divX := by
        dsimp only [rev]
        conv_lhs => rw [hsplit]
        simp [map_add, map_mul]
      have hlc_mem : algebraMap k (localRing x) p.leadingCoeff ∈ 𝔪 := by
        have h1 : algebraMap k (localRing x) p.leadingCoeff = rev - s * Polynomial.aeval s p.reverse.divX := by
          linear_combination -hrev_eq
        rw [h1]
        exact sub_mem hrev_mem (𝔪.mul_mem_right _ hs_mem)
      have hlc_unit : IsUnit (algebraMap k (localRing x) p.leadingCoeff) :=
        (Polynomial.leadingCoeff_ne_zero.mpr hp).isUnit.map (algebraMap k (localRing x))
      exact (mem_maximalIdeal _).1 hlc_mem hlc_unit
    have hval : algebraMap (V.X.presheaf.stalk x) V.K (ι.symm rev) =
        Polynomial.aeval L.t p / L.t ^ (p.natDegree : ℤ) := by
      rw [zpow_natCast, aeval_div_pow_eq_aeval_reverse p L.t_ne_zero]
      have h1 : (rev : V.K) = Polynomial.aeval L.t⁻¹ p.reverse := by
        change (localRing x).val (Polynomial.aeval s p.reverse) = _
        rw [← Polynomial.aeval_algHom_apply]; rfl
      exact (congrArg Subtype.val (ι.apply_symm_apply rev)).trans h1
    refine ⟨ι.symm rev, hval, ?_⟩
    suffices HasNormalCrossings rev from this.map ι.symm Associated.rfl
    refine hasNormalCrossings_of_notMem_sq fun mem_sq => ?_
    exact (mem_maximalIdeal rev).1 (Ideal.pow_le_self two_ne_zero mem_sq) hrev_unit

private lemma abs_finite_natCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    (Place.finite v).abs (n : ℚ) ≤ 1 := by
  have hna := Place.isNonarchimedean_abs_finite v
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (hna _ _).trans (max_le ih (by simp))

private lemma abs_finite_intCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    (Place.finite v).abs (z : ℚ) ≤ 1 := by
  rcases Int.natAbs_eq z with h | h
  · have hq : (z : ℚ) = (z.natAbs : ℚ) := by rw [← Int.cast_natCast]; exact congrArg Int.cast h
    rw [hq]; exact abs_finite_natCast_le_one v z.natAbs
  · have hq : (z : ℚ) = -(z.natAbs : ℚ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg Int.cast h
    rw [hq, map_neg_eq_map]; exact abs_finite_natCast_le_one v z.natAbs

lemma rat_num_den_of_coprime {x y : ℤ} (hcop : IsCoprime x y) (hy : y ≠ 0) :
    (((x : ℚ) / (y : ℚ)).num.natAbs = x.natAbs) ∧ (((x : ℚ) / (y : ℚ)).den = y.natAbs) := by
  set q : ℚ := (x : ℚ) / (y : ℚ)
  have hqy : q * (y : ℚ) = (x : ℚ) := div_mul_cancel₀ _ (by exact_mod_cast hy)
  have hmul_q : (q.num : ℚ) * (y : ℚ) = (x : ℚ) * (q.den : ℚ) := by
    have hqd : q * (q.den : ℚ) = (q.num : ℚ) := by exact_mod_cast q.mul_den_eq_num
    linear_combination (y : ℚ) * hqd.symm + (q.den : ℚ) * hqy
  have hmul_z : q.num * y = x * (q.den : ℤ) := by exact_mod_cast hmul_q
  have hmul_n : q.num.natAbs * y.natAbs = x.natAbs * q.den := by
    have := congrArg Int.natAbs hmul_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hcop_xy : x.natAbs.Coprime y.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have hcop_q : q.num.natAbs.Coprime q.den := q.reduced
  have hdvd1 : q.den ∣ y.natAbs := by
    have : q.den ∣ q.num.natAbs * y.natAbs := ⟨x.natAbs, by linarith⟩
    exact hcop_q.symm.dvd_of_dvd_mul_left this
  have hdvd2 : y.natAbs ∣ q.den := by
    have : y.natAbs ∣ x.natAbs * q.den := ⟨q.num.natAbs, by linarith⟩
    exact hcop_xy.symm.dvd_of_dvd_mul_left this
  have hden_eq : q.den = y.natAbs := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum_eq : q.num.natAbs = x.natAbs := by
    rw [hden_eq] at hmul_n
    exact Nat.eq_of_mul_eq_mul_right (Int.natAbs_pos.mpr hy) hmul_n
  exact ⟨hnum_eq, hden_eq⟩

/-- **Logarithmic Granville–Langevin bound via `Theorems.vojta_truncated` on `ℙ¹_ℚ`**:
for any `f ∈ ℤ[X]` squarefree over `ℚ` of degree `d ≥ 3` and any `ε > 0`, there exists `C ≥ 0`
such that for all coprime `(x, y) ∈ ℤ²` with `binaryFormEval f x y ≠ 0`,
`(d - 2 - ε) * log max(|x|, |y|) - C ≤ log (intRad (binaryFormEval f x y))`. -/
theorem vojta_binary_form_radical_bound
    (f : Polynomial ℤ) (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) (_hdeg3 : 3 ≤ f.natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℤ, IsCoprime x y → binaryFormEval f x y ≠ 0 →
      ((f.natDegree : ℝ) - 2 - ε) * Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) - C ≤
        Real.log (intRad (binaryFormEval f x y) : ℝ) := by
  let p : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hp_ne : p ≠ 0 := hsqf.ne_zero
  have hp_deg : p.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int f
  let d : ℕ := p.natDegree
  obtain ⟨V, ⟨L⟩⟩ := exists_lineCharts ℚ
  let Kdiv : V.Divisor := L.infinity (-2)
  let Ddiv : V.Divisor := polyZeroDivisor L p hp_ne
  let Adiv : V.Divisor := L.infinity 1
  have hK_can : Kdiv.IsCanonical := ⟨_, L.isDivisorOf_wedge⟩
  have hD_nc : Ddiv.IsNormalCrossings := isNormalCrossings_polyZeroDivisor L hsqf
  have hA_big : Adiv.IsBig := L.isBig_infinity
  obtain ⟨Z, hZ_ne, hZ_sup, hVojta⟩ :=
    Theorems.vojta_truncated V hK_can hD_nc hA_big hε 1
  obtain ⟨lK, hlK⟩ := exists_isWeilFunction Kdiv
  obtain ⟨lD, hlD⟩ := exists_isWeilFunction Ddiv
  obtain ⟨lA, hlA⟩ := exists_isWeilFunction Adiv
  obtain ⟨C_V, hCV⟩ := hVojta ∅ lK lD lA hlK hlD hlA
  obtain ⟨CK, hCK⟩ := L.exists_abs_height_sub_le hlK
  obtain ⟨CD, hCD⟩ := L.exists_abs_height_sub_le hlD
  obtain ⟨CA, hCA⟩ := L.exists_abs_height_sub_le hlA
  obtain ⟨ND, hND⟩ := L.exists_abs_normalised_sub_le hlD
  have hZ_bound : ∃ HZ : ℝ, ∀ P : V.Point ℚ,
      P.pt ∈ L.U.1 → P.pt ∈ (Z : Set V.X) → absLogHeight₁ (P.value L.t) ≤ HZ := by
    have hη_not : genericPoint V.X ∉ (Z : Set V.X) := by
      intro hmem
      apply hZ_ne
      ext pt
      simp only [Closeds.coe_top, Set.mem_univ, iff_true]
      have hcl : closure {genericPoint V.X} ⊆ (Z : Set V.X) :=
        Z.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmem)
      rw [genericPoint_spec V.X] at hcl
      exact hcl (Set.mem_univ pt)
    have hopen : IsOpen ((Z : Set V.X)ᶜ ∩ L.U.1) := Z.isClosed.isOpen_compl.inter L.U.1.isOpen
    have hη_mem : genericPoint V.X ∈ (Z : Set V.X)ᶜ ∩ L.U.1 := ⟨hη_not, L.genericPoint_mem⟩
    obtain ⟨f_sec, hf_sub, hf_mem⟩ := L.U.2.exists_basicOpen_le
      (V := ⟨(Z : Set V.X)ᶜ ∩ L.U.1, hopen⟩) ⟨genericPoint V.X, hη_mem⟩ L.genericPoint_mem
    let fK : V.K := V.X.presheaf.germ L.U.1 (genericPoint V.X) L.genericPoint_mem f_sec
    have hfK_mem : ∀ pt ∈ L.U.1, fK ∈ localRing pt := fun pt hpt => germ_mem_localRing hpt f_sec
    obtain ⟨g, hg_eq⟩ : ∃ g : Polynomial ℚ, @Polynomial.aeval ℚ V.K _ _ V.algebra L.t g = fK := by
      simpa [Algebra.adjoin_singleton_eq_range_aeval] using (L.coordinates fK).1 hfK_mem
    have hfK_ne : fK ≠ 0 := ((isUnitIn_germ_iff L.genericPoint_mem f_sec).2 hf_mem).ne_zero
    have hg_ne : g ≠ 0 := fun h0 => hfK_ne (by rw [h0, map_zero] at hg_eq; exact hg_eq.symm)
    let S : Finset ℚ := g.roots.toFinset
    refine ⟨if hne : S.Nonempty then S.sup' hne (fun r => absLogHeight₁ r) else 0, fun P hPU hPZ => ?_⟩
    have hnot_basic : P.pt ∉ V.X.basicOpen f_sec := fun hb => (hf_sub hb).1 hPZ
    have hnot_unit : ¬ IsUnitIn (localRing P.pt) fK := fun hu =>
      hnot_basic ((isUnitIn_germ_iff hPU f_sec).1 hu)
    have hval0 : P.value fK = 0 := by
      by_contra hne
      exact hnot_unit ((isUnitIn_iff_value_ne_zero (hfK_mem P.pt hPU)).2 hne)
    rw [← hg_eq, value_aeval (L.mem_iff.1 hPU) g] at hval0
    have hmem : P.value L.t ∈ S := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg_ne, Polynomial.IsRoot.def]
      simpa [Polynomial.aeval_def] using hval0
    split_ifs with hne
    · exact Finset.le_sup' (fun r => absLogHeight₁ r) hmem
    · exact absurd ⟨P.value L.t, hmem⟩ hne
  obtain ⟨HZ, hHZ⟩ := hZ_bound
  let C_exc : ℝ := max 0 (((f.natDegree : ℝ) - 2 - ε) * max 0 HZ)
  let C_main : ℝ := CK + CD + ε * CA + C_V + 2 * Real.log ((ND : ℕ) : ℝ)
  let C_all : ℝ := max 0 (max C_exc C_main)
  refine ⟨C_all, le_max_left _ _, fun x y hcop hFxy_ne => ?_⟩
  have hrad_nn : 0 ≤ Real.log (intRad (binaryFormEval f x y) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast intRad_pos (binaryFormEval f x y))
  -- Handle `y = 0` immediately: `IsCoprime x 0 ⇒ |x| = 1`, so `max(|x|, |y|) = 1` and `log 1 = 0`
  by_cases hy0 : y = 0
  · subst hy0
    have hx_unit : IsUnit x := isCoprime_zero_right.mp hcop
    have hx1 : x.natAbs = 1 := by
      rcases Int.isUnit_iff.mp hx_unit with rfl | rfl <;> rfl
    rw [hx1, Int.natAbs_zero, max_eq_left (by omega : 0 ≤ 1), Nat.cast_one, Real.log_one, mul_zero]
    have : 0 ≤ C_all := le_max_left _ _
    linarith
  -- Main case: `y ≠ 0`, evaluate on `ℙ¹_ℚ` at `q = x / y`
  let q : ℚ := (x : ℚ) / (y : ℚ)
  obtain ⟨P, hPU, hPq⟩ := L.exists_value_eq (F := ℚ) q
  have hmax_ge1 : 1 ≤ max x.natAbs y.natAbs :=
    le_max_of_le_right (Int.natAbs_pos.mpr hy0)
  have hlogH_nn : 0 ≤ Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hmax_ge1)
  have hheight_q : absLogHeight₁ q = Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) := by
    have h1 := absLogHeight₁_ratCast (K := ℚ) q
    simp only [Rat.cast_id] at h1
    have ⟨hnum, hden⟩ := rat_num_den_of_coprime hcop hy0
    rw [h1, hnum, hden, Nat.cast_max]
  by_cases hPZ : P.pt ∈ (Z : Set V.X)
  · have hq_le := hHZ P hPU hPZ
    rw [hPq, hheight_q] at hq_le
    have h1 : ((f.natDegree : ℝ) - 2 - ε) * Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) ≤ C_exc := by
      by_cases hc : 0 ≤ (f.natDegree : ℝ) - 2 - ε
      · exact (mul_le_mul_of_nonneg_left (hq_le.trans (le_max_right 0 HZ)) hc).trans (le_max_right _ _)
      · push Not at hc
        exact (mul_nonpos_of_nonpos_of_nonneg hc.le hlogH_nn).trans (le_max_left _ _)
    have hle : C_exc ≤ C_all := (le_max_left C_exc C_main).trans (le_max_right _ _)
    linarith
  have hP_offD : P.pt ∉ Ddiv.support := fun h => hPZ (hZ_sup (.inl (.inr h)))
  have hP_offK : P.pt ∉ Kdiv.support := fun h => hPZ (hZ_sup (.inl (.inl h)))
  have hP_offA : P.pt ∉ Adiv.support := fun h => hPZ (hZ_sup (.inr h))
  have hV := hCV ℚ (by simp) P hPZ
  have hHK := hCK ℚ P hPU hP_offK
  have hHD := hCD ℚ P hPU hP_offD
  have hHA := hCA ℚ P hPU hP_offA
  rw [hPq, hheight_q] at hHK hHD hHA
  let N : ℤ := binaryFormEval f x y
  let R : ℕ := intRad N
  have hR_pos : 0 < R := intRad_pos N
  have hval_p : P.value (@Polynomial.aeval ℚ V.K _ _ V.algebra L.t p) =
      (N : ℚ) / (y : ℚ) ^ d := by
    rw [value_aeval (L.mem_iff.1 hPU) p, hPq]
    have heq := binaryFormEval_rat_eq_mul_eval_div f x y hy0
    have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy0
    have hpow_ne : (y : ℚ) ^ f.natDegree ≠ 0 := pow_ne_zero _ hyq
    rw [show d = f.natDegree from hp_deg]
    dsimp only [N, p, q]
    simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    exact (eq_div_iff hpow_ne).mpr (by rw [mul_comm]; exact heq.symm)
  have htrunc_le : lD.truncatedCount P ∅ ≤ Real.log (R : ℝ) + 2 * Real.log ((ND : ℕ) : ℝ) := by
    have hclose := hND ℚ P hPU hP_offD
    simp only [hPq, hval_p] at hclose
    have hpt : ∀ w : Place ℚ,
        min (lD.normalised P w) w.valueGroupStep ≤
          max 0 (-Real.log (w.abs (R : ℚ))) + |Real.log (w.abs ((ND : ℕ) : ℚ))| := by
      intro w
      have hcw := hclose w
      cases w with
      | infinite v =>
        have hstep0 : (Place.infinite v).valueGroupStep = 0 := Place.valueGroupStep_infinite v
        have hLHS : min (lD.normalised P (.infinite v)) (Place.infinite v).valueGroupStep ≤ 0 := by
          rw [hstep0]; exact min_le_right _ _
        have h1 : 0 ≤ max 0 (-Real.log ((Place.infinite v).abs (R : ℚ))) := le_max_left _ _
        have h2 : 0 ≤ |Real.log ((Place.infinite v).abs ((ND : ℕ) : ℚ))| := abs_nonneg _
        linarith
      | finite v =>
        set w := Place.finite v
        have hstep_pos : 0 < w.valueGroupStep := Place.valueGroupStep_finite_pos v
        have hND_le1 : w.abs ((ND : ℕ) : ℚ) ≤ 1 := abs_finite_natCast_le_one v _
        have hND_pos : 0 < w.abs ((ND : ℕ) : ℚ) := w.abs.pos (Nat.cast_ne_zero.mpr ND.ne_zero)
        by_cases hND1 : w.abs ((ND : ℕ) : ℚ) = 1
        · -- Exact cancellation of `d * log⁺ |x / y|_w + d * log |y|_w = 0` via `IsCoprime x y`
          have hexact : lD.normalised P w =
              ((d : ℤ) : ℝ) * log⁺ (w.abs q) - Real.log (w.abs ((N : ℚ) / (y : ℚ) ^ d)) := by
            rw [hND1, Real.log_one, abs_zero] at hcw
            exact sub_eq_zero.mp (abs_nonpos_iff.mp hcw)
          have hN_pos_w : 0 < w.abs (N : ℚ) := w.abs.pos (by exact_mod_cast hFxy_ne)
          have hy_pos_w : 0 < w.abs (y : ℚ) := w.abs.pos (by exact_mod_cast hy0)
          have hlog_div : Real.log (w.abs ((N : ℚ) / (y : ℚ) ^ d)) =
              Real.log (w.abs (N : ℚ)) - (d : ℝ) * Real.log (w.abs (y : ℚ)) := by
            rw [map_div₀, map_pow, Real.log_div hN_pos_w.ne' (pow_pos hy_pos_w d).ne', Real.log_pow]
          have hcancel_poslog : log⁺ (w.abs q) + Real.log (w.abs (y : ℚ)) = 0 := by
            have hx_le1 : w.abs (x : ℚ) ≤ 1 := abs_finite_intCast_le_one v x
            have hy_le1 : w.abs (y : ℚ) ≤ 1 := abs_finite_intCast_le_one v y
            by_cases hy1 : w.abs (y : ℚ) = 1
            · have hq_le1 : w.abs q ≤ 1 := by
                dsimp only [q]; rw [map_div₀, hy1, div_one]; exact hx_le1
              have hpl : log⁺ (w.abs q) = 0 :=
                (Real.posLog_eq_zero_iff _).2 (by rw [abs_of_nonneg (w.abs.nonneg q)]; exact hq_le1)
              rw [hpl, hy1, Real.log_one, add_zero]
            · have hy_lt1 : w.abs (y : ℚ) < 1 := lt_of_le_of_ne hy_le1 hy1
              -- Since `IsCoprime x y`, `a * x + b * y = 1` forces `w.abs x = 1`
              have hx1 : w.abs (x : ℚ) = 1 := by
                obtain ⟨u, v', huv⟩ := hcop
                have hq1 : (u : ℚ) * (x : ℚ) + (v' : ℚ) * (y : ℚ) = 1 := by exact_mod_cast huv
                have hna := Place.isNonarchimedean_abs_finite v
                have h1le : (1 : ℝ) ≤ max (w.abs ((u : ℚ) * (x : ℚ))) (w.abs ((v' : ℚ) * (y : ℚ))) := by
                  have h := hna ((u : ℚ) * (x : ℚ)) ((v' : ℚ) * (y : ℚ))
                  rw [hq1, map_one] at h
                  exact h
                have hvy_lt1 : w.abs ((v' : ℚ) * (y : ℚ)) < 1 := by
                  rw [map_mul]
                  have hv_le1 : w.abs (v' : ℚ) ≤ 1 := abs_finite_intCast_le_one v v'
                  calc w.abs (v' : ℚ) * w.abs (y : ℚ) ≤ 1 * w.abs (y : ℚ) :=
                        mul_le_mul_of_nonneg_right hv_le1 hy_pos_w.le
                    _ < 1 := by linarith
                have hux_ge1 : 1 ≤ w.abs ((u : ℚ) * (x : ℚ)) := by
                  rcases le_max_iff.mp h1le with h | h
                  · exact h
                  · linarith
                have hu_le1 : w.abs (u : ℚ) ≤ 1 := abs_finite_intCast_le_one v u
                have hx_ge1 : 1 ≤ w.abs (x : ℚ) := by
                  rw [map_mul] at hux_ge1
                  have : w.abs (u : ℚ) * w.abs (x : ℚ) ≤ 1 * w.abs (x : ℚ) :=
                    mul_le_mul_of_nonneg_right hu_le1 (w.abs.nonneg _)
                  linarith
                exact le_antisymm hx_le1 hx_ge1
              have hq_eq : w.abs q = (w.abs (y : ℚ))⁻¹ := by
                dsimp only [q]; rw [map_div₀, hx1, one_div]
              have hq_ge1 : 1 ≤ w.abs q := by
                rw [hq_eq]
                exact (one_le_inv₀ hy_pos_w).mpr hy_le1
              rw [Real.posLog_eq_log (by rw [abs_of_nonneg (w.abs.nonneg q)]; exact hq_ge1),
                hq_eq, Real.log_inv, neg_add_cancel]
          have hnorm_eq : lD.normalised P w = -Real.log (w.abs (N : ℚ)) := by
            rw [hexact, hlog_div]
            have hd_cast : ((d : ℤ) : ℝ) = (d : ℝ) := Int.cast_natCast d
            rw [hd_cast]
            linear_combination (d : ℝ) * hcancel_poslog
          rw [hnorm_eq]
          have hR_le1 : w.abs (R : ℚ) ≤ 1 := abs_finite_natCast_le_one v R
          have hR_pos_w : 0 < w.abs (R : ℚ) := w.abs.pos (Nat.cast_ne_zero.mpr hR_pos.ne')
          by_cases hR1 : w.abs (R : ℚ) < 1
          · have hstep_le : w.valueGroupStep ≤ -Real.log (w.abs (R : ℚ)) :=
              w.valueGroupStep_le (neg_mem (w.log_abs_mem _)) (neg_pos.mpr (Real.log_neg hR_pos_w hR1))
            have h1 : min (-Real.log (w.abs (N : ℚ))) w.valueGroupStep ≤ w.valueGroupStep := min_le_right _ _
            have h2 : -Real.log (w.abs (R : ℚ)) ≤ max 0 (-Real.log (w.abs (R : ℚ))) := le_max_right _ _
            have h3 : 0 ≤ |Real.log (w.abs ((ND : ℕ) : ℚ))| := abs_nonneg _
            linarith
          · have hR_eq1 : w.abs (R : ℚ) = 1 := le_antisymm hR_le1 (not_lt.mp hR1)
            obtain ⟨c, hc⟩ := natAbs_dvd_intRad_pow hFxy_ne
            have hmul : w.abs (N.natAbs : ℚ) * w.abs (c : ℚ) = 1 := by
              have hq_eq : (N.natAbs : ℚ) * (c : ℚ) = (R : ℚ) ^ N.natAbs := by exact_mod_cast hc.symm
              rw [← map_mul, hq_eq, map_pow, hR_eq1, one_pow]
            have hN_nat_le : w.abs (N.natAbs : ℚ) ≤ 1 := abs_finite_natCast_le_one v _
            have hN_nat_nn : 0 ≤ w.abs (N.natAbs : ℚ) := w.abs.nonneg _
            have hc_le : w.abs (c : ℚ) ≤ 1 := abs_finite_natCast_le_one v _
            have hc_nn : 0 ≤ w.abs (c : ℚ) := w.abs.nonneg _
            have hN_nat_eq1 : w.abs (N.natAbs : ℚ) = 1 := by nlinarith
            have hN_eq1 : w.abs (N : ℚ) = 1 := by
              cases Int.natAbs_eq N with
              | inl h =>
                have h1 : (N : ℚ) = (N.natAbs : ℚ) := by
                  rw [← Int.cast_natCast]; exact congrArg (Int.cast (R := ℚ)) h
                rwa [h1]
              | inr h =>
                have h1 : (N : ℚ) = -(N.natAbs : ℚ) := by
                  rw [← Int.cast_natCast, ← Int.cast_neg]; exact congrArg (Int.cast (R := ℚ)) h
                rw [h1, w.abs.map_neg]; exact hN_nat_eq1
            rw [hN_eq1, Real.log_one, neg_zero, min_eq_left hstep_pos.le]
            have h1 : 0 ≤ max 0 (-Real.log (w.abs (R : ℚ))) := le_max_left _ _
            have h2 : 0 ≤ |Real.log (w.abs ((ND : ℕ) : ℚ))| := abs_nonneg _
            linarith
        · have hND_lt1 : w.abs ((ND : ℕ) : ℚ) < 1 := lt_of_le_of_ne hND_le1 hND1
          have hstep_le : w.valueGroupStep ≤ |Real.log (w.abs ((ND : ℕ) : ℚ))| := by
            have hpos := neg_pos.mpr (Real.log_neg hND_pos hND_lt1)
            have h1 := w.valueGroupStep_le (neg_mem (w.log_abs_mem _)) hpos
            rwa [abs_of_neg (Real.log_neg hND_pos hND_lt1)]
          have h1 : min (lD.normalised P w) w.valueGroupStep ≤ w.valueGroupStep := min_le_right _ _
          have h2 : 0 ≤ max 0 (-Real.log (w.abs (R : ℚ))) := le_max_left _ _
          linarith
    rw [lD.truncatedCount_eq_placeAverage]
    simp only [Finset.notMem_empty, not_false_eq_true, Set.ofPred_true, Set.indicator_univ]
    have hfun : (fun w : Place ℚ => max 0 (-Real.log (w.abs (R : ℚ)))) =
        fun w : Place ℚ => log⁺ (w.abs ((R : ℚ)⁻¹)) := by
      ext w; rw [map_inv₀, posLog_apply, Real.log_inv]
    have havg_R : placeAverage (fun w : Place ℚ => max 0 (-Real.log (w.abs (R : ℚ)))) = Real.log (R : ℝ) := by
      rw [hfun, ← absLogHeight₁_eq_placeAverage, absLogHeight₁_inv]
      have h1 := absLogHeight₁_ratCast (K := ℚ) (R : ℚ)
      simp only [Rat.cast_id] at h1
      rw [h1, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.cast_one,
        max_eq_left (by exact_mod_cast hR_pos : (1 : ℝ) ≤ (R : ℝ))]
    have havg_ND : placeAverage (fun w : Place ℚ => |Real.log (w.abs ((ND : ℕ) : ℚ))|) =
        2 * Real.log ((ND : ℕ) : ℝ) := NumberField.Place.placeAverage_abs_log_abs_natCast ND
    have hfin_norm : Function.HasFiniteSupport (lD.normalised P) :=
      hasFiniteSupport_normalised hlD hP_offD
    have hfin_min : Function.HasFiniteSupport (fun w : Place ℚ => min (lD.normalised P w) w.valueGroupStep) :=
      hfin_norm.subset fun w hw => by intro h0; exact hw (by simp [h0, w.valueGroupStep_nonneg])
    have hfin_R : Function.HasFiniteSupport (fun w : Place ℚ => max 0 (-Real.log (w.abs (R : ℚ)))) :=
      hfun ▸ by fun_prop
    have hfin_ND : Function.HasFiniteSupport (fun w : Place ℚ => |Real.log (w.abs ((ND : ℕ) : ℚ))|) := by
      fun_prop
    have hfin_sum : Function.HasFiniteSupport
        (fun w : Place ℚ => max 0 (-Real.log (w.abs (R : ℚ))) + |Real.log (w.abs ((ND : ℕ) : ℚ))|) :=
      (hfin_R.union hfin_ND).subset fun w hw => by
        by_contra h; rw [Set.mem_union, not_or] at h
        exact hw (by simp [Function.notMem_support.mp h.1, Function.notMem_support.mp h.2])
    calc placeAverage (fun w : Place ℚ => min (lD.normalised P w) w.valueGroupStep)
        ≤ placeAverage (fun w : Place ℚ =>
            max 0 (-Real.log (w.abs (R : ℚ))) + |Real.log (w.abs ((ND : ℕ) : ℚ))|) :=
          placeAverage_mono hpt hfin_min hfin_sum
      _ = Real.log (R : ℝ) + 2 * Real.log ((ND : ℕ) : ℝ) := by
          rw [placeAverage_add hfin_R hfin_ND, havg_R, havg_ND]
  have hrootQ : Real.log (rootDiscr ℚ) = 0 := by simp [rootDiscr]
  rw [hrootQ, add_zero] at hV
  have hHK_lb : -2 * Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) - CK ≤ lK.height P := by
    have := (abs_le.mp hHK).1
    simp only [Int.cast_neg, Int.cast_ofNat] at this
    linarith
  have hHD_lb : (f.natDegree : ℝ) * Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) - CD ≤ lD.height P := by
    have := (abs_le.mp hHD).1
    have hd_r : ((d : ℤ) : ℝ) = (f.natDegree : ℝ) := by
      dsimp only [d]; rw [hp_deg]; push_cast; rfl
    rw [hd_r] at this; linarith
  have hHA_ub : lA.height P ≤ Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) + CA := by
    have := (abs_le.mp hHA).2
    simp only [Int.cast_one, one_mul] at this
    linarith
  have hεHA : ε * lA.height P ≤ ε * (Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) + CA) :=
    mul_le_mul_of_nonneg_left hHA_ub hε.le
  have hle : C_main ≤ C_all := (le_max_right C_exc C_main).trans (le_max_right _ _)
  linarith

end M16

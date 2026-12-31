import Mathlib
import Theorems.Bridge.Radical
import M16.Statement
import M16.VojtaHomog

/-!
# Full `S`-Integral Superelliptic Schinzel–Tijdeman, Arbitrary-Degree Størmer–Mahler,
# `S`-Integral `k`-Full Polynomial Values, and Sharp `S`-Integral GPF Bounds (`M16`)

Proves all seven theorems in `M16.Statement` unconditionally from `lsernau/abc-lean`'s
`Theorems.vojta_truncated` (via `M16.VojtaHomog`) and `Theorems.Bridge.radical_factorial_le`.
-/

open scoped BigOperators Classical
open Polynomial Real Filter

noncomputable section

namespace M16

/-! ### Part 1: Clearing Denominators, Shifting, Reversing, and Affine Granville–Langevin (`d ≥ 2`) -/

private lemma exists_clear_den (f : Polynomial ℚ) (hsqf : Squarefree f) :
    ∃ (N : ℕ) (f₀ : Polynomial ℤ), 0 < N ∧
      f₀.map (Int.castRingHom ℚ) = Polynomial.C (N : ℚ) * f ∧
      Squarefree (f₀.map (Int.castRingHom ℚ)) ∧
      f₀.natDegree = f.natDegree := by
  let N : ℕ := ∏ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).den
  have hN_pos : 0 < N := Finset.prod_pos fun i _ => (f.coeff i).pos
  let f₀ : Polynomial ℤ :=
    ∑ i ∈ Finset.range (f.natDegree + 1),
      Polynomial.monomial i ((f.coeff i).num * ((N / (f.coeff i).den : ℕ) : ℤ))
  have hcoeff_f0 : ∀ i, f₀.coeff i =
      ∑ j ∈ Finset.range (f.natDegree + 1),
        if j = i then (f.coeff j).num * ((N / (f.coeff j).den : ℕ) : ℤ) else 0 := by
    intro i
    have h1 : f₀.coeff i = ∑ j ∈ Finset.range (f.natDegree + 1),
        (Polynomial.monomial j ((f.coeff j).num * ((N / (f.coeff j).den : ℕ) : ℤ))).coeff i := by
      dsimp only [f₀]
      induction Finset.range (f.natDegree + 1) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
    rw [h1]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  have hmap : f₀.map (Int.castRingHom ℚ) = Polynomial.C (N : ℚ) * f := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hcoeff_f0]
    simp only [Int.coe_castRingHom]
    by_cases hi : i < f.natDegree + 1
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
        have hdvd : (f.coeff i).den ∣ N :=
          Finset.dvd_prod_of_mem (fun j => (f.coeff j).den) (Finset.mem_range.mpr hi)
        have hden_ne : ((f.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (f.coeff i).pos.ne'
        apply mul_right_cancel₀ hden_ne
        have hdiv : ((N / (f.coeff i).den : ℕ) : ℚ) * ((f.coeff i).den : ℚ) = (N : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hnum : (f.coeff i) * ((f.coeff i).den : ℚ) = ((f.coeff i).num : ℚ) := by
          exact_mod_cast (f.coeff i).mul_den_eq_num
        calc ((f.coeff i).num : ℚ) * ((N / (f.coeff i).den : ℕ) : ℚ) * ((f.coeff i).den : ℚ)
            = ((f.coeff i).num : ℚ) * (N : ℚ) := by rw [mul_assoc, hdiv]
          _ = (N : ℚ) * ((f.coeff i) * ((f.coeff i).den : ℚ)) := by rw [hnum, mul_comm]
          _ = (N : ℚ) * f.coeff i * ((f.coeff i).den : ℚ) := by ring
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
    · have hzero : f.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, mul_zero]
      have hsum0 : (∑ j ∈ Finset.range (f.natDegree + 1),
          if j = i then (f.coeff j).num * ((N / (f.coeff j).den : ℕ) : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < f.natDegree + 1 := Finset.mem_range.mp hj
        simp [show j ≠ i by omega]
      rw [hsum0, Int.cast_zero]
  have hCN_unit : IsUnit (Polynomial.C (N : ℚ)) :=
    (Ne.isUnit (by exact_mod_cast hN_pos.ne' : (N : ℚ) ≠ 0)).map Polynomial.C
  have hsqf₀ : Squarefree (f₀.map (Int.castRingHom ℚ)) := by
    rw [hmap]
    intro r hr
    exact hsqf r (hCN_unit.dvd_mul_left.mp hr)
  have hdeg₀ : f₀.natDegree = f.natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int f₀
    rw [← h1, hmap, Polynomial.natDegree_C_mul (by exact_mod_cast hN_pos.ne')]
  exact ⟨N, f₀, hN_pos, hmap, hsqf₀, hdeg₀⟩

private lemma squarefree_comp_X_add_C {p : Polynomial ℚ} (hsqf : Squarefree p) (c : ℚ) :
    Squarefree (p.comp (Polynomial.X + Polynomial.C c)) := by
  let e : Polynomial ℚ ≃+* Polynomial ℚ :=
    { toFun := fun q => q.comp (Polynomial.X + Polynomial.C c)
      invFun := fun q => q.comp (Polynomial.X + Polynomial.C (-c))
      left_inv := fun q => by
        dsimp only
        rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          add_assoc, ← Polynomial.C_add, neg_add_cancel, Polynomial.C_0, add_zero, Polynomial.comp_X]
      right_inv := fun q => by
        dsimp only
        rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          add_assoc, ← Polynomial.C_add, add_neg_cancel, Polynomial.C_0, add_zero, Polynomial.comp_X]
      map_mul' := fun q₁ q₂ => Polynomial.mul_comp q₁ q₂ _
      map_add' := fun _ _ => Polynomial.add_comp }
  intro r hr
  have h1 : e.symm r * e.symm r ∣ p := by
    obtain ⟨w, hw⟩ := hr
    have hpe : p.comp (Polynomial.X + Polynomial.C c) = e p := rfl
    rw [hpe] at hw
    refine ⟨e.symm w, ?_⟩
    have h := congrArg e.symm hw
    simpa only [map_mul, e.symm_apply_apply] using h
  have hu : IsUnit (e.symm r) := hsqf (e.symm r) h1
  simpa only [e.apply_symm_apply] using hu.map e

private lemma natDegree_reverse_of_coeff_zero_ne {R : Type*} [Semiring R] [NoZeroDivisors R]
    (p : Polynomial R) (h0 : p.coeff 0 ≠ 0) : p.reverse.natDegree = p.natDegree := by
  apply le_antisymm
  · rw [Polynomial.reverse]; simpa using Polynomial.natDegree_reflect_le (N := p.natDegree) (p := p)
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    have h := Polynomial.coeff_reverse p p.natDegree
    rw [revAt_le le_rfl, Nat.sub_self] at h
    rwa [h]

private lemma reverse_reverse_of_coeff_zero_ne {R : Type*} [Semiring R] [NoZeroDivisors R]
    (p : Polynomial R) (h0 : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  have hdeg := natDegree_reverse_of_coeff_zero_ne p h0
  ext i
  by_cases hi : i ≤ p.natDegree
  · have h1 := Polynomial.coeff_reverse p.reverse i
    rw [hdeg, revAt_le hi] at h1
    have h2 := Polynomial.coeff_reverse p (p.natDegree - i)
    rw [revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hi] at h2
    rw [h1, h2]
  · have hgt : p.natDegree < i := by omega
    have hdeg2 : p.reverse.reverse.natDegree ≤ p.natDegree := by
      have h := Polynomial.natDegree_reflect_le (N := p.reverse.natDegree) (p := p.reverse)
      rw [← Polynomial.reverse, hdeg, max_self] at h
      exact h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg2 hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

private lemma squarefree_reverse {p : Polynomial ℚ} (hsqf : Squarefree p) (h0 : p.coeff 0 ≠ 0) :
    Squarefree p.reverse := by
  have hp_ne : p ≠ 0 := hsqf.ne_zero
  have hrev_c0 : p.reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_reverse]; exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have hr_c0 : r.coeff 0 ≠ 0 := by
    intro hrc0
    apply hrev_c0
    rw [hq, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, hrc0, zero_mul, zero_mul]
  have hr_ne : r ≠ 0 := by intro h; rw [h] at hr_c0; simp at hr_c0
  have hq_ne : q ≠ 0 := by
    intro h; rw [h, mul_zero] at hq; exact hrev_c0 (by rw [hq]; simp)
  have hrev_eq : p = r.reverse * r.reverse * q.reverse := by
    have h := congrArg Polynomial.reverse hq
    have hrr_ne : r * r ≠ 0 := mul_ne_zero hr_ne hr_ne
    have hlc1 : (r * r).leadingCoeff * q.leadingCoeff ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hrr_ne) (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
    have hlc2 : r.leadingCoeff * r.leadingCoeff ≠ 0 :=
      mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hr_ne) (Polynomial.leadingCoeff_ne_zero.mpr hr_ne)
    rw [reverse_reverse_of_coeff_zero_ne p h0, Polynomial.reverse_mul hlc1,
      Polynomial.reverse_mul hlc2] at h
    exact h
  have hu_rev : IsUnit r.reverse := hsqf r.reverse ⟨q.reverse, hrev_eq⟩
  have hr_deg : r.natDegree = 0 := by
    have hdeg0 : r.reverse.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_rev
    rwa [natDegree_reverse_of_coeff_zero_ne r hr_c0] at hdeg0
  have hr_eq : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
  rw [hr_eq]
  exact (Ne.isUnit hr_c0).map Polynomial.C

private lemma map_reverse_eq_reverse_map (f : Polynomial ℤ) :
    f.reverse.map (Int.castRingHom ℚ) = (f.map (Int.castRingHom ℚ)).reverse := by
  have hdeg : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int f
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hdeg,
    Polynomial.coeff_map]

private lemma aeval_div_pow_reverse_rat (p : Polynomial ℚ) {t : ℚ} (ht : t ≠ 0) :
    p.eval t / t ^ p.natDegree = p.reverse.eval t⁻¹ := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range' (n := p.natDegree + 1)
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
  rw [hrev, inv_pow, mul_div_assoc]
  congr 1
  rw [div_eq_mul_inv, ← zpow_natCast t i, ← zpow_natCast t p.natDegree, ← zpow_neg,
    ← zpow_add₀ ht, ← zpow_natCast t (p.natDegree - i), ← zpow_neg]
  congr 1; omega

/-- **Theorem 1 (`AffineGranvilleLangevinStmt`)**: sharp logarithmic & multiplicative affine
Granville–Langevin inequality for ALL squarefree binary forms of degree `d ≥ 2`. -/
lemma affine_granville_langevin_log
    (f : Polynomial ℤ) (hsqf : Squarefree (f.map (Int.castRingHom ℚ))) (hdeg2 : 2 ≤ f.natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℤ, IsCoprime x y → y ≠ 0 → binaryFormEval f x y ≠ 0 →
      ((f.natDegree : ℝ) - 1 - ε) * Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) - C ≤
        Real.log (intRad (y * binaryFormEval f x y) : ℝ) := by
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; simp at hdeg2
  -- Pick an integer `k` with `f.eval k ≠ 0`
  have hk_ex : ∃ k : ℤ, f.eval k ≠ 0 := by
    have hinf : (Set.univ : Set ℤ).Infinite := Set.infinite_univ
    have hfin : (f.roots.toFinset : Set ℤ).Finite := f.roots.toFinset.finite_toSet
    obtain ⟨k, _, hk_not⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨k, fun h0 => hk_not ?_⟩
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr h0))
  obtain ⟨k, hk_ne⟩ := hk_ex
  let f₁ : Polynomial ℤ := f.comp (Polynomial.X + Polynomial.C k)
  have hf1_deg : f₁.natDegree = f.natDegree := by
    dsimp only [f₁]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hf1_c0 : f₁.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simpa using hk_ne
  have hf1_map : f₁.map (Int.castRingHom ℚ) =
      (f.map (Int.castRingHom ℚ)).comp (Polynomial.X + Polynomial.C (k : ℚ)) := by
    dsimp only [f₁]
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hf1_sqf : Squarefree (f₁.map (Int.castRingHom ℚ)) := by
    rw [hf1_map]; exact squarefree_comp_X_add_C hsqf (k : ℚ)
  have hf1_map_c0 : (f₁.map (Int.castRingHom ℚ)).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]; intro h; exact hf1_c0 (by simpa using h)
  let f₂ : Polynomial ℤ := f₁.reverse
  have hf2_deg : f₂.natDegree = f.natDegree := by
    rw [← hf1_deg]; exact natDegree_reverse_of_coeff_zero_ne f₁ hf1_c0
  have hf2_ne : f₂ ≠ 0 := by
    intro h0; rw [h0] at hf2_deg; simp at hf2_deg; omega
  have hf2_map : f₂.map (Int.castRingHom ℚ) = (f₁.map (Int.castRingHom ℚ)).reverse :=
    map_reverse_eq_reverse_map f₁
  have hf2_sqf : Squarefree (f₂.map (Int.castRingHom ℚ)) := by
    rw [hf2_map]; exact squarefree_reverse hf1_sqf hf1_map_c0
  have hf2_map_c0 : (f₂.map (Int.castRingHom ℚ)).coeff 0 ≠ 0 := by
    rw [hf2_map, Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf1_sqf.ne_zero
  let g : Polynomial ℤ := Polynomial.X * f₂
  have hg_deg : g.natDegree = f.natDegree + 1 := by
    dsimp only [g]
    rw [Polynomial.natDegree_X_mul hf2_ne, hf2_deg]
  have hg_map : g.map (Int.castRingHom ℚ) = Polynomial.X * (f₂.map (Int.castRingHom ℚ)) := by
    simp [g]
  have hg_sqf : Squarefree (g.map (Int.castRingHom ℚ)) := by
    rw [hg_map, squarefree_mul_iff]
    refine ⟨?_, Polynomial.irreducible_X.squarefree, hf2_sqf⟩
    exact (Polynomial.irreducible_X.isRelPrime_iff_not_dvd).mpr (by
      rw [Polynomial.X_dvd_iff]; exact hf2_map_c0)
  obtain ⟨Cv, hCv_nn, hCv⟩ := vojta_binary_form_radical_bound g hg_sqf (by omega : 3 ≤ g.natDegree) hε
  let shiftC : ℝ := |((f.natDegree : ℝ) - 1 - ε)| * Real.log ((1 + k.natAbs : ℕ) : ℝ)
  let C : ℝ := Cv + shiftC
  have hC_nn : 0 ≤ C := by
    have hlog_nn : 0 ≤ Real.log ((1 + k.natAbs : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 1 + k.natAbs by omega))
    exact add_nonneg hCv_nn (mul_nonneg (abs_nonneg _) hlog_nn)
  refine ⟨C, hC_nn, fun x y hcop hy hFne => ?_⟩
  let u : ℤ := x - k * y
  have hcop_uy : IsCoprime u y := by
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨a, b + a * k, ?_⟩
    dsimp only [u]; linear_combination hab
  have hH_le : max x.natAbs y.natAbs ≤ (1 + k.natAbs) * max y.natAbs u.natAbs := by
    have hx_eq : x = u + k * y := by dsimp only [u]; ring
    have hx_le : x.natAbs ≤ (1 + k.natAbs) * max y.natAbs u.natAbs := by
      have h1 : x.natAbs ≤ u.natAbs + k.natAbs * y.natAbs := by
        calc x.natAbs = (u + k * y).natAbs := by rw [hx_eq]
          _ ≤ u.natAbs + (k * y).natAbs := Int.natAbs_add_le _ _
          _ = u.natAbs + k.natAbs * y.natAbs := by rw [Int.natAbs_mul]
      have h2 : u.natAbs ≤ max y.natAbs u.natAbs := le_max_right _ _
      have h3 : y.natAbs ≤ max y.natAbs u.natAbs := le_max_left _ _
      have h4 : k.natAbs * y.natAbs ≤ k.natAbs * max y.natAbs u.natAbs :=
        Nat.mul_le_mul_left _ h3
      calc x.natAbs ≤ u.natAbs + k.natAbs * y.natAbs := h1
        _ ≤ max y.natAbs u.natAbs + k.natAbs * max y.natAbs u.natAbs := Nat.add_le_add h2 h4
        _ = (1 + k.natAbs) * max y.natAbs u.natAbs := by ring
    have hy_le : y.natAbs ≤ (1 + k.natAbs) * max y.natAbs u.natAbs := by
      calc y.natAbs ≤ 1 * max y.natAbs u.natAbs := by rw [one_mul]; exact le_max_left _ _
        _ ≤ (1 + k.natAbs) * max y.natAbs u.natAbs :=
          Nat.mul_le_mul_right _ (by omega)
    exact max_le hx_le hy_le
  by_cases hu : u = 0
  · have hy_abs : y.natAbs = 1 := by
      rw [hu] at hcop_uy
      exact Int.isUnit_iff_natAbs_eq.mp (isCoprime_zero_left.mp hcop_uy)
    have hH_le_shift : max x.natAbs y.natAbs ≤ 1 + k.natAbs := by
      simpa [hu, hy_abs] using hH_le
    have hH_pos : 1 ≤ max x.natAbs y.natAbs := by omega
    have hlogH_le : Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) ≤
        Real.log ((1 + k.natAbs : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hH_pos) (by exact_mod_cast hH_le_shift)
    have hlogH_nn : 0 ≤ Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hH_pos)
    have hrad_nn : 0 ≤ Real.log (intRad (y * binaryFormEval f x y) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (intRad_pos _))
    have h1 : ((f.natDegree : ℝ) - 1 - ε) * Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) ≤ shiftC := by
      calc ((f.natDegree : ℝ) - 1 - ε) * Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ)
          ≤ |((f.natDegree : ℝ) - 1 - ε)| * Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hlogH_nn
        _ ≤ |((f.natDegree : ℝ) - 1 - ε)| * Real.log ((1 + k.natAbs : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hlogH_le (abs_nonneg _)
    dsimp only [C]; linarith
  · -- Main case `u ≠ 0`: `binaryFormEval g y u = y * binaryFormEval f x y`
    have hFg_eq : binaryFormEval g y u = y * binaryFormEval f x y := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, binaryFormEval_rat_eq_mul_eval_div g y u hu,
        binaryFormEval_rat_eq_mul_eval_div f x y hy]
      rw [hg_deg, hg_map, Polynomial.eval_mul, Polynomial.eval_X, hf2_map]
      have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
      have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy
      have huv_ne : (u : ℚ) / (y : ℚ) ≠ 0 := div_ne_zero huq hyq
      have hrev := aeval_div_pow_reverse_rat (f₁.map (Int.castRingHom ℚ)) huv_ne
      rw [inv_div] at hrev
      have hf1_map_deg : (f₁.map (Int.castRingHom ℚ)).natDegree = f.natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int f₁, hf1_deg]
      rw [hf1_map_deg] at hrev
      rw [← hrev, hf1_map, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hshift_div : (u : ℚ) / (y : ℚ) + (k : ℚ) = (x : ℚ) / (y : ℚ) := by
        dsimp only [u]; push_cast; field_simp [hyq]; ring
      rw [hshift_div, div_pow]
      field_simp [huq, hyq]
      ring
    have hFg_ne : binaryFormEval g y u ≠ 0 := by
      rw [hFg_eq]; exact mul_ne_zero hy hFne
    have hvoj := hCv y u hcop_uy.symm hFg_ne
    rw [hFg_eq, hg_deg] at hvoj
    have hdeg_eq : (((f.natDegree + 1 : ℕ) : ℝ) - 2 - ε) = ((f.natDegree : ℝ) - 1 - ε) := by
      push_cast; ring
    rw [hdeg_eq] at hvoj
    have hH_pos : 1 ≤ max x.natAbs y.natAbs := by
      have := Int.natAbs_pos.mpr hy; omega
    have hH2_pos : 1 ≤ max y.natAbs u.natAbs := by
      have := Int.natAbs_pos.mpr hy; omega
    have hlog_step : Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) ≤
        Real.log ((1 + k.natAbs : ℕ) : ℝ) + Real.log ((max y.natAbs u.natAbs : ℕ) : ℝ) := by
      have h1 : Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) ≤
          Real.log (((1 + k.natAbs) * max y.natAbs u.natAbs : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hH_pos) (by exact_mod_cast hH_le)
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (show 1 + k.natAbs ≠ 0 by omega))
        (by exact_mod_cast (show max y.natAbs u.natAbs ≠ 0 by omega))] at h1
      exact h1
    by_cases hcoeff : 0 ≤ (f.natDegree : ℝ) - 1 - ε
    · have hmul := mul_le_mul_of_nonneg_left hlog_step hcoeff
      have habs : ((f.natDegree : ℝ) - 1 - ε) * Real.log ((1 + k.natAbs : ℕ) : ℝ) ≤ shiftC := by
        dsimp only [shiftC]
        rw [abs_of_nonneg hcoeff]
      dsimp only [C]; linarith
    · push Not at hcoeff
      have hlogH_nn : 0 ≤ Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hH_pos)
      have hrad_nn : 0 ≤ Real.log (intRad (y * binaryFormEval f x y) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (intRad_pos _))
      have hneg : ((f.natDegree : ℝ) - 1 - ε) * Real.log ((max x.natAbs y.natAbs : ℕ) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hcoeff.le hlogH_nn
      linarith

theorem unconditional_affine_granville_langevin : AffineGranvilleLangevinStmt := by
  intro f hsqf hdeg2 ε hε
  obtain ⟨C, _, hC⟩ := affine_granville_langevin_log f hsqf hdeg2 hε
  refine ⟨Real.exp (-C), Real.exp_pos _, fun x y hcop hy hFne => ?_⟩
  have hlog := hC x y hcop hy hFne
  have hH_pos : (0 : ℝ) < ((max x.natAbs y.natAbs : ℕ) : ℝ) := by
    have := Int.natAbs_pos.mpr hy; exact_mod_cast (show 0 < max x.natAbs y.natAbs by omega)
  have hR_pos : (0 : ℝ) < (intRad (y * binaryFormEval f x y) : ℝ) := by
    exact_mod_cast intRad_pos _
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hR_pos, sub_eq_add_neg, Real.exp_add, mul_comm _ (Real.exp (-C)),
    mul_comm ((f.natDegree : ℝ) - 1 - ε), ← Real.rpow_def_of_pos hH_pos] at hexp
  exact hexp

/-! ### Part 2: `S`-Integer Arithmetic Helpers -/

private lemma rat_isCoprime_num_den (x : ℚ) : IsCoprime x.num (x.den : ℤ) :=
  Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)

private lemma eval_rat_eq_binaryFormEval_div (f : Polynomial ℚ) {N : ℕ} {f₀ : Polynomial ℤ}
    (hN : 0 < N) (hmap : f₀.map (Int.castRingHom ℚ) = Polynomial.C (N : ℚ) * f)
    (hdeg : f₀.natDegree = f.natDegree) (x : ℚ) :
    f.eval x = ((binaryFormEval f₀ x.num (x.den : ℤ) : ℤ) : ℚ) /
      ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) := by
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hden_ne : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.pos.ne'
  have hden_q : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
  have hN_q : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := binaryFormEval_rat_eq_mul_eval_div f₀ x.num (x.den : ℤ) hden_ne
  rw [Int.cast_natCast, ← hx_eq, hmap, Polynomial.eval_mul, Polynomial.eval_C, hdeg] at h1
  rw [h1]
  field_simp [hN_q, hden_q]

private lemma finite_rat_of_height_le (B : ℕ) : {x : ℚ | ratHeight x ≤ B}.Finite := by
  have hbox : (Set.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Set.Icc (0 : ℕ) B).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine (hbox.image fun p : ℤ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)).subset ?_
  intro x hx
  have hnum : x.num.natAbs ≤ B := (le_max_left _ _).trans hx
  have hden : x.den ≤ B := (le_max_right _ _).trans hx
  refine ⟨(x.num, x.den), ⟨⟨?_, ?_⟩, Nat.zero_le _, hden⟩, Rat.num_div_den x⟩
  · have := neg_abs_le x.num
    rw [Int.abs_eq_natAbs] at this
    linarith [show (x.num.natAbs : ℤ) ≤ (B : ℤ) by exact_mod_cast hnum]
  · have := le_abs_self x.num
    rw [Int.abs_eq_natAbs] at this
    linarith [show (x.num.natAbs : ℤ) ≤ (B : ℤ) by exact_mod_cast hnum]

private lemma intRad_le_prod_of_prime_mem {z : ℤ} {T : Finset ℕ}
    (hT : ∀ p : ℕ, p.Prime → p ∣ z.natAbs → p ∈ T) :
    intRad z ≤ ∏ p ∈ T.filter Nat.Prime, p := by
  unfold intRad
  have hsub : z.natAbs.primeFactors ⊆ T.filter Nat.Prime := fun p hp => by
    have hpm := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨hT p hpm.1 hpm.2.1, hpm.1⟩
  exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
    (Finset.mem_filter.mp hp).2.one_le

private lemma nat_split_mod_pow (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ∃ r q : ℕ, 0 < r ∧ 0 < q ∧ n = r * q ^ m ∧
      (∀ p : ℕ, p.Prime → p ∣ r → p ∣ n) ∧
      (∀ p : ℕ, p.Prime → p ∣ q → p ∣ n) ∧
      r ≤ (∏ p ∈ n.primeFactors, p) ^ (m - 1) := by
  let r : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % m)
  let q : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / m)
  have hr_pos : 0 < r :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hq_pos : 0 < q :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hmul : r * q ^ m = n := by
    dsimp only [r, q]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hcongr : (∏ p ∈ n.primeFactors, p ^ (n.factorization p % m) * (p ^ (n.factorization p / m)) ^ m) =
        ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_mul, ← pow_add, mul_comm (n.factorization p / m) m, Nat.mod_add_div]
    rw [hcongr]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  have hr_dvd : ∀ p : ℕ, p.Prime → p ∣ r → p ∣ n := fun p _ hpr =>
    hpr.trans ⟨q ^ m, hmul.symm⟩
  have hq_dvd : ∀ p : ℕ, p.Prime → p ∣ q → p ∣ n := fun p _ hpq =>
    (hpq.trans (dvd_pow_self q hm.ne')).trans ⟨r, by rw [mul_comm, hmul]⟩
  have hr_le : r ≤ (∏ p ∈ n.primeFactors, p) ^ (m - 1) := by
    dsimp only [r]
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    have hmod : n.factorization p % m ≤ m - 1 := by
      have := Nat.mod_lt (n.factorization p) hm; omega
    exact Nat.pow_le_pow_right hp1 hmod
  exact ⟨r, q, hr_pos, hq_pos, hmul.symm, hr_dvd, hq_dvd, hr_le⟩

private lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℤ) :
    (∑ i ∈ s, g i).natAbs ≤ ∑ i ∈ s, (g i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma binaryFormEval_abs_le (f : Polynomial ℤ) (x y : ℤ) :
    (binaryFormEval f x y).natAbs ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs) *
        (max x.natAbs y.natAbs) ^ f.natDegree := by
  rw [binaryFormEval_eq_scaleRoots, Polynomial.eval_eq_sum_range'
    (n := f.natDegree + 1) (Nat.lt_succ_of_le (by
      have h : (f.scaleRoots y).natDegree ≤ f.natDegree := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro i hi
        rw [Polynomial.coeff_scaleRoots]
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      exact h))]
  calc (∑ i ∈ Finset.range (f.natDegree + 1), (f.scaleRoots y).coeff i * x ^ i).natAbs
      ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ((f.scaleRoots y).coeff i * x ^ i).natAbs :=
        natAbs_finset_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1),
          (f.coeff i).natAbs * (max x.natAbs y.natAbs) ^ f.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_le : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [Polynomial.coeff_scaleRoots, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
        rw [mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        calc y.natAbs ^ (f.natDegree - i) * x.natAbs ^ i
            ≤ (max x.natAbs y.natAbs) ^ (f.natDegree - i) * (max x.natAbs y.natAbs) ^ i :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_right _ _) _)
                (Nat.pow_le_pow_left (le_max_left _ _) _)
          _ = (max x.natAbs y.natAbs) ^ f.natDegree := by
              rw [← pow_add, Nat.sub_add_cancel hi_le]
    _ = (∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).natAbs) *
          (max x.natAbs y.natAbs) ^ f.natDegree := (Finset.sum_mul _ _ _).symm

/-! ### Part 3: Theorem 2 — Arbitrary-Degree Størmer–Mahler `S`-Unit Polynomial Theorem (`d ≥ 2`) -/

theorem unconditional_stormer_mahler_sunit_poly : StormerMahlerSUnitPolyStmt := by
  intro f hsqf hdeg2 S
  obtain ⟨N, f₀, hN_pos, hmap, hsqf₀, hdeg₀⟩ := exists_clear_den f hsqf
  obtain ⟨C, hC_pos, hC⟩ :=
    unconditional_affine_granville_langevin f₀ hsqf₀ (by omega : 2 ≤ f₀.natDegree) (1 / 2) (by norm_num)
  let S' : Finset ℕ := S ∪ N.primeFactors
  let PS' : ℕ := ∏ p ∈ S'.filter Nat.Prime, p
  let B : ℕ := Nat.ceil ((PS' : ℝ) / C) ^ 2
  refine (finite_rat_of_height_le B).subset ?_
  intro x ⟨hxS, hfxU⟩
  have hfev := eval_rat_eq_binaryFormEval_div f hN_pos hmap hdeg₀ x
  have hFne : binaryFormEval f₀ x.num (x.den : ℤ) ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero, zero_div] at hfev; exact hfxU.1 hfev
  have hEq_z : (f.eval x).num * ((N : ℤ) * (x.den : ℤ) ^ f.natDegree) =
      binaryFormEval f₀ x.num (x.den : ℤ) * ((f.eval x).den : ℤ) := by
    have hq : ((f.eval x).num : ℚ) * ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) =
        ((binaryFormEval f₀ x.num (x.den : ℤ) : ℤ) : ℚ) * ((f.eval x).den : ℚ) := by
      have h1 : f.eval x * ((f.eval x).den : ℚ) = ((f.eval x).num : ℚ) := by
        exact_mod_cast (f.eval x).mul_den_eq_num
      have h2 : f.eval x * ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) =
          ((binaryFormEval f₀ x.num (x.den : ℤ) : ℤ) : ℚ) := by
        rw [hfev]; field_simp [show (N : ℚ) ≠ 0 by exact_mod_cast hN_pos.ne',
          show (x.den : ℚ) ≠ 0 by exact_mod_cast x.pos.ne']
      linear_combination ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) * h1.symm +
        ((f.eval x).den : ℚ) * h2
    exact_mod_cast hq
  have hrad_le : intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) ≤ PS' := by
    refine intRad_le_prod_of_prime_mem fun p hp hpdvd => ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hpdvd
    rcases hp.dvd_mul.mp hpdvd with hpxd | hpF
    · exact Finset.mem_union_left _ (hxS p hp hpxd)
    · have hprod : p ∣ (f.eval x).num.natAbs * (N * x.den ^ f.natDegree) := by
        have hnat := congrArg Int.natAbs hEq_z
        simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at hnat
        rw [hnat]; exact hpF.trans (dvd_mul_right _ _)
      rcases hp.dvd_mul.mp hprod with hpnum | hpNd
      · exact Finset.mem_union_left _ (hfxU.2.1 p hp hpnum)
      · rcases hp.dvd_mul.mp hpNd with hpN | hpxdp
        · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN_pos.ne'⟩)
        · exact Finset.mem_union_left _ (hxS p hp (hp.dvd_of_dvd_pow hpxdp))
  have hgl := hC x.num (x.den : ℤ) (rat_isCoprime_num_den x) (by exact_mod_cast x.pos.ne') hFne
  rw [hdeg₀, Int.natAbs_natCast] at hgl
  have hH_ge1 : (1 : ℝ) ≤ (ratHeight x : ℝ) := by
    dsimp only [ratHeight]; exact_mod_cast le_trans x.pos (le_max_right _ _)
  have hpow_le : (ratHeight x : ℝ) ^ (1 / 2 : ℝ) ≤ (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) - 1 - 1 / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le hH_ge1
    have hd : (2 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast hdeg2
    linarith
  have hsqrt_le : (ratHeight x : ℝ) ^ (1 / 2 : ℝ) ≤ (PS' : ℝ) / C := by
    rw [le_div_iff₀ hC_pos, mul_comm]
    calc C * (ratHeight x : ℝ) ^ (1 / 2 : ℝ)
        ≤ C * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) - 1 - 1 / 2) :=
          mul_le_mul_of_nonneg_left hpow_le hC_pos.le
      _ ≤ (intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) : ℝ) := by
          simpa only [ratHeight] using hgl
      _ ≤ (PS' : ℝ) := by exact_mod_cast hrad_le
  have hceil : (ratHeight x : ℝ) ^ (1 / 2 : ℝ) ≤ (Nat.ceil ((PS' : ℝ) / C) : ℝ) :=
    hsqrt_le.trans (Nat.le_ceil _)
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hceil 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at hsq
  have h12 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
  rw [h12, Real.rpow_one] at hsq
  exact_mod_cast hsq

/-! ### Part 4: Theorems 3–5 — Full `S`-Integral & Classical Schinzel–Tijdeman Superelliptic Equations -/

theorem unconditional_sintegral_superelliptic_uniform_x : SIntegralSuperellipticUniformXStmt := by
  intro f hsqf hdeg2 S
  obtain ⟨N, f₀, hN_pos, hmap, hsqf₀, hdeg₀⟩ := exists_clear_den f hsqf
  let S' : Finset ℕ := S ∪ N.primeFactors
  let PS' : ℕ := ∏ p ∈ S'.filter Nat.Prime, p
  have hPS'_pos : 0 < PS' := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  let Mf : ℕ := max 1 (∑ i ∈ Finset.range (f₀.natDegree + 1), (f₀.coeff i).natAbs)
  have hMf_pos : 0 < Mf := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  -- Exponent gap: `α = d - 1 - d / m₀ - ε > 0` where `m₀ = 3` if `d = 2`, `m₀ = 2` if `d ≥ 3`
  let m₀ : ℕ := if f.natDegree = 2 then 3 else 2
  have hm0_pos : 0 < m₀ := by dsimp only [m₀]; split_ifs <;> omega
  let ε : ℝ := 1 / 6
  have hε_pos : (0 : ℝ) < ε := by norm_num
  obtain ⟨C, hC_pos, hC⟩ :=
    unconditional_affine_granville_langevin f₀ hsqf₀ (by omega : 2 ≤ f₀.natDegree) ε hε_pos
  have hgap : (1 / 6 : ℝ) ≤ ((f.natDegree : ℝ) - 1 - ε) - (f.natDegree : ℝ) / (m₀ : ℝ) := by
    dsimp only [m₀, ε]
    split_ifs with hd2
    · rw [hd2]; norm_num
    · have hd3 : (3 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast (show 3 ≤ f.natDegree by omega)
      linarith
  let K : ℝ := ((PS' : ℝ) ^ 2 * (Mf : ℝ)) / C
  let B : ℕ := Nat.ceil K ^ 6
  refine (finite_rat_of_height_le B).subset ?_
  rintro x ⟨hxS, hfx_ne, b, y, m, hbU, _hyS, hm2, hm_d2, hfx_eq⟩
  have hm_ge_m0 : m₀ ≤ m := by
    dsimp only [m₀]; split_ifs with hd2
    · exact hm_d2 hd2
    · exact hm2
  have hy_ne : y ≠ 0 := by
    intro hy0; rw [hy0, zero_pow (by omega : m ≠ 0), mul_zero] at hfx_eq; exact hfx_ne hfx_eq
  have hfev := eval_rat_eq_binaryFormEval_div f hN_pos hmap hdeg₀ x
  have hFne : binaryFormEval f₀ x.num (x.den : ℤ) ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero, zero_div] at hfev; exact hfx_ne hfev
  -- Absorb `m`-th powers from `b.num.natAbs` and `b.den` into `y`
  obtain ⟨b1, q1, hb1_pos, hq1_pos, hb1_eq, hb1_dvd, _, _⟩ :=
    nat_split_mod_pow b.num.natAbs m (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hbU.1)) (by omega)
  obtain ⟨b2, q2, hb2_pos, hq2_pos, hb2_eq, _, _, hb2_le⟩ :=
    nat_split_mod_pow b.den m b.pos (by omega)
  let y' : ℚ := y * (q1 : ℚ) / (q2 : ℚ)
  have hy'_ne : y' ≠ 0 :=
    div_ne_zero (mul_ne_zero hy_ne (by exact_mod_cast hq1_pos.ne')) (by exact_mod_cast hq2_pos.ne')
  -- `|F₀(u, v)| * b₂ * y'.den ^ m = N * v ^ d * b₁ * |y'.num| ^ m`
  have hmain_nat : (binaryFormEval f₀ x.num (x.den : ℤ)).natAbs * b2 * y'.den ^ m =
      N * x.den ^ f.natDegree * b1 * y'.num.natAbs ^ m := by
    have hq_abs : |((binaryFormEval f₀ x.num (x.den : ℤ) : ℤ) : ℚ)| /
          ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) =
        ((b1 : ℚ) / (b2 : ℚ)) * (|(y'.num : ℚ)| / (y'.den : ℚ)) ^ m := by
      have h1 : |f.eval x| = |b| * |y| ^ m := by rw [hfx_eq, abs_mul, abs_pow]
      have h2 : |f.eval x| = |((binaryFormEval f₀ x.num (x.den : ℤ) : ℤ) : ℚ)| /
          ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) := by
        have hden_pos : (0 : ℚ) < (N : ℚ) * (x.den : ℚ) ^ f.natDegree :=
          mul_pos (by exact_mod_cast hN_pos) (pow_pos (by exact_mod_cast x.pos) _)
        rw [hfev, abs_div, abs_of_pos hden_pos]
      have hb_abs : |b| = ((b1 : ℚ) / (b2 : ℚ)) * ((q1 : ℚ) / (q2 : ℚ)) ^ m := by
        have hbd := Rat.num_div_den b
        have hbn : |(b.num : ℚ)| = (b.num.natAbs : ℚ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hbd_pos : (0 : ℚ) < (b.den : ℚ) := by exact_mod_cast b.pos
        calc |b| = |(b.num : ℚ)| / (b.den : ℚ) := by
              conv_lhs => rw [← hbd]
              rw [abs_div, abs_of_pos hbd_pos]
          _ = (b.num.natAbs : ℚ) / (b.den : ℚ) := by rw [hbn]
          _ = ((b1 : ℚ) * (q1 : ℚ) ^ m) / ((b2 : ℚ) * (q2 : ℚ) ^ m) := by
              rw [hb1_eq, hb2_eq]; push_cast; rfl
          _ = ((b1 : ℚ) / (b2 : ℚ)) * ((q1 : ℚ) / (q2 : ℚ)) ^ m := by
              rw [div_pow]; ring
      have hy'_abs : |y| * ((q1 : ℚ) / (q2 : ℚ)) = |(y'.num : ℚ)| / (y'.den : ℚ) := by
        have hyd_pos : (0 : ℚ) < (y'.den : ℚ) := by exact_mod_cast y'.pos
        have hq1_r : (0 : ℚ) < (q1 : ℚ) := by exact_mod_cast hq1_pos
        have hq2_r : (0 : ℚ) < (q2 : ℚ) := by exact_mod_cast hq2_pos
        have h1' : |y'| = |(y'.num : ℚ)| / (y'.den : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den y']
          rw [abs_div, abs_of_pos hyd_pos]
        rw [← h1']
        dsimp only [y']
        rw [abs_div, abs_mul, abs_of_pos hq1_r, abs_of_pos hq2_r, mul_div_assoc]
      rw [← h2, h1, hb_abs, mul_assoc, ← mul_pow, mul_comm ((q1 : ℚ) / (q2 : ℚ)), hy'_abs]
    have hq_nat : ((binaryFormEval f₀ x.num (x.den : ℤ)).natAbs : ℚ) * (b2 : ℚ) * (y'.den : ℚ) ^ m =
        (N : ℚ) * (x.den : ℚ) ^ f.natDegree * (b1 : ℚ) * (y'.num.natAbs : ℚ) ^ m := by
      have hFn : |((binaryFormEval f₀ x.num (x.den : ℤ) : ℤ) : ℚ)| =
          ((binaryFormEval f₀ x.num (x.den : ℤ)).natAbs : ℚ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hyn : |(y'.num : ℚ)| = (y'.num.natAbs : ℚ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hFn, hyn, div_pow] at hq_abs
      have hN_ne : (N : ℚ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      have hxd_ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
      have hb2_ne : (b2 : ℚ) ≠ 0 := by exact_mod_cast hb2_pos.ne'
      have hyd_ne : (y'.den : ℚ) ≠ 0 := by exact_mod_cast y'.pos.ne'
      field_simp [hN_ne, hxd_ne, hb2_ne, hyd_ne] at hq_abs
      linarith
    exact_mod_cast hq_nat
  -- Key coprimality cancellation: `y'.den ^ m ∣ N * x.den ^ d * b1` so `|y'.num| ^ m ≤ |F₀| * b2`!
  have hy'_den_dvd : y'.den ^ m ∣ N * x.den ^ f.natDegree * b1 := by
    have hcop_pow : Nat.Coprime (y'.den ^ m) (y'.num.natAbs ^ m) :=
      y'.reduced.symm.pow m m
    have hd : y'.den ^ m ∣ (N * x.den ^ f.natDegree * b1) * y'.num.natAbs ^ m :=
      ⟨(binaryFormEval f₀ x.num (x.den : ℤ)).natAbs * b2, by rw [← hmain_nat]; ring⟩
    exact hcop_pow.dvd_of_dvd_mul_right hd
  have hy'_den_le : y'.den ^ m ≤ N * x.den ^ f.natDegree * b1 :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hN_pos (pow_pos x.pos _)) hb1_pos) hy'_den_dvd
  have hy'_num_pow_le : y'.num.natAbs ^ m ≤
      (binaryFormEval f₀ x.num (x.den : ℤ)).natAbs * b2 := by
    have hpos_coeff : 0 < N * x.den ^ f.natDegree * b1 :=
      Nat.mul_pos (Nat.mul_pos hN_pos (pow_pos x.pos _)) hb1_pos
    have hmul : (N * x.den ^ f.natDegree * b1) * y'.num.natAbs ^ m ≤
        (N * x.den ^ f.natDegree * b1) * ((binaryFormEval f₀ x.num (x.den : ℤ)).natAbs * b2) := by
      rw [← hmain_nat, mul_comm (N * x.den ^ f.natDegree * b1)]
      exact Nat.mul_le_mul_left _ hy'_den_le
    exact Nat.le_of_mul_le_mul_left hmul hpos_coeff
  -- `b2 ≤ PS' ^ (m - 1) ≤ PS' ^ m`
  have hb2_le_PS' : b2 ≤ PS' ^ m := by
    have hsub : b.den.primeFactors ⊆ S'.filter Nat.Prime := fun p hp => by
      have hpm := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (hbU.2.2 p hpm.1 hpm.2.1), hpm.1⟩
    have hprod_le : ∏ p ∈ b.den.primeFactors, p ≤ PS' :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
        (Finset.mem_filter.mp hp).2.one_le
    calc b2 ≤ (∏ p ∈ b.den.primeFactors, p) ^ (m - 1) := hb2_le
      _ ≤ PS' ^ (m - 1) := Nat.pow_le_pow_left hprod_le _
      _ ≤ PS' ^ m := Nat.pow_le_pow_right hPS'_pos (by omega)
  -- `intRad (x.den * F₀(u, v)) ≤ PS' * y'.num.natAbs`
  have hrad_le : intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) ≤
      PS' * y'.num.natAbs := by
    have hy'_num_pos : 0 < y'.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hy'_ne)
    have hrad_dvd : intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) ≤
        intRad ((x.den : ℤ) * (N : ℤ) * (b1 : ℤ) * y'.num) := by
      unfold intRad
      refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun p hp _ =>
        (Nat.prime_of_mem_primeFactors hp).one_le
      intro p hp
      have hpm := Nat.mem_primeFactors.mp hp
      have hprime := hpm.1
      have hpdvd := hpm.2.1
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hpdvd
      refine Nat.mem_primeFactors.mpr ⟨hprime, ?_, ?_⟩
      · simp only [Int.natAbs_mul, Int.natAbs_natCast]
        rcases hprime.dvd_mul.mp hpdvd with hpxd | hpF
        · exact hpxd.trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
        · have hprod : p ∣ N * x.den ^ f.natDegree * b1 * y'.num.natAbs ^ m := by
            rw [← hmain_nat]
            exact hpF.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
          rcases hprime.dvd_mul.mp hprod with h1 | hpyp
          · rcases hprime.dvd_mul.mp h1 with h2 | hpb1
            · rcases hprime.dvd_mul.mp h2 with hpN | hpxdp
              · exact hpN.trans ((dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
              · exact (hprime.dvd_of_dvd_pow hpxdp).trans
                  ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
            · exact hpb1.trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
          · exact (hprime.dvd_of_dvd_pow hpyp).trans (dvd_mul_left _ _)
      · simp only [Int.natAbs_mul, Int.natAbs_natCast]
        exact (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos x.pos hN_pos) hb1_pos) hy'_num_pos).ne'
    have hrad_split : intRad ((x.den : ℤ) * (N : ℤ) * (b1 : ℤ) * y'.num) ≤
        intRad ((x.den : ℤ) * (N : ℤ) * (b1 : ℤ)) * intRad y'.num :=
      intRad_mul_le _ _
    have hrad_S' : intRad ((x.den : ℤ) * (N : ℤ) * (b1 : ℤ)) ≤ PS' := by
      refine intRad_le_prod_of_prime_mem fun p hp hpd => ?_
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hpd
      rcases hp.dvd_mul.mp hpd with h1 | hpb1
      · rcases hp.dvd_mul.mp h1 with hpxd | hpN
        · exact Finset.mem_union_left _ (hxS p hp hpxd)
        · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN_pos.ne'⟩)
      · exact Finset.mem_union_left _ (hbU.2.1 p hp (hb1_dvd p hp hpb1))
    have hrad_y : intRad y'.num ≤ y'.num.natAbs :=
      Nat.le_of_dvd hy'_num_pos (Nat.prod_primeFactors_dvd _)
    exact hrad_dvd.trans (hrad_split.trans (Nat.mul_le_mul hrad_S' hrad_y))
  -- Combine `|y'.num| ≤ PS' * (Mf * H ^ d) ^ (1 / m)` with Affine Granville–Langevin
  have hF_le : (binaryFormEval f₀ x.num (x.den : ℤ)).natAbs ≤ Mf * (ratHeight x) ^ f.natDegree := by
    have h1 := binaryFormEval_abs_le f₀ x.num (x.den : ℤ)
    have hMf_ge : ∑ i ∈ Finset.range (f₀.natDegree + 1), (f₀.coeff i).natAbs ≤ Mf := le_max_right _ _
    have h2 := h1.trans (Nat.mul_le_mul_right _ hMf_ge)
    rwa [hdeg₀, Int.natAbs_natCast] at h2
  have hH_ge1 : (1 : ℝ) ≤ (ratHeight x : ℝ) := by
    dsimp only [ratHeight]; exact_mod_cast le_trans x.pos (le_max_right _ _)
  have hy'_num_r : (y'.num.natAbs : ℝ) ≤ (PS' : ℝ) * (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (m₀ : ℝ)) := by
    have hpow_r : (y'.num.natAbs : ℝ) ^ m ≤
        ((PS' : ℝ) * (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (m : ℝ))) ^ m := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((ratHeight x : ℝ) ^ _),
        ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hm_ne, Real.rpow_natCast]
      have hMf_pow : (Mf : ℝ) ≤ (Mf : ℝ) ^ m := by
        simpa using pow_le_pow_right₀ (by exact_mod_cast hMf_pos : (1 : ℝ) ≤ (Mf : ℝ)) (show 1 ≤ m by omega)
      have hstep1 : (y'.num.natAbs : ℝ) ^ m ≤
          (Mf : ℝ) * (ratHeight x : ℝ) ^ f.natDegree * (PS' : ℝ) ^ m := by
        have hnat : y'.num.natAbs ^ m ≤ Mf * (ratHeight x) ^ f.natDegree * PS' ^ m :=
          hy'_num_pow_le.trans (Nat.mul_le_mul hF_le hb2_le_PS')
        exact_mod_cast hnat
      calc (y'.num.natAbs : ℝ) ^ m
          ≤ (Mf : ℝ) * (ratHeight x : ℝ) ^ f.natDegree * (PS' : ℝ) ^ m := hstep1
        _ ≤ (Mf : ℝ) ^ m * (ratHeight x : ℝ) ^ f.natDegree * (PS' : ℝ) ^ m := by
            gcongr
        _ = (PS' : ℝ) ^ m * (Mf : ℝ) ^ m * (ratHeight x : ℝ) ^ f.natDegree := by ring
    have hbase := le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (by positivity) hpow_r
    have hexp_le : (f.natDegree : ℝ) / (m : ℝ) ≤ (f.natDegree : ℝ) / (m₀ : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hm0_pos) (by exact_mod_cast hm_ge_m0)
    have hrpow_le := Real.rpow_le_rpow_of_exponent_le hH_ge1 hexp_le
    calc (y'.num.natAbs : ℝ)
        ≤ (PS' : ℝ) * (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (m : ℝ)) := hbase
      _ ≤ (PS' : ℝ) * (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (m₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  have hgl := hC x.num (x.den : ℤ) (rat_isCoprime_num_den x) (by exact_mod_cast x.pos.ne') hFne
  rw [hdeg₀, Int.natAbs_natCast] at hgl
  have hcomb : C * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) - 1 - ε) ≤
      (PS' : ℝ) ^ 2 * (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (m₀ : ℝ)) := by
    calc C * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) - 1 - ε)
        ≤ (intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) : ℝ) := by
          simpa only [ratHeight] using hgl
      _ ≤ (PS' : ℝ) * (y'.num.natAbs : ℝ) := by exact_mod_cast hrad_le
      _ ≤ (PS' : ℝ) * ((PS' : ℝ) * (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (m₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hy'_num_r (Nat.cast_nonneg _)
      _ = (PS' : ℝ) ^ 2 * (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (m₀ : ℝ)) := by ring
  have hH_rpow_pos : 0 < (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (m₀ : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hH_sixth : (ratHeight x : ℝ) ^ (1 / 6 : ℝ) ≤ K := by
    have h1 : (ratHeight x : ℝ) ^ (((f.natDegree : ℝ) - 1 - ε) - (f.natDegree : ℝ) / (m₀ : ℝ)) ≤ K := by
      dsimp only [K]
      rw [Real.rpow_sub (by linarith : (0 : ℝ) < (ratHeight x : ℝ)),
        div_le_div_iff₀ hH_rpow_pos hC_pos]
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hH_ge1 hgap).trans h1
  have hceil : (ratHeight x : ℝ) ^ (1 / 6 : ℝ) ≤ (Nat.ceil K : ℝ) := hH_sixth.trans (Nat.le_ceil _)
  have h6 := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hceil 6
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h6
  have h16 : (1 / 6 : ℝ) * (6 : ℕ) = 1 := by norm_num
  rw [h16, Real.rpow_one] at h6
  exact_mod_cast h6

private lemma ratHeight_pow (y : ℚ) (m : ℕ) : ratHeight (y ^ m) = (ratHeight y) ^ m := by
  have hcop : Nat.Coprime (y.num.natAbs ^ m) (y.den ^ m) := y.reduced.pow m m
  have hy_eq : y ^ m = ((y.num ^ m : ℤ) : ℚ) / ((y.den ^ m : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den y]
    rw [div_pow]; push_cast; rfl
  have hnd := rat_num_den_of_coprime (x := y.num ^ m) (y := ((y.den ^ m : ℕ) : ℤ))
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_pow, Int.natAbs_natCast] using hcop))
    (by exact_mod_cast (pow_pos y.pos m).ne' : ((y.den ^ m : ℕ) : ℤ) ≠ 0)
  rw [Int.cast_natCast, ← hy_eq] at hnd
  dsimp only [ratHeight]
  rw [hnd.1, hnd.2, Int.natAbs_pow, Int.natAbs_natCast]
  rcases le_total y.num.natAbs y.den with h | h
  · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_left h m)]
  · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_left h m)]

private lemma finite_pow_eq_rat (q : ℚ) (_hq : q ≠ 0) :
    {p : ℚ × ℕ | p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.1 ≠ -1 ∧ 1 ≤ p.2 ∧ p.1 ^ p.2 = q}.Finite := by
  have hm_le : ∀ (y : ℚ) (m : ℕ), y ≠ 0 → y ≠ 1 → y ≠ -1 → y ^ m = q → m ≤ ratHeight q := by
    intro y m hy0 hy1 hym1 hpow
    have hH2 : 2 ≤ ratHeight y := by
      by_contra hlt
      have hle1 : ratHeight y ≤ 1 := by omega
      have hnum1 : y.num.natAbs ≤ 1 := (le_max_left _ _).trans hle1
      have hden1 : y.den = 1 := le_antisymm ((le_max_right _ _).trans hle1) y.pos
      have hnum_ne0 : y.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy0)
      have hnum_eq1 : y.num.natAbs = 1 := by omega
      have hy_eq : y = (y.num : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den y]
        rw [hden1, Nat.cast_one, div_one]
      rcases Int.natAbs_eq y.num with h | h
      · rw [hnum_eq1] at h; exact hy1 (by rw [hy_eq, h]; norm_num)
      · rw [hnum_eq1] at h; exact hym1 (by rw [hy_eq, h]; norm_num)
    have h2m : 2 ^ m ≤ ratHeight q := by
      rw [← hpow, ratHeight_pow]
      exact Nat.pow_le_pow_left hH2 m
    exact Nat.lt_two_pow_self.le.trans h2m
  have hM_fin : (Set.Icc 1 (ratHeight q)).Finite := Set.finite_Icc _ _
  have hfiber : ∀ m ∈ Set.Icc 1 (ratHeight q),
      {y : ℚ | y ^ m = q}.Finite := fun m hm => by
    have hm_pos : 0 < m := hm.1
    have hcard : ({y : ℚ | y ^ m = q}).Finite := by
      let P : Polynomial ℚ := Polynomial.X ^ m - Polynomial.C q
      have hP_ne : P ≠ 0 := by
        intro h0
        have hdeg : P.natDegree = m := by
          dsimp only [P]
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow m
          · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hm_pos
        rw [h0, Polynomial.natDegree_zero] at hdeg; omega
      refine P.roots.toFinset.finite_toSet.subset fun y hy => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_eq_zero.mpr hy
    exact hcard
  refine (hM_fin.biUnion fun m hm => (hfiber m hm).image fun y => (y, m)).subset ?_
  rintro ⟨y, m⟩ ⟨hy0, hy1, hym1, hm1, hpow⟩
  exact Set.mem_iUnion₂.mpr ⟨m, ⟨hm1, hm_le y m hy0 hy1 hym1 hpow⟩, y, hpow, rfl⟩

theorem unconditional_schinzel_tijdeman_sintegral : SchinzelTijdemanSIntegralStmt := by
  intro f hsqf hdeg2 S b hb
  let S' : Finset ℕ := S ∪ b.num.natAbs.primeFactors ∪ b.den.primeFactors
  have hbU : IsSUnitRat S' b := by
    refine ⟨hb, fun p hp hpd => ?_, fun p hp hpd => ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hp, hpd, Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hb)⟩))
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpd, b.pos.ne'⟩)
  have hX_fin : {x : ℚ | IsSInt S' x ∧ f.eval x ≠ 0 ∧
      ∃ (b' y : ℚ) (m : ℕ), IsSUnitRat S' b' ∧ IsSInt S' y ∧
        2 ≤ m ∧ (f.natDegree = 2 → 3 ≤ m) ∧ f.eval x = b' * y ^ m}.Finite :=
    unconditional_sintegral_superelliptic_uniform_x f hsqf hdeg2 S'
  refine (hX_fin.biUnion fun x hx =>
    (finite_pow_eq_rat (f.eval x / b) (div_ne_zero hx.2.1 hb)).image fun p => (x, p.1, p.2)).subset ?_
  rintro ⟨x, y, m⟩ ⟨hxS, hyS, hy0, hy1, hym1, hm2, hmd2, hfeq⟩
  have hxS' : IsSInt S' x := fun p hp hd =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hxS p hp hd))
  have hyS' : IsSInt S' y := fun p hp hd =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hyS p hp hd))
  have hfx_ne : f.eval x ≠ 0 := by
    rw [hfeq]; exact mul_ne_zero hb (pow_ne_zero m hy0)
  have hx_mem : x ∈ {x : ℚ | IsSInt S' x ∧ f.eval x ≠ 0 ∧
      ∃ (b' y : ℚ) (m : ℕ), IsSUnitRat S' b' ∧ IsSInt S' y ∧
        2 ≤ m ∧ (f.natDegree = 2 → 3 ≤ m) ∧ f.eval x = b' * y ^ m} :=
    ⟨hxS', hfx_ne, b, y, m, hbU, hyS', hm2, hmd2, hfeq⟩
  refine Set.mem_iUnion₂.mpr ⟨x, hx_mem, (y, m), ?_, rfl⟩
  have hm2' : 2 ≤ m := hm2
  refine ⟨hy0, hy1, hym1, by omega, ?_⟩
  rw [hfeq, mul_div_cancel_left₀ _ hb]

theorem unconditional_schinzel_tijdeman_int : SchinzelTijdemanIntStmt := by
  intro f hsqf hdeg2 b hb
  let fq : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hfq_deg : fq.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int f
  have hfin := unconditional_schinzel_tijdeman_sintegral fq hsqf (by omega) ∅ (b : ℚ)
    (by exact_mod_cast hb)
  have hinj : Function.Injective (fun p : ℤ × ℤ × ℕ => ((p.1 : ℚ), (p.2.1 : ℚ), p.2.2)) := by
    rintro ⟨x₁, y₁, m₁⟩ ⟨x₂, y₂, m₂⟩ h
    simp only [Prod.mk.injEq, Int.cast_inj] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  refine (hfin.preimage hinj.injOn).subset ?_
  rintro ⟨x, y, m⟩ ⟨hy2, hm2, hmd2, heq⟩
  refine ⟨fun p hp hd => by simp at hd; exact absurd hd hp.ne_one,
    fun p hp hd => by simp at hd; exact absurd hd hp.ne_one,
    ?_, ?_, ?_, hm2, by rw [hfq_deg]; exact hmd2, ?_⟩
  · intro h0; dsimp only at h0; have : y = 0 := by exact_mod_cast h0
    subst this; simp at hy2
  · intro h1; dsimp only at h1; have : y = 1 := by exact_mod_cast h1
    subst this; simp at hy2
  · intro hm1; dsimp only at hm1; have : y = -1 := by exact_mod_cast hm1
    subst this; simp at hy2
  · dsimp only [fq]
    have hev : (f.map (Int.castRingHom ℚ)).eval (x : ℚ) = ((f.eval x : ℤ) : ℚ) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
      push_cast; simp
    rw [hev, ← heq]; push_cast; rfl

/-! ### Part 5: Theorem 6 — Arbitrary-Degree `S`-Integral `k`-Full / Powerful Polynomial Values -/

private lemma nat_rad_pow_le_of_kfull_outside {n k : ℕ} {T : Finset ℕ} (hn : 0 < n)
    (hkfull : ∀ p : ℕ, p.Prime → p ∉ T → p ∣ n → p ^ k ∣ n) :
    (∏ p ∈ n.primeFactors \ T, p) ^ k ≤ n := by
  rw [← Finset.prod_pow]
  have hdvd : (∏ p ∈ n.primeFactors \ T, p ^ k) ∣ n := by
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∉ T ∧ p ∣ n) → (∏ p ∈ s, p ^ k) ∣ n := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha ih =>
        intro hmem
        rw [Finset.prod_insert ha]
        have ha_p := hmem a (Finset.mem_insert_self a t)
        have hda : a ^ k ∣ n := hkfull a ha_p.1 ha_p.2.1 ha_p.2.2
        have hdt : (∏ p ∈ t, p ^ k) ∣ n := ih fun p hp => hmem p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime (a ^ k) (∏ p ∈ t, p ^ k) := by
          refine Nat.Coprime.pow_left k ?_
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hpp := (hmem p (Finset.mem_insert_of_mem hp)).1
          have hne : a ≠ p := fun h => ha (h ▸ hp)
          exact ((Nat.coprime_primes ha_p.1 hpp).mpr hne).pow_right k
        exact hcop.mul_dvd_of_dvd_of_dvd hda hdt
    exact haux _ fun p hp => by
      have hm := Finset.mem_sdiff.mp hp
      have hpm := Nat.mem_primeFactors.mp hm.1
      exact ⟨hpm.1, hm.2, hpm.2.1⟩
  exact Nat.le_of_dvd hn hdvd

theorem unconditional_sintegral_poly_kfull : SIntegralPolyKFullStmt := by
  intro f hsqf hdeg2 S
  obtain ⟨N, f₀, hN_pos, hmap, hsqf₀, hdeg₀⟩ := exists_clear_den f hsqf
  let S' : Finset ℕ := S ∪ N.primeFactors
  let PS' : ℕ := ∏ p ∈ S'.filter Nat.Prime, p
  have hPS'_pos : 0 < PS' := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  let Mf : ℕ := max 1 (∑ i ∈ Finset.range (f₀.natDegree + 1), (f₀.coeff i).natAbs)
  have hMf_pos : 0 < Mf := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  -- Core uniform height bound for any `k` with `f.natDegree < k * (f.natDegree - 1)`
  have hX_uniform :
      {x : ℚ | IsSInt S x ∧ ∃ k : ℕ, 2 ≤ k ∧ f.natDegree < k * (f.natDegree - 1) ∧
        IsKFullOutside S k (f.eval x)}.Finite := by
    let k₀ : ℕ := if f.natDegree = 2 then 3 else 2
    have hk0_pos : 0 < k₀ := by dsimp only [k₀]; split_ifs <;> omega
    let ε : ℝ := 1 / 6
    have hε_pos : (0 : ℝ) < ε := by norm_num
    obtain ⟨C, hC_pos, hC⟩ :=
      unconditional_affine_granville_langevin f₀ hsqf₀ (by omega : 2 ≤ f₀.natDegree) ε hε_pos
    have hgap : (1 / 6 : ℝ) ≤ ((f.natDegree : ℝ) - 1 - ε) - (f.natDegree : ℝ) / (k₀ : ℝ) := by
      dsimp only [k₀, ε]
      split_ifs with hd2
      · rw [hd2]; norm_num
      · have hd3 : (3 : ℝ) ≤ (f.natDegree : ℝ) := by exact_mod_cast (show 3 ≤ f.natDegree by omega)
        linarith
    let K : ℝ := ((PS' : ℝ) * (Mf : ℝ)) / C
    let B : ℕ := Nat.ceil K ^ 6
    refine (finite_rat_of_height_le B).subset ?_
    rintro x ⟨hxS, k, hk2, hkd, hfx_ne, hkfull⟩
    have hk_ge_k0 : k₀ ≤ k := by
      dsimp only [k₀]; split_ifs with hd2
      · rw [hd2] at hkd; omega
      · exact hk2
    have hfev := eval_rat_eq_binaryFormEval_div f hN_pos hmap hdeg₀ x
    have hFne : binaryFormEval f₀ x.num (x.den : ℤ) ≠ 0 := by
      intro h0; rw [h0, Int.cast_zero, zero_div] at hfev; exact hfx_ne hfev
    have hEq_z : (f.eval x).num * ((N : ℤ) * (x.den : ℤ) ^ f.natDegree) =
        binaryFormEval f₀ x.num (x.den : ℤ) * ((f.eval x).den : ℤ) := by
      have hq : ((f.eval x).num : ℚ) * ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) =
          ((binaryFormEval f₀ x.num (x.den : ℤ) : ℤ) : ℚ) * ((f.eval x).den : ℚ) := by
        have h1 : f.eval x * ((f.eval x).den : ℚ) = ((f.eval x).num : ℚ) := by
          exact_mod_cast (f.eval x).mul_den_eq_num
        have h2 : f.eval x * ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) =
            ((binaryFormEval f₀ x.num (x.den : ℤ) : ℤ) : ℚ) := by
          rw [hfev]; field_simp [show (N : ℚ) ≠ 0 by exact_mod_cast hN_pos.ne',
            show (x.den : ℚ) ≠ 0 by exact_mod_cast x.pos.ne']
        linear_combination ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) * h1.symm +
          ((f.eval x).den : ℚ) * h2
      exact_mod_cast hq
    have hEq_nat : (f.eval x).num.natAbs * (N * x.den ^ f.natDegree) =
        (binaryFormEval f₀ x.num (x.den : ℤ)).natAbs * (f.eval x).den := by
      have := congrArg Int.natAbs hEq_z
      simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] using this
    -- Every prime `p ∉ S'` dividing `|F₀(u, v)|` actually divides `|F₀(u, v)|` to the `k`-th power!
    have hF_kfull : ∀ p : ℕ, p.Prime → p ∉ S' → p ∣ (binaryFormEval f₀ x.num (x.den : ℤ)).natAbs →
        p ^ k ∣ (binaryFormEval f₀ x.num (x.den : ℤ)).natAbs := by
      intro p hp hpS' hpF
      have hpS : p ∉ S := fun h => hpS' (Finset.mem_union_left _ h)
      have hpN : ¬ p ∣ N := fun h => hpS' (Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hp, h, hN_pos.ne'⟩))
      have hpxd : ¬ p ∣ x.den := fun h => hpS (hxS p hp h)
      have hcop_Nxd : Nat.Coprime p (N * x.den ^ f.natDegree) :=
        (hp.coprime_iff_not_dvd.mpr hpN).mul_right ((hp.coprime_iff_not_dvd.mpr hpxd).pow_right _)
      have hp_dvd_num : p ∣ (f.eval x).num.natAbs := by
        have h1 : p ∣ (f.eval x).num.natAbs * (N * x.den ^ f.natDegree) := by
          rw [hEq_nat]; exact hpF.trans (dvd_mul_right _ _)
        exact hcop_Nxd.dvd_of_dvd_mul_right h1
      have hpk_num : p ^ k ∣ (f.eval x).num.natAbs := hkfull p hp hpS hp_dvd_num
      have hcop_den : Nat.Coprime (p ^ k) (f.eval x).den := by
        have hcd : Nat.Coprime p (f.eval x).den :=
          (hp.coprime_iff_not_dvd.mpr fun hpd => by
            have := (f.eval x).reduced
            exact hp.not_dvd_one (this.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_num hpd))
        exact hcd.pow_left k
      have hpk_prod : p ^ k ∣ (binaryFormEval f₀ x.num (x.den : ℤ)).natAbs * (f.eval x).den := by
        rw [← hEq_nat]; exact hpk_num.trans (dvd_mul_right _ _)
      exact hcop_den.dvd_of_dvd_mul_right hpk_prod
    let R_out : ℕ := ∏ p ∈ (binaryFormEval f₀ x.num (x.den : ℤ)).natAbs.primeFactors \ S', p
    have hRout_pow : R_out ^ k ≤ (binaryFormEval f₀ x.num (x.den : ℤ)).natAbs :=
      nat_rad_pow_le_of_kfull_outside (Int.natAbs_pos.mpr hFne) hF_kfull
    have hrad_le : intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) ≤ PS' * R_out := by
      -- Split `primeFactors` of `x.den * F₀` into inside `S'` and outside `S'` directly
      let PF := ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)).natAbs.primeFactors
      have hPF_sub : PF ⊆ S'.filter Nat.Prime ∪
          ((binaryFormEval f₀ x.num (x.den : ℤ)).natAbs.primeFactors \ S') := by
        intro p hp
        have hpm := Nat.mem_primeFactors.mp hp
        by_cases hpS' : p ∈ S'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS', hpm.1⟩)
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hpS'⟩)
          have hpd := hpm.2.1
          rw [Int.natAbs_mul, Int.natAbs_natCast] at hpd
          rcases hpm.1.dvd_mul.mp hpd with hpxd | hpF
          · exact absurd (Finset.mem_union_left _ (hxS p hpm.1 hpxd)) hpS'
          · exact Nat.mem_primeFactors.mpr ⟨hpm.1, hpF, Int.natAbs_ne_zero.mpr hFne⟩
      have hdisj : Disjoint (S'.filter Nat.Prime)
          ((binaryFormEval f₀ x.num (x.den : ℤ)).natAbs.primeFactors \ S') :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mp hp1).1
      calc intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ))
          ≤ ∏ p ∈ S'.filter Nat.Prime ∪
              ((binaryFormEval f₀ x.num (x.den : ℤ)).natAbs.primeFactors \ S'), p :=
            Finset.prod_le_prod_of_subset_of_one_le hPF_sub fun p hp _ => by
              rcases Finset.mem_union.mp hp with h | h
              · exact (Finset.mem_filter.mp h).2.one_le
              · exact (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1).one_le
        _ = PS' * R_out := Finset.prod_union hdisj
    have hF_le : (binaryFormEval f₀ x.num (x.den : ℤ)).natAbs ≤ Mf * (ratHeight x) ^ f.natDegree := by
      have h1 := binaryFormEval_abs_le f₀ x.num (x.den : ℤ)
      have hMf_ge : ∑ i ∈ Finset.range (f₀.natDegree + 1), (f₀.coeff i).natAbs ≤ Mf := le_max_right _ _
      have h2 := h1.trans (Nat.mul_le_mul_right _ hMf_ge)
      rwa [hdeg₀, Int.natAbs_natCast] at h2
    have hH_ge1 : (1 : ℝ) ≤ (ratHeight x : ℝ) := by
      dsimp only [ratHeight]; exact_mod_cast le_trans x.pos (le_max_right _ _)
    have hRout_r : (R_out : ℝ) ≤ (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (k₀ : ℝ)) := by
      have hpow_r : (R_out : ℝ) ^ k ≤
          ((Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (k : ℝ))) ^ k := by
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        rw [mul_pow, ← Real.rpow_natCast ((ratHeight x : ℝ) ^ _),
          ← Real.rpow_mul (by linarith), div_mul_cancel₀ _ hk_ne, Real.rpow_natCast]
        have hMf_pow : (Mf : ℝ) ≤ (Mf : ℝ) ^ k := by
          simpa using pow_le_pow_right₀ (by exact_mod_cast hMf_pos : (1 : ℝ) ≤ (Mf : ℝ)) (show 1 ≤ k by omega)
        have hstep1 : (R_out : ℝ) ^ k ≤ (Mf : ℝ) * (ratHeight x : ℝ) ^ f.natDegree := by
          exact_mod_cast hRout_pow.trans hF_le
        calc (R_out : ℝ) ^ k
            ≤ (Mf : ℝ) * (ratHeight x : ℝ) ^ f.natDegree := hstep1
          _ ≤ (Mf : ℝ) ^ k * (ratHeight x : ℝ) ^ f.natDegree := by gcongr
      have hbase := le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (by positivity) hpow_r
      have hexp_le : (f.natDegree : ℝ) / (k : ℝ) ≤ (f.natDegree : ℝ) / (k₀ : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hk0_pos) (by exact_mod_cast hk_ge_k0)
      calc (R_out : ℝ)
          ≤ (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (k : ℝ)) := hbase
        _ ≤ (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (k₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH_ge1 hexp_le) (Nat.cast_nonneg _)
    have hgl := hC x.num (x.den : ℤ) (rat_isCoprime_num_den x) (by exact_mod_cast x.pos.ne') hFne
    rw [hdeg₀, Int.natAbs_natCast] at hgl
    have hcomb : C * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) - 1 - ε) ≤
        (PS' : ℝ) * (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (k₀ : ℝ)) := by
      calc C * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) - 1 - ε)
          ≤ (intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) : ℝ) := by
            simpa only [ratHeight] using hgl
        _ ≤ (PS' : ℝ) * (R_out : ℝ) := by exact_mod_cast hrad_le
        _ ≤ (PS' : ℝ) * ((Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (k₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hRout_r (Nat.cast_nonneg _)
        _ = (PS' : ℝ) * (Mf : ℝ) * (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (k₀ : ℝ)) := by ring
    have hH_rpow_pos : 0 < (ratHeight x : ℝ) ^ ((f.natDegree : ℝ) / (k₀ : ℝ)) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hH_sixth : (ratHeight x : ℝ) ^ (1 / 6 : ℝ) ≤ K := by
      have h1 : (ratHeight x : ℝ) ^ (((f.natDegree : ℝ) - 1 - ε) - (f.natDegree : ℝ) / (k₀ : ℝ)) ≤ K := by
        dsimp only [K]
        rw [Real.rpow_sub (by linarith : (0 : ℝ) < (ratHeight x : ℝ)),
          div_le_div_iff₀ hH_rpow_pos hC_pos]
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le hH_ge1 hgap).trans h1
    have hceil : (ratHeight x : ℝ) ^ (1 / 6 : ℝ) ≤ (Nat.ceil K : ℝ) := hH_sixth.trans (Nat.le_ceil _)
    have h6 := pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hceil 6
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at h6
    have h16 : (1 / 6 : ℝ) * (6 : ℕ) = 1 := by norm_num
    rw [h16, Real.rpow_one] at h6
    exact_mod_cast h6
  refine ⟨fun k hk2 hkd => hX_uniform.subset fun x ⟨hxS, hkf⟩ => ⟨hxS, k, hk2, hkd, hkf⟩, ?_⟩
  -- Simultaneous `(x, k)`: for each fixed `x`, any `q ∉ S` dividing `(f.eval x).num.natAbs` gives
  -- `2 ^ k ≤ q ^ k ≤ (f.eval x).num.natAbs`, bounding `k ≤ (f.eval x).num.natAbs`!
  refine (hX_uniform.biUnion fun x _ =>
    (Set.finite_Icc 0 (f.eval x).num.natAbs).image fun k => (x, k)).subset ?_
  rintro ⟨x, k⟩ ⟨hxS, hk2, hkd, ⟨q, hq_prime, hqS, hqdvd⟩, hfx_ne, hkfull⟩
  have hx_mem : x ∈ {x : ℚ | IsSInt S x ∧ ∃ k : ℕ, 2 ≤ k ∧ f.natDegree < k * (f.natDegree - 1) ∧
      IsKFullOutside S k (f.eval x)} := ⟨hxS, k, hk2, hkd, hfx_ne, hkfull⟩
  refine Set.mem_iUnion₂.mpr ⟨x, hx_mem, k, ⟨Nat.zero_le _, ?_⟩, rfl⟩
  have hqk : q ^ k ∣ (f.eval x).num.natAbs := hkfull q hq_prime hqS hqdvd
  have hnum_pos : 0 < (f.eval x).num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hfx_ne)
  have h2k : 2 ^ k ≤ (f.eval x).num.natAbs :=
    (Nat.pow_le_pow_left hq_prime.two_le k).trans (Nat.le_of_dvd hnum_pos hqk)
  exact Nat.lt_two_pow_self.le.trans h2k

/-! ### Part 6: Theorem 7 — Sharp `S`-Integral Polynomial Greatest Prime Factor Lower Bound (`d ≥ 2`) -/

private lemma intRad_nat_le_four_pow_maxPrimeFac (n : ℕ) :
    ∏ p ∈ n.primeFactors, p ≤ 4 ^ (maxPrimeFac n) := by
  have hrad_le_fac : (∏ p ∈ n.primeFactors, p) ≤
      UniqueFactorizationMonoid.radical (maxPrimeFac n).factorial := by
    have hsub : n.primeFactors ⊆ (maxPrimeFac n).factorial.primeFactors := fun p hp => by
      have hpm := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hpm.1,
        Nat.dvd_factorial hpm.1.pos (Finset.le_sup (f := id) hp), (Nat.factorial_pos _).ne'⟩
    have hrad_eq : UniqueFactorizationMonoid.radical (maxPrimeFac n).factorial =
        ∏ p ∈ (maxPrimeFac n).factorial.primeFactors, p :=
      Nat.radical_eq_prod_primeFactors (n := (maxPrimeFac n).factorial)
    rw [hrad_eq]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_le
  exact hrad_le_fac.trans (Theorems.Bridge.radical_factorial_le (maxPrimeFac n))

theorem unconditional_sintegral_poly_gpf_lower_bound : SIntegralPolyGPFLowerBoundStmt := by
  intro f hsqf hdeg2 S ε hε
  obtain ⟨N, f₀, hN_pos, hmap, hsqf₀, hdeg₀⟩ := exists_clear_den f hsqf
  let S' : Finset ℕ := S ∪ N.primeFactors
  let PS' : ℕ := ∏ p ∈ S'.filter Nat.Prime, p
  have hPS'_pos : 0 < PS' := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hlog4_pos : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  let ε' : ℝ := ε * Real.log 4
  have hε'_pos : 0 < ε' := mul_pos hε hlog4_pos
  obtain ⟨Cv, hCv_nn, hCv⟩ :=
    affine_granville_langevin_log f₀ hsqf₀ (by omega : 2 ≤ f₀.natDegree) hε'_pos
  let C : ℝ := (Cv + Real.log (PS' : ℝ)) / Real.log 4
  refine ⟨C, fun x hxS hfx_ne => ?_⟩
  have hfev := eval_rat_eq_binaryFormEval_div f hN_pos hmap hdeg₀ x
  have hFne : binaryFormEval f₀ x.num (x.den : ℤ) ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero, zero_div] at hfev; exact hfx_ne hfev
  have hEq_z : (f.eval x).num * ((N : ℤ) * (x.den : ℤ) ^ f.natDegree) =
      binaryFormEval f₀ x.num (x.den : ℤ) * ((f.eval x).den : ℤ) := by
    have hq : ((f.eval x).num : ℚ) * ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) =
        ((binaryFormEval f₀ x.num (x.den : ℤ) : ℤ) : ℚ) * ((f.eval x).den : ℚ) := by
      have h1 : f.eval x * ((f.eval x).den : ℚ) = ((f.eval x).num : ℚ) := by
        exact_mod_cast (f.eval x).mul_den_eq_num
      have h2 : f.eval x * ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) =
          ((binaryFormEval f₀ x.num (x.den : ℤ) : ℤ) : ℚ) := by
        rw [hfev]; field_simp [show (N : ℚ) ≠ 0 by exact_mod_cast hN_pos.ne',
          show (x.den : ℚ) ≠ 0 by exact_mod_cast x.pos.ne']
      linear_combination ((N : ℚ) * (x.den : ℚ) ^ f.natDegree) * h1.symm +
        ((f.eval x).den : ℚ) * h2
    exact_mod_cast hq
  have hEq_nat : (f.eval x).num.natAbs * (N * x.den ^ f.natDegree) =
      (binaryFormEval f₀ x.num (x.den : ℤ)).natAbs * (f.eval x).den := by
    have := congrArg Int.natAbs hEq_z
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] using this
  -- `intRad (x.den * F₀(u, v)) ≤ PS' * ∏_{p ∣ (f.eval x).num.natAbs} p`
  have hnum_pos : 0 < (f.eval x).num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hfx_ne)
  have hrad_le : intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) ≤
      PS' * (∏ p ∈ (f.eval x).num.natAbs.primeFactors, p) := by
    let PF := ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)).natAbs.primeFactors
    have hPF_sub : PF ⊆ S'.filter Nat.Prime ∪ (f.eval x).num.natAbs.primeFactors := by
      intro p hp
      have hpm := Nat.mem_primeFactors.mp hp
      by_cases hpS' : p ∈ S'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS', hpm.1⟩)
      · refine Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpm.1, ?_, hnum_pos.ne'⟩)
        have hpd := hpm.2.1
        rw [Int.natAbs_mul, Int.natAbs_natCast] at hpd
        rcases hpm.1.dvd_mul.mp hpd with hpxd | hpF
        · exact absurd (Finset.mem_union_left _ (hxS p hpm.1 hpxd)) hpS'
        · have hprod : p ∣ (f.eval x).num.natAbs * (N * x.den ^ f.natDegree) := by
            rw [hEq_nat]; exact hpF.trans (dvd_mul_right _ _)
          rcases hpm.1.dvd_mul.mp hprod with hpnum | hpNd
          · exact hpnum
          · rcases hpm.1.dvd_mul.mp hpNd with hpN | hpxdp
            · exact absurd (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpm.1, hpN, hN_pos.ne'⟩)) hpS'
            · exact absurd (Finset.mem_union_left _ (hxS p hpm.1 (hpm.1.dvd_of_dvd_pow hpxdp))) hpS'
    calc intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ))
        ≤ ∏ p ∈ S'.filter Nat.Prime ∪ (f.eval x).num.natAbs.primeFactors, p :=
          Finset.prod_le_prod_of_subset_of_one_le hPF_sub fun p hp _ => by
            rcases Finset.mem_union.mp hp with h | h
            · exact (Finset.mem_filter.mp h).2.one_le
            · exact (Nat.prime_of_mem_primeFactors h).one_le
      _ ≤ PS' * (∏ p ∈ (f.eval x).num.natAbs.primeFactors, p) := by
          rw [← Finset.prod_union_inter]
          exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
            (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2.pos)
  have hrad_4 : intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) ≤
      PS' * 4 ^ (maxPrimeFac (f.eval x).num.natAbs) :=
    hrad_le.trans (Nat.mul_le_mul_left _ (intRad_nat_le_four_pow_maxPrimeFac _))
  have hlog_rad : Real.log (intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) : ℝ) ≤
      Real.log (PS' : ℝ) + (maxPrimeFac (f.eval x).num.natAbs : ℝ) * Real.log 4 := by
    have h1 := Real.log_le_log
      (by exact_mod_cast intRad_pos _ : (0 : ℝ) < (intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) : ℝ))
      (by exact_mod_cast hrad_4 : (intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) : ℝ) ≤
        ((PS' * 4 ^ (maxPrimeFac (f.eval x).num.natAbs) : ℕ) : ℝ))
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by exact_mod_cast hPS'_pos.ne') (by positivity), Real.log_pow] at h1
    exact h1
  have hgl := hCv x.num (x.den : ℤ) (rat_isCoprime_num_den x) (by exact_mod_cast x.pos.ne') hFne
  rw [hdeg₀, Int.natAbs_natCast] at hgl
  have hchain : ((f.natDegree : ℝ) - 1 - ε * Real.log 4) * Real.log (ratHeight x : ℝ) -
      (Cv + Real.log (PS' : ℝ)) ≤ (maxPrimeFac (f.eval x).num.natAbs : ℝ) * Real.log 4 := by
    have hgl' : ((f.natDegree : ℝ) - 1 - ε * Real.log 4) * Real.log (ratHeight x : ℝ) - Cv ≤
        Real.log (intRad ((x.den : ℤ) * binaryFormEval f₀ x.num (x.den : ℤ)) : ℝ) := by
      simpa only [ratHeight, ε'] using hgl
    linarith
  have hdiv := (div_le_iff₀ hlog4_pos).mpr hchain
  have hlhs_eq : (((f.natDegree : ℝ) - 1 - ε * Real.log 4) * Real.log (ratHeight x : ℝ) -
      (Cv + Real.log (PS' : ℝ))) / Real.log 4 =
      (((f.natDegree : ℝ) - 1) / Real.log 4 - ε) * Real.log (ratHeight x : ℝ) - C := by
    dsimp only [C]
    field_simp [hlog4_pos.ne']
  rwa [hlhs_eq] at hdiv

end M16

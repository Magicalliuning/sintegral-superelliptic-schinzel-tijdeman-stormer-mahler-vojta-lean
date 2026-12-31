import Mathlib

/-!
# Statements: Sharp Affine Granville–Langevin (`d ≥ 2`), Arbitrary-Degree Størmer–Mahler
# `S`-Unit Polynomials, Full `S`-Integral Schinzel–Tijdeman / Bugeaud–Shorey Superelliptic
# Equations, `S`-Integral `k`-Full Polynomial Values, and Sharp `S`-Integral GPF Bounds (`M16`)

Pure-Mathlib statement definitions (zero upstream `abc-lean` imports).
The binary form evaluation `binaryFormEval f x y := MvPolynomial.eval ![x, y] (f.homogenize f.natDegree)`
matches `Theorems.thue` in `lsernau/abc-lean` verbatim.
-/

open scoped BigOperators Classical

namespace M16

/-- Homogeneous binary form `F(x, y) = y ^ d * f(x / y)` associated to `f ∈ ℤ[X]` of degree `d`. -/
noncomputable def binaryFormEval (f : Polynomial ℤ) (x y : ℤ) : ℤ :=
  MvPolynomial.eval ![x, y] (f.homogenize f.natDegree)

/-- Radical of an integer `z`: product of all distinct prime factors of `|z|`. -/
def intRad (z : ℤ) : ℕ :=
  ∏ p ∈ z.natAbs.primeFactors, p

/-- Greatest prime factor `P⁺(n)` (`0` if `n ≤ 1`). -/
def maxPrimeFac (n : ℕ) : ℕ :=
  n.primeFactors.sup id

/-- Multiplicative Weil height `H(x) = max(|num(x)|, den(x))` of a rational number `x ∈ ℚ`. -/
def ratHeight (x : ℚ) : ℕ :=
  max x.num.natAbs x.den

/-- A rational number `x ∈ ℚ` is an `S`-integer (`x ∈ ℤ_S`) iff every prime dividing `x.den`
lies in `S`. Every ordinary integer `n : ℤ` satisfies `IsSInt S (n : ℚ)` for all `S`. -/
def IsSInt (S : Finset ℕ) (x : ℚ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ x.den → p ∈ S

/-- A rational number `x ∈ ℚˣ` is an `S`-unit (`x ∈ ℤ_Sˣ`) iff `x ≠ 0` and every prime dividing
either `|x.num|` or `x.den` lies in `S`. -/
def IsSUnitRat (S : Finset ℕ) (x : ℚ) : Prop :=
  x ≠ 0 ∧ (∀ p : ℕ, p.Prime → p ∣ x.num.natAbs → p ∈ S) ∧
    (∀ p : ℕ, p.Prime → p ∣ x.den → p ∈ S)

/-- A nonzero rational `x ∈ ℚ` is `k`-full outside `S` iff every prime `p ∉ S` dividing `|x.num|`
divides it to at least the `k`-th power. For `S = ∅` and `x ∈ ℤ`, this is classical `k`-fullness. -/
def IsKFullOutside (S : Finset ℕ) (k : ℕ) (x : ℚ) : Prop :=
  x ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∉ S → p ∣ x.num.natAbs → p ^ k ∣ x.num.natAbs

/-- **Theorem 1 (Sharp Affine / `S`-Integral Granville–Langevin Inequality for ALL Degrees `d ≥ 2`)**:
for every `f ∈ ℤ[X]` squarefree over `ℚ` of degree `d ≥ 2` (including `d = 2`!) and every `ε > 0`,
there exists `C > 0` such that for all coprime integers `(x, y)` with `y * F(x, y) ≠ 0`,
`C * max(|x|, |y|) ^ (d - 1 - ε) ≤ rad(y * F(x, y))`. -/
def AffineGranvilleLangevinStmt : Prop :=
  ∀ (f : Polynomial ℤ), Squarefree (f.map (Int.castRingHom ℚ)) → 2 ≤ f.natDegree →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x y : ℤ, IsCoprime x y → y ≠ 0 → binaryFormEval f x y ≠ 0 →
        C * ((max x.natAbs y.natAbs : ℕ) : ℝ) ^ ((f.natDegree : ℝ) - 1 - ε) ≤
          (intRad (y * binaryFormEval f x y) : ℝ)

/-- **Theorem 2 (Arbitrary-Degree Størmer–Mahler `S`-Unit Polynomial Theorem, `d ≥ 2`)**:
for every squarefree `f ∈ ℚ[X]` of degree `d ≥ 2` and every finite set of primes `S`, only finitely
many `S`-integers `x ∈ ℤ_S` satisfy `f(x) ∈ ℤ_Sˣ`. Vastly generalizes Størmer's theorem
(`f(X) = X(X + 1)`, `x ∈ ℤ`) and Mahler's `S`-unit theorem to all degrees `d ≥ 2`. -/
def StormerMahlerSUnitPolyStmt : Prop :=
  ∀ (f : Polynomial ℚ), Squarefree f → 2 ≤ f.natDegree →
    ∀ S : Finset ℕ, {x : ℚ | IsSInt S x ∧ IsSUnitRat S (f.eval x)}.Finite

/-- **Theorem 3 (Full `S`-Integral Superelliptic Finiteness with Simultaneous Varying `S`-Unit
Coefficient `b ∈ ℤ_Sˣ` and Varying Exponent `m`)**:
for every squarefree `f ∈ ℚ[X]` of degree `d ≥ 2` and every finite set of primes `S`, only finitely
many `S`-integers `x ∈ ℤ_S` with `f(x) ≠ 0` admit ANY representation `f(x) = b * y ^ m` with
`b ∈ ℤ_Sˣ`, `y ∈ ℤ_S`, and `m ≥ 2` (`m ≥ 3` when `d = 2`). -/
def SIntegralSuperellipticUniformXStmt : Prop :=
  ∀ (f : Polynomial ℚ), Squarefree f → 2 ≤ f.natDegree →
    ∀ S : Finset ℕ,
      {x : ℚ | IsSInt S x ∧ f.eval x ≠ 0 ∧
        ∃ (b y : ℚ) (m : ℕ), IsSUnitRat S b ∧ IsSInt S y ∧
          2 ≤ m ∧ (f.natDegree = 2 → 3 ≤ m) ∧ f.eval x = b * y ^ m}.Finite

/-- **Theorem 4 (Complete `S`-Integral Schinzel–Tijdeman / Bugeaud–Shorey Simultaneous
4-Parameter Superelliptic Finiteness)**:
for every squarefree `f ∈ ℚ[X]` of degree `d ≥ 2`, every finite set of primes `S`, and every
nonzero `b ∈ ℚˣ`, only finitely many triples `(x, y, m) ∈ ℤ_S × ℤ_S × ℕ` with `y ∉ {0, 1, -1}`
and `m ≥ 2` (`m ≥ 3` when `d = 2`) satisfy `f(x) = b * y ^ m`. -/
def SchinzelTijdemanSIntegralStmt : Prop :=
  ∀ (f : Polynomial ℚ), Squarefree f → 2 ≤ f.natDegree →
    ∀ (S : Finset ℕ) (b : ℚ), b ≠ 0 →
      {p : ℚ × ℚ × ℕ | IsSInt S p.1 ∧ IsSInt S p.2.1 ∧
        p.2.1 ≠ 0 ∧ p.2.1 ≠ 1 ∧ p.2.1 ≠ -1 ∧
        2 ≤ p.2.2 ∧ (f.natDegree = 2 → 3 ≤ p.2.2) ∧
        f.eval p.1 = b * p.2.1 ^ p.2.2}.Finite

/-- **Theorem 5 (Classical Integer Schinzel–Tijdeman Theorem, 1976)**:
for every squarefree `f ∈ ℤ[X]` of degree `d ≥ 2` and nonzero `b ∈ ℤ`, only finitely many integer
triples `(x, y, m) ∈ ℤ × ℤ × ℕ` with `2 ≤ |y|` and `m ≥ 2` (`m ≥ 3` when `d = 2`) satisfy
`b * y ^ m = f(x)`. -/
def SchinzelTijdemanIntStmt : Prop :=
  ∀ (f : Polynomial ℤ), Squarefree (f.map (Int.castRingHom ℚ)) → 2 ≤ f.natDegree →
    ∀ b : ℤ, b ≠ 0 →
      {p : ℤ × ℤ × ℕ | 2 ≤ p.2.1.natAbs ∧ 2 ≤ p.2.2 ∧
        (f.natDegree = 2 → 3 ≤ p.2.2) ∧ b * p.2.1 ^ p.2.2 = f.eval p.1}.Finite

/-- **Theorem 6 (Arbitrary-Degree `S`-Integral `k`-Full / Powerful Polynomial Values — Fixed `k`
and Simultaneous `(x, k)`)**:
for every squarefree `f ∈ ℚ[X]` of degree `d ≥ 2` and every finite set of primes `S`:
1. For every `k ≥ 2` with `k * (d - 1) > d` (all powerful values `k = 2` for `d ≥ 3`; all
   cubefull values `k = 3` for `d = 2`), only finitely many `x ∈ ℤ_S` have `f(x)` `k`-full outside `S`.
2. Simultaneously over all `(x, k)` with `k * (d - 1) > d`, only finitely many pairs
   `(x, k) ∈ ℤ_S × ℕ` have `f(x)` `k`-full outside `S` and admitting at least one prime factor
   `q ∉ S` in its numerator `(f.eval x).num.natAbs`. -/
def SIntegralPolyKFullStmt : Prop :=
  ∀ (f : Polynomial ℚ), Squarefree f → 2 ≤ f.natDegree →
    ∀ S : Finset ℕ,
      (∀ k : ℕ, 2 ≤ k → f.natDegree < k * (f.natDegree - 1) →
        {x : ℚ | IsSInt S x ∧ IsKFullOutside S k (f.eval x)}.Finite) ∧
      {p : ℚ × ℕ | IsSInt S p.1 ∧ 2 ≤ p.2 ∧ f.natDegree < p.2 * (f.natDegree - 1) ∧
        (∃ q : ℕ, q.Prime ∧ q ∉ S ∧ q ∣ (f.eval p.1).num.natAbs) ∧
        IsKFullOutside S p.2 (f.eval p.1)}.Finite

/-- **Theorem 7 (Sharp `S`-Integral Polynomial Greatest Prime Factor Lower Bound, `d ≥ 2`)**:
for every squarefree `f ∈ ℚ[X]` of degree `d ≥ 2`, every finite set of primes `S`, and every
`ε > 0`, there exists `C : ℝ` such that every `S`-integer `x ∈ ℤ_S` with `f(x) ≠ 0` satisfies
`(((d : ℝ) - 1) / Real.log 4 - ε) * Real.log (ratHeight x) - C ≤ maxPrimeFac (f.eval x).num.natAbs`. -/
def SIntegralPolyGPFLowerBoundStmt : Prop :=
  ∀ (f : Polynomial ℚ), Squarefree f → 2 ≤ f.natDegree →
    ∀ (S : Finset ℕ) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, ∀ x : ℚ, IsSInt S x → f.eval x ≠ 0 →
        (((f.natDegree : ℝ) - 1) / Real.log 4 - ε) * Real.log (ratHeight x : ℝ) - C ≤
          (maxPrimeFac (f.eval x).num.natAbs : ℝ)

end M16

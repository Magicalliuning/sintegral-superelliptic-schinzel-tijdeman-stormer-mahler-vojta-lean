# Unconditional Sharp Affine Granville–Langevin (`d ≥ 2`), Arbitrary-Degree Størmer–Mahler, Full `S`-Integral & Classical Schinzel–Tijdeman Superelliptic Equations, `S`-Integral `k`-Full Polynomial Values, and Sharp `S`-Integral GPF Bounds (Lean 4)

An unconditional Lean 4 (`v4.36.0`) formalization proving seven classical Diophantine theorems across **all squarefree degrees `d ≥ 2`** and **all finite sets of primes `S`** from `lsernau/abc-lean`'s `Theorems.vojta_truncated` on `ℙ¹_ℚ` and Chebyshev's primorial bound `Theorems.Bridge.radical_factorial_le`.

> **Verification & Publication Scope Notice**
> All Lean modules, `#guard_msgs in #print axioms` checks, and SHA-256 checksums were verified directly by the author on the pinned Lean `v4.36.0` + `lsernau/abc-lean` (`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`) environment. This repository includes Palomar-compatible metadata (`formalization.yaml`, `palomar-metadata.json`, `comparator.json`, `replay.sh`), which has **not** yet been submitted to or accepted by Palomar.

## Main Theorems (`M16/Statement.lean`, 100% Pure Mathlib)

1. **`M16.unconditional_affine_granville_langevin` (`AffineGranvilleLangevinStmt`)** — **Sharp Affine / `S`-Integral Granville–Langevin Inequality for ALL Degrees `d ≥ 2`**:
   For every `f ∈ ℤ[X]` squarefree over `ℚ` of degree `d ≥ 2` (including quadratics `d = 2`!) and every `ε > 0`, there exists `C > 0` such that for all coprime integers `(x, y)` with `y ≠ 0` and `F(x, y) ≠ 0`,
   $$C \cdot \max(|x|, |y|)^{d - 1 - \varepsilon} \le \operatorname{rad}\!\bigl(y \cdot F(x, y)\bigr).$$
   Proved via an algebraic shift `f₁(X) = f(X + k)` (`f(k) ≠ 0`) and reversal `g(X) = X · f₁.reverse(X)` of squarefree degree `d + 1 ≥ 3`, reducing directly to `Theorems.vojta_truncated` on `ℙ¹_ℚ`.

2. **`M16.unconditional_stormer_mahler_sunit_poly` (`StormerMahlerSUnitPolyStmt`)** — **Arbitrary-Degree Størmer–Mahler `S`-Unit Polynomial Theorem (`d ≥ 2`)**:
   For every squarefree `f ∈ ℚ[X]` of degree `d ≥ 2` and every finite set of primes `S`, only finitely many `S`-integers `x ∈ ℤ_S` satisfy `f(x) ∈ ℤ_Sˣ`. Generalizes Størmer (1897) and Mahler (1933) to all squarefree polynomials of degree `d ≥ 2` over `ℤ_S`.

3. **`M16.unconditional_sintegral_superelliptic_uniform_x` (`SIntegralSuperellipticUniformXStmt`)** — **Full `S`-Integral Superelliptic Finiteness with Simultaneous Varying `S`-Unit Coefficient & Varying Exponent**:
   For every squarefree `f ∈ ℚ[X]` of degree `d ≥ 2` and every finite set of primes `S`, only finitely many `S`-integers `x ∈ ℤ_S` with `f(x) ≠ 0` satisfy `f(x) = b · y ^ m` for *any* `b ∈ ℤ_Sˣ`, *any* `y ∈ ℤ_S`, and *any* `m ≥ 2` (`m ≥ 3` when `d = 2`).

4. **`M16.unconditional_schinzel_tijdeman_sintegral` (`SchinzelTijdemanSIntegralStmt`)** — **Complete `S`-Integral Schinzel–Tijdeman / Bugeaud–Shorey Simultaneous Superelliptic Theorem**:
   For every squarefree `f ∈ ℚ[X]` of degree `d ≥ 2`, every finite set of primes `S`, and every nonzero `b ∈ ℚˣ`, only finitely many triples `(x, y, m) ∈ ℤ_S × ℤ_S × ℕ` with `y ∉ {0, 1, -1}` and `m ≥ 2` (`m ≥ 3` when `d = 2`) satisfy `f(x) = b · y ^ m`.

5. **`M16.unconditional_schinzel_tijdeman_int` (`SchinzelTijdemanIntStmt`)** — **Classical Integer Schinzel–Tijdeman Theorem (1976)**:
   For every squarefree `f ∈ ℤ[X]` of degree `d ≥ 2` and nonzero `b ∈ ℤ`, only finitely many integer triples `(x, y, m) ∈ ℤ × ℤ × ℕ` with `|y| ≥ 2` and `m ≥ 2` (`m ≥ 3` when `d = 2`) satisfy `b · y ^ m = f(x)`.

6. **`M16.unconditional_sintegral_poly_kfull` (`SIntegralPolyKFullStmt`)** — **Arbitrary-Degree `S`-Integral `k`-Full / Powerful Polynomial Values (Fixed `k` and Simultaneous `(x, k)`)**:
   For every squarefree `f ∈ ℚ[X]` of degree `d ≥ 2` and every finite set of primes `S`:
   - For every `k ≥ 2` with `k(d - 1) > d` (all powerful values `k = 2` for `d ≥ 3`; all cubefull values `k = 3` for `d = 2`), only finitely many `x ∈ ℤ_S` have `f(x)` `k`-full outside `S`.
   - Simultaneously over all `(x, k)` with `k(d - 1) > d`, only finitely many pairs `(x, k) ∈ ℤ_S × ℕ` have `f(x)` `k`-full outside `S` and admitting at least one prime factor `q ∉ S` in its numerator.

7. **`M16.unconditional_sintegral_poly_gpf_lower_bound` (`SIntegralPolyGPFLowerBoundStmt`)** — **Sharp `S`-Integral Polynomial Greatest Prime Factor Lower Bound (`d ≥ 2`)**:
   For every squarefree `f ∈ ℚ[X]` of degree `d ≥ 2`, every finite set of primes `S`, and every `ε > 0`, there exists `C ∈ ℝ` such that every `x ∈ ℤ_S` with `f(x) ≠ 0` satisfies
   $$\left(\frac{d - 1}{\log 4} - \varepsilon\right)\log H(x) - C \le P^+\!\bigl(\operatorname{num}(f(x))\bigr).$$

## Repository Structure

| File | Lines | Role |
|---|---:|---|
| `M16/Statement.lean` | 131 | Pure-Mathlib definitions and all 7 theorem statements (zero `abc-lean` imports) |
| `M16/VojtaHomog.lean` | 574 | Homogeneous binary-form radical lower bound via `Theorems.vojta_truncated` on `ℙ¹_ℚ` |
| `M16/SIntegralSuperelliptic.lean` | 1,224 | Denominator clearing, shift-reversal affine Granville–Langevin (`d ≥ 2`), and complete proofs of Theorems 1–7 |
| `M16/Audit.lean` | 49 | Exact signature verification and `#guard_msgs in #print axioms` audit for all 7 theorems |
| `M16.lean` | 4 | Root import entrypoint |

## Upstream Dependencies

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: pinned revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (from `lsernau/abc-lean`)
- **`lsernau/abc-lean`**: commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (MIT-licensed; independently verified at `https://math.mit.edu/~drew/abc-lean/`), using `Theorems.vojta_truncated` and `Theorems.Bridge.radical_factorial_le`.

## Replay

See `replay.sh` and `VERIFICATION.md` for full build commands, timing/RSS logs, and SHA-256 checksums.

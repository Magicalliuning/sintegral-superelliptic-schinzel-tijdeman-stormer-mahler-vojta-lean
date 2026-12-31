# Verification Report (`M16`)

- **Date**: 2026-12-31 (CST)
- **Scope**: Author-side full compilation, signature audit, `#guard_msgs in #print axioms` check, forbidden-token audit, and SHA-256 parity check. Not yet submitted to or accepted by Palomar.
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Upstream base**: `lsernau/abc-lean` @ `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Build flags**: `lean -j2 -M8704 --root=.` (default `maxHeartbeats = 200000`, 0 errors, 0 warnings)

## Module Build Summary

| Module | Lines | Elapsed (s) | Peak RSS (GiB) | Errors / Warnings |
|---|---:|---:|---:|---|
| `M16.Statement` | 131 | 37.24 | 6.57 | 0 / 0 |
| `M16.VojtaHomog` | 574 | 147.12 | 7.07 | 0 / 0 |
| `M16.SIntegralSuperelliptic` | 1,224 | 135.28 | 6.69 | 0 / 0 |
| `M16.Audit` | 49 | 342.26 | 6.40 | 0 / 0 |
| `M16` (root) | 4 | 117.89 | 6.80 | 0 / 0 |
| **Total** | **1,982** | **779.79** | **≤ 7.07** | **0 / 0** |

## Axiom & Forbidden-Token Audit

- Every theorem in `M16/Audit.lean` passed `#guard_msgs in #print axioms` with strictly `[propext, Classical.choice, Quot.sound]`:
  - `M16.unconditional_affine_granville_langevin`
  - `M16.unconditional_stormer_mahler_sunit_poly`
  - `M16.unconditional_sintegral_superelliptic_uniform_x`
  - `M16.unconditional_schinzel_tijdeman_sintegral`
  - `M16.unconditional_schinzel_tijdeman_int`
  - `M16.unconditional_sintegral_poly_kfull`
  - `M16.unconditional_sintegral_poly_gpf_lower_bound`
- Full regex scan for `sorry|admit|axiom|native_decide|unsafe|implemented_by|extern` across all Lean source files found **0 code occurrences** (the sole text match is the English verb `"admit"` inside the doc-comment at `M16/Statement.lean:71`).

## SHA-256 Parity (Local = Remote Verified Build)

```text
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
20542270224c5b72ad656a1b602c3af97df815757ed3d51d650becf9f684adbf  lakefile.toml
f6b18ae1bdbcf1c9ba16415d006366532efa16a0377396cc8f972b2e105708e0  M16.lean
30a00c3773c9b358e51f5cb2a5e9aa01c733434e5069b4bee88a9a54ea77d088  M16/Audit.lean
1ee1cb15baad0532c2c134181b30dd61026ae015d6668685c9ed9f18329ba5d0  M16/SIntegralSuperelliptic.lean
c0bc5960a3a6f966f6c43d2acf8a4ffd039815a4b092d0b51614b17e85c6df6d  M16/Statement.lean
b0970c9fc127ce317df4cd969fddc24d6bdc31dc4b36544930e575da5e07077f  M16/VojtaHomog.lean
```

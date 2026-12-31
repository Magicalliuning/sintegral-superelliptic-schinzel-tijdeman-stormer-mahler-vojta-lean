import M16.SIntegralSuperelliptic

/-!
# Audit (`M16.Audit`)

Type-checks all seven theorem signatures against `M16.Statement` and verifies via
`#guard_msgs in #print axioms` that every theorem depends solely on the three standard
Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace M16.Audit

example : M16.AffineGranvilleLangevinStmt := M16.unconditional_affine_granville_langevin
example : M16.StormerMahlerSUnitPolyStmt := M16.unconditional_stormer_mahler_sunit_poly
example : M16.SIntegralSuperellipticUniformXStmt := M16.unconditional_sintegral_superelliptic_uniform_x
example : M16.SchinzelTijdemanSIntegralStmt := M16.unconditional_schinzel_tijdeman_sintegral
example : M16.SchinzelTijdemanIntStmt := M16.unconditional_schinzel_tijdeman_int
example : M16.SIntegralPolyKFullStmt := M16.unconditional_sintegral_poly_kfull
example : M16.SIntegralPolyGPFLowerBoundStmt := M16.unconditional_sintegral_poly_gpf_lower_bound

/-- info: 'M16.unconditional_affine_granville_langevin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M16.unconditional_affine_granville_langevin

/-- info: 'M16.unconditional_stormer_mahler_sunit_poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M16.unconditional_stormer_mahler_sunit_poly

/-- info: 'M16.unconditional_sintegral_superelliptic_uniform_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M16.unconditional_sintegral_superelliptic_uniform_x

/-- info: 'M16.unconditional_schinzel_tijdeman_sintegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M16.unconditional_schinzel_tijdeman_sintegral

/-- info: 'M16.unconditional_schinzel_tijdeman_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M16.unconditional_schinzel_tijdeman_int

/-- info: 'M16.unconditional_sintegral_poly_kfull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M16.unconditional_sintegral_poly_kfull

/-- info: 'M16.unconditional_sintegral_poly_gpf_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M16.unconditional_sintegral_poly_gpf_lower_bound

end M16.Audit

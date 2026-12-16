import Field8904
/-! Prints the statement and the axioms of the main theorem. Expected axioms: only Lean's standard
`propext`, `Classical.choice` and `Quot.sound`. In particular no `Lean.ofReduceBool` (no
`native_decide`): every computation is checked by the kernel. -/
#check @Field8904.classGroup_contains_Z3_pow_9
#print axioms Field8904.classGroup_contains_Z3_pow_9
#print axioms Field8904.gen_cube
#print axioms Field8904.points_checked

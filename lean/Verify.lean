import Mraf

/-! Inspect the actual statements and their axiom dependencies. -/

#check Mraf.permutation_amplification
#check Mraf.caterpillar_reduction_correct
#check Mraf.caterpillar_exact_recovery
#check Mraf.reduction_size_bound

#print axioms Mraf.resource_coloring
#print axioms Mraf.InflatedColoring.local_dichotomy
#print axioms Mraf.InflatedColoring.recover
#print axioms Mraf.inflatedColoring_iff_sourceColoring
#print axioms Mraf.permutation_amplification
#print axioms Mraf.quartetMraf_le_sourceOpt
#print axioms Mraf.gap_reduction
#print axioms Mraf.caterpillar_reduction_correct
#print axioms Mraf.caterpillar_exact_recovery
#print axioms Mraf.reduction_preserves_answer
#print axioms Mraf.reduction_size_bound
#print axioms Mraf.example_inflated_values
#print axioms Mraf.example_source_optimum
#print axioms Mraf.example_inflated_optimum

#check Mraf.uniform_reduction_correct
#check Mraf.uniform_exact_recovery
#check Mraf.uniformReduction_size
#print axioms Mraf.uniform_half_step_arithmetic
#print axioms Mraf.uniform_half_step
#print axioms Mraf.uniform_exact_recovery
#print axioms Mraf.uniform_reduction_correct
#print axioms Mraf.uniformReduction_preserves_answer
#print axioms Mraf.uniformReduction_size

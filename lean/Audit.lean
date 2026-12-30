import Capped

/-! Each statement below is audited on the freshly built objects. -/
example : 977 ≤ ramsey 8 16 ∧ 1104 ≤ ramsey 8 17 ∧ 1273 ≤ ramsey 8 18 ∧
    1548 ≤ ramsey 8 20 ∧ 1717 ≤ ramsey 8 21 := CappedKernelFive.all_five

example : 977 ≤ ramsey 8 16 ∧ 1104 ≤ ramsey 8 17 ∧ 1273 ≤ ramsey 8 18 ∧
    1548 ≤ ramsey 8 20 ∧ 1717 ≤ ramsey 8 21 := CappedTheory.five_from_bases

#check CappedKernelFive.all_five
#check CappedKernelChain.sharp
#check CappedTheory.criterion
#check CappedTheory.independence_of_maximum
#check CappedPaper.Rules
#check CappedPaper.criterion
#check CappedPaper.lower_bound
#check CappedKernelRed.normalized_word_counts
#check Capped21.independent_block_count
#print axioms CappedPaper.within_spec
#print axioms CappedPaper.between_spec
#print axioms CappedPaper.matching_spec
#print axioms CappedPaper.from_recipe
#print axioms CappedPaper.Rules.unique
#print axioms CappedPaper.exists_unique
#print axioms CappedPaper.criterion
#print axioms CappedPaper.independence
#print axioms CappedPaper.independence_of_maximum
#print axioms CappedPaper.lower_bound
#print axioms CappedKernelRed.normalized_word_counts
#print axioms CappedKernelRed.forcedMask_spec
#print axioms Capped21.option_masks_nodup
#print axioms Capped21.independent_block_masks
#print axioms Capped21.independent_block_count
#print axioms CappedKernelChain.table_size
#print axioms CappedTheory.criterion
#print axioms CappedTheory.five_from_bases
#print axioms CappedTheory.lower_of_base
#print axioms CappedTheory.red_iff
#print axioms CappedTheory.blue_iff
#print axioms CappedTheory.independence
#print axioms CappedTheory.independence_of_maximum
#print axioms CappedTheory.quotient_alpha_eq
#print axioms CappedTheory.small_lower
#print axioms CappedKernelRed.red_necessary
#print axioms CappedTheory.r8_16_base
#print axioms CappedTheory.r8_17_base
#print axioms CappedTheory.r8_18_base
#print axioms CappedTheory.r8_20_base
#print axioms CappedTheory.r8_21_base
#print axioms CappedKernelFive.all_five
#print axioms CappedKernelChain.sharp
#print axioms CappedKernelSearch.run_sound
#print axioms CappedKernelSearch.quotient
#print axioms CappedKernelMatrix.checkRows_sound
#print axioms CappedKernelRed.red_of_singletons
#print axioms CappedKernelRed.noSingletons_of_patterns
#print axioms CappedChainExtraction.chainCertificate_of_independent
#print axioms Capped21.options_complete_proof
#print axioms CappedGraph6.check_sound
#print axioms CappedGraph6.encode_injective
#print axioms CappedKernelFive.FileWitness.properties
#print axioms CappedKernelFive.edgeFinset_card_triangle
#print axioms CappedKernelFive.r8_16_file_witness
#print axioms CappedKernelFive.r8_17_file_witness
#print axioms CappedKernelFive.r8_18_file_witness
#print axioms CappedKernelFive.r8_20_file_witness
#print axioms CappedKernelFive.r8_21_file_witness

#check CappedKernelFive.r8_16_witness
#check CappedKernelFive.r8_16_exact
#check CappedKernelFive.r8_16_lower
#print axioms CappedKernelMatrix.r8_16_eq
#print axioms CappedKernelQ16.checked
#print axioms CappedKernelRed.r8_16_patterns
#print axioms CappedKernelBlue.r8_16_blue
#print axioms CappedKernelFive.r8_16_witness
#print axioms CappedKernelFive.r8_16_lower
#print axioms CappedKernelFive.r8_16_exact
#print axioms CappedKernelFive.r8_16_edges
#print axioms CappedRecipeFiles.r8_16_recipe
#print axioms CappedKernelFive.q16_exact

#check CappedKernelFive.r8_17_witness
#check CappedKernelFive.r8_17_exact
#check CappedKernelFive.r8_17_lower
#print axioms CappedKernelMatrix.r8_17_eq
#print axioms CappedKernelQ17.checked
#print axioms CappedKernelRed.r8_17_patterns
#print axioms CappedKernelBlue.r8_17_blue
#print axioms CappedKernelFive.r8_17_witness
#print axioms CappedKernelFive.r8_17_lower
#print axioms CappedKernelFive.r8_17_exact
#print axioms CappedKernelFive.r8_17_edges
#print axioms CappedRecipeFiles.r8_17_recipe
#print axioms CappedKernelFive.q17_exact

#check CappedKernelFive.r8_18_witness
#check CappedKernelFive.r8_18_exact
#check CappedKernelFive.r8_18_lower
#print axioms CappedKernelMatrix.r8_18_eq
#print axioms CappedKernelQ18.checked
#print axioms CappedKernelRed.r8_18_patterns
#print axioms CappedKernelBlue.r8_18_blue
#print axioms CappedKernelFive.r8_18_witness
#print axioms CappedKernelFive.r8_18_lower
#print axioms CappedKernelFive.r8_18_exact
#print axioms CappedKernelFive.r8_18_edges
#print axioms CappedRecipeFiles.r8_18_recipe
#print axioms CappedKernelFive.q18_exact

#check CappedKernelFive.r8_20_witness
#check CappedKernelFive.r8_20_exact
#check CappedKernelFive.r8_20_lower
#print axioms CappedKernelMatrix.r8_20_eq
#print axioms CappedKernelQ20.checked
#print axioms CappedKernelRed.r8_20_patterns
#print axioms CappedKernelBlue.r8_20_blue
#print axioms CappedKernelFive.r8_20_witness
#print axioms CappedKernelFive.r8_20_lower
#print axioms CappedKernelFive.r8_20_exact
#print axioms CappedKernelFive.r8_20_edges
#print axioms CappedRecipeFiles.r8_20_recipe
#print axioms CappedKernelFive.q20_exact

#check CappedKernelFive.r8_21_witness
#check CappedKernelFive.r8_21_exact
#check CappedKernelFive.r8_21_lower
#print axioms CappedKernelMatrix.r8_21_eq
#print axioms CappedKernelQ21.checked
#print axioms CappedKernelRed.r8_21_patterns
#print axioms CappedKernelBlue.r8_21_blue
#print axioms CappedKernelFive.r8_21_witness
#print axioms CappedKernelFive.r8_21_lower
#print axioms CappedKernelFive.r8_21_exact
#print axioms CappedKernelFive.r8_21_edges
#print axioms CappedRecipeFiles.r8_21_recipe
#print axioms CappedKernelFive.q21_exact

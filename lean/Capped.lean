import Capped.Files
import Capped.Edges
import Capped.RecipeFiles
import Capped.BaseCases
import Capped.Paper
import Capped.Words
import Capped.OptionCount

/-!
# Ramsey lower bounds from capped lifts

* `CappedKernelFive.all_five` gives the five numerical lower bounds.
* `CappedKernelFive.r8_16_witness` through `r8_21_witness` identify the
  concrete matrices and exclude the two monochromatic cliques.
* The corresponding `_exact` theorems determine both graph parameters.
* The `_edges` theorems count edges of the same graphs.
* The `_file_witness` theorems certify the accompanying graph6 files.
* `CappedRecipeFiles` checks the literal text of the five JSON recipes.
* `CappedKernelChain.sharp` gives the optimum over the option chains at
  every height, including heights beyond those used in the five proofs.
* `CappedTheory.criterion` characterizes the construction on arbitrary
  ordered bases with distinct independent centres. It explains the
  threshold of ten and the role of the twelve forbidden patterns.
* `CappedTheory.five_from_bases` instantiates that characterization.
* `CappedPaper.criterion` states the same result for ordinary simple
  graphs satisfying the four mathematical rules in `CappedPaper.Rules`.
* `CappedKernelRed.normalized_word_counts` counts the 36 words and
  `Capped21.independent_block_count` counts the 410 single-block options.
-/

import FullMatrix.Certificates
import FullMatrix.File16
import FullMatrix.File17
import FullMatrix.File18
import FullMatrix.File20
import FullMatrix.File21

/-!
# All five Ramsey certificates, including all fifteen literal files

The recipe, both encodings, graph parameters and clique exclusions
refer to the same labelled graph on the indicated vertex set.
-/
namespace CappedKernelFive
open CappedMatrixData CappedRecipes

theorem r8_16_certificate :
    Certificate 976 16 191357 r8_16 CappedRecipeFiles.digest16
      CappedRecipeFiles.file16 CappedGraph6.file16 CappedFullMatrix.file16 :=
  ⟨r8_16_lower, rfl, rfl, by decide, by decide, CappedRecipeFiles.r8_16_recipe,
    rows_r8_16, CappedKernelMatrix.r8_16_eq,
    CappedGraph6.r8_16_file, CappedFullMatrix.r8_16_matrix, r8_16_edges,
    r8_16_witness.1, r8_16_witness.2, r8_16_exact⟩

theorem r8_17_certificate :
    Certificate 1103 17 243626 r8_17 CappedRecipeFiles.digest17
      CappedRecipeFiles.file17 CappedGraph6.file17 CappedFullMatrix.file17 :=
  ⟨r8_17_lower, rfl, rfl, by decide, by decide, CappedRecipeFiles.r8_17_recipe,
    rows_r8_17, CappedKernelMatrix.r8_17_eq,
    CappedGraph6.r8_17_file, CappedFullMatrix.r8_17_matrix, r8_17_edges,
    r8_17_witness.1, r8_17_witness.2, r8_17_exact⟩

theorem r8_18_certificate :
    Certificate 1272 18 313893 r8_18 CappedRecipeFiles.digest18
      CappedRecipeFiles.file18 CappedGraph6.file18 CappedFullMatrix.file18 :=
  ⟨r8_18_lower, rfl, rfl, by decide, by decide, CappedRecipeFiles.r8_18_recipe,
    rows_r8_18, CappedKernelMatrix.r8_18_eq,
    CappedGraph6.r8_18_file, CappedFullMatrix.r8_18_matrix, r8_18_edges,
    r8_18_witness.1, r8_18_witness.2, r8_18_exact⟩

theorem r8_20_certificate :
    Certificate 1547 20 452599 r8_20 CappedRecipeFiles.digest20
      CappedRecipeFiles.file20 CappedGraph6.file20 CappedFullMatrix.file20 :=
  ⟨r8_20_lower, rfl, rfl, by decide, by decide, CappedRecipeFiles.r8_20_recipe,
    rows_r8_20, CappedKernelMatrix.r8_20_eq,
    CappedGraph6.r8_20_file, CappedFullMatrix.r8_20_matrix, r8_20_edges,
    r8_20_witness.1, r8_20_witness.2, r8_20_exact⟩

theorem r8_21_certificate :
    Certificate 1716 21 545650 r8_21 CappedRecipeFiles.digest21
      CappedRecipeFiles.file21 CappedGraph6.file21 CappedFullMatrix.file21 :=
  ⟨r8_21_lower, rfl, rfl, by decide, by decide, CappedRecipeFiles.r8_21_recipe,
    rows_r8_21, CappedKernelMatrix.r8_21_eq,
    CappedGraph6.r8_21_file, CappedFullMatrix.r8_21_matrix, r8_21_edges,
    r8_21_witness.1, r8_21_witness.2, r8_21_exact⟩

theorem all_certificates :
    Certificate 976 16 191357 r8_16 CappedRecipeFiles.digest16
      CappedRecipeFiles.file16 CappedGraph6.file16 CappedFullMatrix.file16 ∧
    Certificate 1103 17 243626 r8_17 CappedRecipeFiles.digest17
      CappedRecipeFiles.file17 CappedGraph6.file17 CappedFullMatrix.file17 ∧
    Certificate 1272 18 313893 r8_18 CappedRecipeFiles.digest18
      CappedRecipeFiles.file18 CappedGraph6.file18 CappedFullMatrix.file18 ∧
    Certificate 1547 20 452599 r8_20 CappedRecipeFiles.digest20
      CappedRecipeFiles.file20 CappedGraph6.file20 CappedFullMatrix.file20 ∧
    Certificate 1716 21 545650 r8_21 CappedRecipeFiles.digest21
      CappedRecipeFiles.file21 CappedGraph6.file21 CappedFullMatrix.file21 :=
  ⟨r8_16_certificate,
    r8_17_certificate,
    r8_18_certificate,
    r8_20_certificate,
    r8_21_certificate⟩

end CappedKernelFive

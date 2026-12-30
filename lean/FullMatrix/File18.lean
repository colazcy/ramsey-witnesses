import FullMatrix.Check
import FullMatrix.Text

namespace CappedFullMatrix
open Witness CappedRecipes CappedMatrixData CappedKernelMatrix

set_option maxRecDepth 5000000
set_option maxHeartbeats 400000000

def file18 : String := include_str "../graphs/r8_18/witness.matrix"
private def full18 : List Nat := matrix_rows% file18
private theorem text18 : file18 = matrixText 1272 full18 := by check_matrix_text

theorem r8_18_matrix : render (rowGraph 1272 rows_r8_18) = file18 :=
  checked_text (r := r8_18) (ws := full18) r8_18_eq (by decide +kernel) text18

end CappedFullMatrix

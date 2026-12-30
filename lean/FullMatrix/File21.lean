import FullMatrix.Check
import FullMatrix.Text

namespace CappedFullMatrix
open Witness CappedRecipes CappedMatrixData CappedKernelMatrix

set_option maxRecDepth 5000000
set_option maxHeartbeats 400000000

def file21 : String := include_str "../graphs/r8_21/witness.matrix"
private def full21 : List Nat := matrix_rows% file21
private theorem text21 : file21 = matrixText 1716 full21 := by check_matrix_text

theorem r8_21_matrix : render (rowGraph 1716 rows_r8_21) = file21 :=
  checked_text (r := r8_21) (ws := full21) r8_21_eq (by decide +kernel) text21

end CappedFullMatrix

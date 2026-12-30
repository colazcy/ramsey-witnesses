import FullMatrix.Check
import FullMatrix.Text

namespace CappedFullMatrix
open Witness CappedRecipes CappedMatrixData CappedKernelMatrix

set_option maxRecDepth 5000000
set_option maxHeartbeats 400000000

def file17 : String := include_str "../graphs/r8_17/witness.matrix"
private def full17 : List Nat := matrix_rows% file17
private theorem text17 : file17 = matrixText 1103 full17 := by check_matrix_text

theorem r8_17_matrix : render (rowGraph 1103 rows_r8_17) = file17 :=
  checked_text (r := r8_17) (ws := full17) r8_17_eq (by decide +kernel) text17

end CappedFullMatrix

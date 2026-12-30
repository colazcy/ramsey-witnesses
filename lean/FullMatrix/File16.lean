import FullMatrix.Check
import FullMatrix.Text

namespace CappedFullMatrix
open Witness CappedRecipes CappedMatrixData CappedKernelMatrix

set_option maxRecDepth 5000000
set_option maxHeartbeats 400000000

def file16 : String := include_str "../graphs/r8_16/witness.matrix"
private def full16 : List Nat := matrix_rows% file16
private theorem text16 : file16 = matrixText 976 full16 := by check_matrix_text

theorem r8_16_matrix : render (rowGraph 976 rows_r8_16) = file16 :=
  checked_text (r := r8_16) (ws := full16) r8_16_eq (by decide +kernel) text16

end CappedFullMatrix

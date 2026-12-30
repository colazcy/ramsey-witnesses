import FullMatrix.Check
import FullMatrix.Text

namespace CappedFullMatrix
open Witness CappedRecipes CappedMatrixData CappedKernelMatrix

set_option maxRecDepth 5000000
set_option maxHeartbeats 400000000

def file20 : String := include_str "../graphs/r8_20/witness.matrix"
private def full20 : List Nat := matrix_rows% file20
private theorem text20 : file20 = matrixText 1547 full20 := by check_matrix_text

theorem r8_20_matrix : render (rowGraph 1547 rows_r8_20) = file20 :=
  checked_text (r := r8_20) (ws := full20) r8_20_eq (by decide +kernel) text20

end CappedFullMatrix

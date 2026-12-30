import Capped.Graph6Check
import Capped.Graph6
import Capped.MatrixData

namespace CappedGraph6
open Witness CappedMatrixData

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def file16 : String := include_str "../graphs/r8_16/witness.g6"
private def words16 : List (Nat × Nat) := graph6_words% file16
private theorem packed16 : file16 = whole 976 words16 := by check_graph6

theorem r8_16_file : encode (rowGraph 976 rows_r8_16) = file16 :=
  (check_sound (ws := words16) (by decide +kernel)).trans packed16.symm

end CappedGraph6

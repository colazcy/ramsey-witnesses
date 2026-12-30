import Capped.Graph6Check
import Capped.Graph6
import Capped.MatrixData

namespace CappedGraph6
open Witness CappedMatrixData

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def file21 : String := include_str "../graphs/r8_21/witness.g6"
private def words21 : List (Nat × Nat) := graph6_words% file21
private theorem packed21 : file21 = whole 1716 words21 := by check_graph6

theorem r8_21_file : encode (rowGraph 1716 rows_r8_21) = file21 :=
  (check_sound (ws := words21) (by decide +kernel)).trans packed21.symm

end CappedGraph6

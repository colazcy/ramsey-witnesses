import Capped.Graph6Check
import Capped.Graph6
import Capped.MatrixData

namespace CappedGraph6
open Witness CappedMatrixData

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def file20 : String := include_str "../graphs/r8_20/witness.g6"
private def words20 : List (Nat × Nat) := graph6_words% file20
private theorem packed20 : file20 = whole 1547 words20 := by check_graph6

theorem r8_20_file : encode (rowGraph 1547 rows_r8_20) = file20 :=
  (check_sound (ws := words20) (by decide +kernel)).trans packed20.symm

end CappedGraph6

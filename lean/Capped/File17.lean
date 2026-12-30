import Capped.Graph6Check
import Capped.Graph6
import Capped.MatrixData

namespace CappedGraph6
open Witness CappedMatrixData

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def file17 : String := include_str "../graphs/r8_17/witness.g6"
private def words17 : List (Nat × Nat) := graph6_words% file17
private theorem packed17 : file17 = whole 1103 words17 := by check_graph6

theorem r8_17_file : encode (rowGraph 1103 rows_r8_17) = file17 :=
  (check_sound (ws := words17) (by decide +kernel)).trans packed17.symm

end CappedGraph6

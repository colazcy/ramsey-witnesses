import Capped.Graph6Check
import Capped.Graph6
import Capped.MatrixData

namespace CappedGraph6
open Witness CappedMatrixData

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def file18 : String := include_str "../graphs/r8_18/witness.g6"
private def words18 : List (Nat × Nat) := graph6_words% file18
private theorem packed18 : file18 = whole 1272 words18 := by check_graph6

theorem r8_18_file : encode (rowGraph 1272 rows_r8_18) = file18 :=
  (check_sound (ws := words18) (by decide +kernel)).trans packed18.symm

end CappedGraph6

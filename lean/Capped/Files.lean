import Capped.Exact
import Capped.Graph6Unique
import Capped.File16
import Capped.File17
import Capped.File18
import Capped.File20
import Capped.File21

/-!
# The five graph6 files are Ramsey witnesses

The text is read by `include_str` from the accompanying graph6 files.
The full equality, including the header, padding and final newline, is
checked in Lean. The graph on the left of each equality is the same graph
used to prove both the exclusions and the positive extremal examples.
-/
namespace CappedKernelFive
open CappedGraph6 CappedMatrixData Witness SimpleGraph

def FileWitness (n t : Nat) (text : String) : Prop :=
  63 ≤ n ∧ n ≤ 258047 ∧
  ∃ (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj),
    @encode n G d = text ∧
    G.CliqueFree 8 ∧ Gᶜ.CliqueFree t ∧ G.cliqueNum = 7 ∧ G.indepNum = t - 1

/-- Any graph of this order whose graph6 text equals the file has the
certified parameters. In particular the statement is independent of
which implementation produced a graph from the text. -/
theorem FileWitness.properties {n t : Nat} {text : String}
    (h : FileWitness n t text) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (he : encode G = text) :
    G.CliqueFree 8 ∧ Gᶜ.CliqueFree t ∧ G.cliqueNum = 7 ∧ G.indepNum = t - 1 := by
  obtain ⟨_, _, H, d, hh, hp⟩ := h
  have eq : G = H := encode_injective (he.trans hh.symm)
  rw [eq]
  exact hp

theorem r8_16_file_witness : FileWitness 976 16 file16 :=
  ⟨by decide, by decide, rowGraph 976 rows_r8_16, decidableRow, r8_16_file,
    r8_16_witness.1, r8_16_witness.2, r8_16_exact⟩

theorem r8_17_file_witness : FileWitness 1103 17 file17 :=
  ⟨by decide, by decide, rowGraph 1103 rows_r8_17, decidableRow, r8_17_file,
    r8_17_witness.1, r8_17_witness.2, r8_17_exact⟩

theorem r8_18_file_witness : FileWitness 1272 18 file18 :=
  ⟨by decide, by decide, rowGraph 1272 rows_r8_18, decidableRow, r8_18_file,
    r8_18_witness.1, r8_18_witness.2, r8_18_exact⟩

theorem r8_20_file_witness : FileWitness 1547 20 file20 :=
  ⟨by decide, by decide, rowGraph 1547 rows_r8_20, decidableRow, r8_20_file,
    r8_20_witness.1, r8_20_witness.2, r8_20_exact⟩

theorem r8_21_file_witness : FileWitness 1716 21 file21 :=
  ⟨by decide, by decide, rowGraph 1716 rows_r8_21, decidableRow, r8_21_file,
    r8_21_witness.1, r8_21_witness.2, r8_21_exact⟩

end CappedKernelFive

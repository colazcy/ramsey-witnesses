import FullMatrix.Chars
import FullMatrix.Rows
import Capped.Graph6Unique

/-! The literal ASCII adjacency matrix of a labelled graph uses n rows of
n characters. Diagonal entries are included. Each row ends with one LF. -/
namespace CappedFullMatrix
open CappedSemantic CappedRowsBridge Witness SimpleGraph

def render {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : String :=
  String.ofList ((List.finRange n).flatMap fun i =>
    (List.ofFn fun j : Fin n => digit (decide (G.Adj i j))) ++ ['\n'])

theorem render_injective {n : Nat} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : render G = render H) : G = H := by
  have data := String.ofList_injective h
  ext i j
  have hi := CappedGraph6.rows_eq (fun _ => by simp) data i (List.mem_finRange i)
  have he := congrFun (List.ofFn_injective (List.append_cancel_right hi)) j
  have inj : Function.Injective digit := by decide +kernel
  exact decide_eq_decide.mp (inj he)

private theorem row_lookup {ws : List Nat} {i : Nat} (hi : i < ws.length) :
    row ws i = ws[i] := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

private theorem emitRow_eq (n w : Nat) :
    emitRow n w = (List.range n).map (fun j => digit (w.testBit j)) ++ ['\n'] := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [emitRow, ih, List.range_succ_eq_map]
    simp [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, Nat.pow_succ']
    apply congrArg digit
    rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

theorem render_eq {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {ws : List Nat} (h : Represents G ws) : render G = matrixText n ws := by
  obtain ⟨hlen, h⟩ := h
  have hr : ws = (List.finRange n).map (fun i => row ws i.val) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hj
      simp [row_lookup hi]
  unfold render matrixText
  congr 1
  conv => rhs; rw [hr, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [emitRow_eq]
  apply congrArg (· ++ ['\n'])
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    congr 1
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact (h i ⟨j, by simpa using h1⟩).symm)

theorem checked_text {r : Recipe} {rows ws : List Nat} {file : String}
    (hrows : semanticRows r = rows) (hw : fullCheck r ws = true)
    (hf : file = matrixText (n r) ws) :
    render (rowGraph (n r) rows) = file := by
  subst rows
  exact (render_eq (G := rowGraph (n r) (semanticRows r)) (fullCheck_sound hw)).trans hf.symm

end CappedFullMatrix

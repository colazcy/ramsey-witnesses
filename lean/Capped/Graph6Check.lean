import Capped.Graph6Chars
import Lean.Elab.Tactic.Basic

/-!
# Checking graph6 text in the kernel

`graph6_words% file` produces a candidate list of words from a string literal.
The resulting proof is independent of the correctness of this preprocessing.
For each block, `check_graph6` gives the kernel a reflexivity proof that its
literal characters are exactly the output of `emitBlock`. A final reflexivity
check compares the assembled character lists, including the four-character
header and trailing line feed, against the entire `include_str` literal.
Separating these reductions bounds the memory used by the kernel.
-/

namespace CappedGraph6
namespace Check

def assemble (n : Nat) (cs : List (List Char)) : String :=
  String.ofList (header n ++ (cs ++ [['\n']]).flatten)

def unpack (w : Nat × Nat) := emitBlock w.1 w.2
def Matches (cs : List (List Char)) (ws : List (Nat × Nat)) : Prop :=
  cs = ws.map unpack

theorem empty : Matches [] [] := rfl

theorem step (c : List Char) (w : Nat × Nat)
    (cs : List (List Char)) (ws : List (Nat × Nat))
    (h : c = unpack w) (hs : Matches cs ws) : Matches (c :: cs) (w :: ws) := by
  unfold Matches at *
  rw [h, hs]
  rfl

theorem finish (s : String) (n : Nat) (ws : List (Nat × Nat)) (cs : List (List Char))
    (he : s = assemble n cs) (hm : Matches cs ws) : s = whole n ws := by
  unfold Matches at hm
  subst cs
  rw [he]
  simp only [assemble, whole, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc, emit, List.flatMap_def]
  rfl

open Lean Meta Elab Tactic

private def readLiteral (file : Expr) : MetaM String := do
  let some s := getStringValue? (← whnf file)
    | throwError "expected a string literal from include_str"
  return s

private def blocks (s : String) : List (List Char × (Nat × Nat)) :=
  let chars := s.toList.toArray
  let payload := chars.extract 4 (chars.size - 1)
  (List.range ((payload.size + 511) / 512)).map fun i =>
    let block := (payload.extract (i * 512) ((i + 1) * 512)).toList
    let word := block.foldr (fun c w => 64 * w + reverse6 (c.toNat - 63)) 0
    (block, block.length, word)

elab "graph6_words% " f:ident : term => do
  let file ← Term.elabTerm f (some (mkConst ``String))
  return toExpr ((blocks (← readLiteral file)).map Prod.snd)

private def checkBlock (c w : Expr) : MetaM Expr := do
  let name ← mkAuxDeclName (kind := `graph6Block)
  let type ← mkEq c (mkApp (mkConst ``unpack) w)
  let value ← mkEqRefl c
  addDecl <| .thmDecl { name, levelParams := [], type, value }
  return mkConst name

elab "check_graph6" : tactic => withMainContext do
  let some (_, file, rhs) := (← getMainTarget).eq?
    | throwError "expected a graph6 equality"
  unless rhs.isAppOfArity ``whole 2 do
    throwError "expected whole n words"
  let n := rhs.getArg! 0
  let words := rhs.getArg! 1
  let mut cs := toExpr ([] : List (List Char))
  let mut ws := toExpr ([] : List (Nat × Nat))
  let mut p := mkConst ``empty
  for (chars, word) in (blocks (← readLiteral file)).reverse do
    let c := toExpr chars
    let w := toExpr word
    let h ← checkBlock c w
    p := mkApp6 (mkConst ``step) c w cs ws h p
    cs := mkApp3 (mkConst ``List.cons [0]) (toTypeExpr (List Char)) c cs
    ws := mkApp3 (mkConst ``List.cons [0]) (toTypeExpr (Nat × Nat)) w ws
  let proof := mkApp6 (mkConst ``finish) file n words cs (← mkEqRefl file) p
  (← getMainGoal).assign proof
  replaceMainGoal []

end Check
end CappedGraph6

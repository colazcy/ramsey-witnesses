import FullMatrix.Chars
import Lean.Elab.Tactic.Basic

/-!
# Comparing a literal adjacency matrix with a list of full rows

Each line is checked separately by reflexivity. The last equality is
between the entire file and the concatenation of those very same lines.
An incorrect bit, separator, length or final line feed invalidates a proof.
-/

namespace CappedFullMatrix.Check

def assemble (cs : List (List Char)) : String := String.ofList cs.flatten

def Matches (n : Nat) (cs : List (List Char)) (rs : List Nat) : Prop :=
  cs = rs.map (emitRow n)

theorem empty (n : Nat) : Matches n [] [] := rfl

theorem step (n : Nat) (c : List Char) (r : Nat) (cs : List (List Char)) (rs : List Nat)
    (h : c = emitRow n r) (hs : Matches n cs rs) : Matches n (c :: cs) (r :: rs) := by
  unfold Matches at *
  rw [h, hs]
  rfl

theorem finish (s : String) (n : Nat) (rs : List Nat) (cs : List (List Char))
    (he : s = assemble cs) (hm : Matches n cs rs) : s = matrixText n rs := by
  unfold Matches at hm
  rw [he, hm]
  simp only [assemble, matrixText, List.flatMap_def]

open Lean Meta Elab Tactic

private def parseRows (file : Expr) : MetaM (List (List Char × Nat)) := do
  let some s := getStringValue? (← whnf file)
    | throwError "expected a string literal from include_str"
  return ((s.splitOn "\n").dropLast).map fun line =>
    let chars := line.toList
    let number := chars.foldr (fun c w => 2 * w + (c == '1').toNat) 0
    (chars ++ ['\n'], number)

elab "matrix_rows% " f:ident : term => do
  let file ← Term.elabTerm f (some (mkConst ``String))
  return toExpr ((← parseRows file).map Prod.snd)

private def checkRow (n c r : Expr) : MetaM Expr := do
  let name ← mkAuxDeclName (kind := `matrixRow)
  let type ← mkEq c (mkApp2 (mkConst ``emitRow) n r)
  let value ← mkEqRefl c
  addDecl <| .thmDecl { name, levelParams := [], type, value }
  return mkConst name

elab "check_matrix_text" : tactic => withMainContext do
  let some (_, file, rhs) := (← getMainTarget).eq?
    | throwError "expected an equality of matrix texts"
  unless rhs.isAppOfArity ``matrixText 2 do
    throwError "expected matrixText n rows"
  let n := rhs.getArg! 0
  let rows := rhs.getArg! 1
  let mut cs := toExpr ([] : List (List Char))
  let mut rs := toExpr ([] : List Nat)
  let mut p := mkApp (mkConst ``empty) n
  for (chars, number) in (← parseRows file).reverse do
    let c := toExpr chars
    let r := toExpr number
    let h ← checkRow n c r
    p := mkApp7 (mkConst ``step) n c r cs rs h p
    cs := mkApp3 (mkConst ``List.cons [0]) (toTypeExpr (List Char)) c cs
    rs := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) r rs
  let proof := mkApp6 (mkConst ``finish) file n rows cs (← mkEqRefl file) p
  (← getMainGoal).assign proof
  replaceMainGoal []

end CappedFullMatrix.Check

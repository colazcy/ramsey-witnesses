import Capped.Graph6Chars
import Capped.Foundation

/-!
# The graph6 text of a labelled graph

We use the four-byte order header for 63 to 258047 vertices. Traverse
(0,1), (0,2), (1,2), ... in order of the larger endpoint. Each group of
six bits is read most significant bit first and increased by 63. Pad the
last group by zeros and terminate the record with a single line feed.
-/

namespace CappedGraph6
open SimpleGraph Witness

def triangle {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List Bool :=
  (List.finRange n).flatMap fun i =>
    List.ofFn fun j : Fin i.val =>
      decide (G.Adj i ⟨j.val, lt_trans j.isLt i.isLt⟩)

def padding (n : Nat) : Nat := (6 - n * (n - 1) / 2 % 6) % 6

def sextet (a b c d e f : Bool) : Nat :=
  32 * a.toNat + 16 * b.toNat + 8 * c.toNat + 4 * d.toNat + 2 * e.toNat + f.toNat

def write : List Bool → List Char
  | a :: b :: c :: d :: e :: f :: xs =>
    Char.ofNat (63 + sextet a b c d e f) :: write xs
  | _ => []

/-- Encoding for the order range used by these five witnesses. -/
def encode {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : String :=
  String.ofList (header n ++ write (triangle G ++ List.replicate (padding n) false) ++ ['\n'])

instance decidableRow {n : Nat} {rows : List Nat} : DecidableRel (rowGraph n rows).Adj := by
  intro a b
  unfold rowGraph
  infer_instance

def bits (k w : Nat) := (List.range k).map w.testBit

def payload (ws : List (Nat × Nat)) : List Bool :=
  ws.flatMap (fun p => bits (6 * p.1) p.2)

def matrix : Nat → List Nat → List Bool
  | _, [] => []
  | i, r :: rs => bits i r ++ matrix (i + 1) rs

private lemma matrix_formula (i : Nat) (rs : List Nat) :
    matrix i rs = (List.range rs.length).flatMap fun j => bits (i+j) (row rs j) := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    rw [matrix, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    refine congrArg (bits i r ++ ·) (List.flatMap_congr ?_)
    intro j _
    rw [show i + 1 + j = i + j.succ by omega]
    rfl

theorem triangle_rowGraph {n : Nat} {rs : List Nat} (h : rs.length = n) :
    triangle (rowGraph n rs) = matrix 0 rs := by
  have hv : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [matrix_formula, h, ← hv, List.flatMap_map, triangle]
  apply List.flatMap_congr
  intro i _
  simp only [bits, Nat.zero_add]
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hj : j < i.val := by simpa using h1
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    simp [rowGraph, Fin.ext_iff, hj.ne', max_eq_left hj.le, min_eq_right hj.le]

private lemma split_bits (k l w : Nat) :
    bits (k+l) w = bits k w ++ bits l (w >>> k) := by
  simp [bits, List.range_add, List.map_map, Function.comp_def]

private lemma mod_bits (k w : Nat) : bits k (w % 2^k) = bits k w := by
  apply List.map_congr_left
  intro i hi
  simp [List.mem_range.mp hi]

private theorem reverse6_correct (w : Nat) :
    reverse6 (w % 64) = sextet (w.testBit 0) (w.testBit 1) (w.testBit 2)
      (w.testBit 3) (w.testBit 4) (w.testBit 5) := by
  have h : ∀ i : Fin 64, reverse6 i.val = sextet (i.val.testBit 0)
      (i.val.testBit 1) (i.val.testBit 2) (i.val.testBit 3) (i.val.testBit 4)
      (i.val.testBit 5) := by decide +kernel
  have hw := h ⟨w % 2^6, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.testBit_mod_two_pow] at hw
  simpa using hw

private theorem write_block (k w : Nat) (tail : List Bool) :
    write (bits (6 * k) w ++ tail) = emitBlock k w ++ write tail := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [show 6 * (k+1) = 6 + 6*k by omega, split_bits, List.append_assoc, emitBlock,
      List.cons_append, ← ih, reverse6_correct]
    rfl

theorem write_payload (ws : List (Nat × Nat)) : write (payload ws) = emit ws := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    change write (bits (6 * p.1) p.2 ++ payload ws) = emitBlock p.1 p.2 ++ emit ws
    rw [write_block, ih]

private def refill (l x w : Nat) : Nat := (x % 2^l) ||| (w <<< l)

private lemma refill_bits (l k x w : Nat) :
    bits (l+k) (refill l x w) = bits l x ++ bits k w := by
  rw [split_bits]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro i hi
    have h := List.mem_range.mp hi
    simp [refill, h, show ¬ i ≥ l by omega]
  · apply List.map_congr_left
    intro i _
    simp [refill]

/-! The kernel checks variable-width rows against fixed-size blocks of
six-bit characters. The accumulator always holds the next `l` unread bits
in its low positions. A refill appends one block above these bits. -/
def compareRows (pad : Nat) :
    Nat → Nat → Nat → Nat → List Nat → List (Nat × Nat) → Bool
  | 0, _, _, _, _, _ => false
  | _+1, _, l, x, [], ws => ws.isEmpty && (l == pad) && (x == 0)
  | fuel+1, i, l, x, r :: rs, ws =>
    if l < i then
      match ws with
      | [] => false
      | (k,w) :: rest =>
        compareRows pad fuel i (l+6*k) (refill l x w) (r :: rs) rest
    else
      (x % 2^i == r) && compareRows pad fuel (i+1) (l-i) (x >>> i) rs ws

private theorem compareRows_sound {fuel i l x pad : Nat} {rs : List Nat}
    {ws : List (Nat × Nat)} (h : compareRows pad fuel i l x rs ws = true) :
    bits l x ++ payload ws = matrix i rs ++ List.replicate pad false := by
  induction fuel generalizing i l x rs ws with
  | zero => contradiction
  | succ fuel ih =>
    cases rs with
    | nil =>
      simp only [compareRows, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      have hz : Nat.testBit 0 = fun _ => false := funext fun j => Nat.zero_testBit j
      simp [matrix, payload, bits, hz, List.map_const']
    | cons r rs =>
      rw [compareRows.eq_def] at h
      dsimp only at h
      split at h
      · cases ws with
        | nil => contradiction
        | cons p ws =>
          obtain ⟨k,w⟩ := p
          have h' := ih (ws := ws) (rs := r :: rs) (i := i) (l := l+6*k)
            (x := refill l x w) h
          rw [refill_bits, List.append_assoc] at h'
          exact h'
      · rename_i hl
        rw [Bool.and_eq_true, beq_iff_eq] at h
        have he : bits l x = bits i r ++ bits (l-i) (x >>> i) := by
          rw [← h.1, mod_bits]
          exact (congrArg (fun j => bits j x) (show l = i + (l-i) by omega)).trans
            (split_bits i (l-i) x)
        rw [he, List.append_assoc, ih h.2, matrix, List.append_assoc]

def check (n : Nat) (rs : List Nat) (ws : List (Nat × Nat)) : Bool :=
  (rs.length == n) && compareRows (padding n) (n + ws.length + 1) 0 0 0 rs ws

theorem check_sound {n : Nat} {rs : List Nat} {ws : List (Nat × Nat)}
    (h : check n rs ws = true) : encode (rowGraph n rs) = whole n ws := by
  rw [check, Bool.and_eq_true, beq_iff_eq] at h
  have hh : payload ws = matrix 0 rs ++ List.replicate (padding n) false :=
    compareRows_sound h.2
  rw [encode, triangle_rowGraph h.1, ← hh, write_payload]
  rfl

end CappedGraph6

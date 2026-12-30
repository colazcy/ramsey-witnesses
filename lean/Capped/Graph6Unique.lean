import Capped.Graph6

/-! Uniqueness of the labelled graph at a fixed order. Decode each
sextet, discard the common padding, and split the lower triangle
back into rows of lengths 0 through n−1. -/

namespace CappedGraph6

private def readChar (c : Char) : List Bool := (bits 6 (c.toNat - 63)).reverse

private theorem readChar_sextet :
    ∀ a b c d e f : Bool,
      readChar (Char.ofNat (63 + sextet a b c d e f)) = [a,b,c,d,e,f] := by
  decide +kernel

private theorem read_write (xs : List Bool) (h : xs.length % 6 = 0) :
    (write xs).flatMap readChar = xs := by
  induction xs using write.induct with
  | case1 a b c d e f xs ih =>
    simp only [List.length_cons] at h
    rw [write, List.flatMap_cons, readChar_sextet, ih (by omega)]
    rfl
  | case2 xs hshort =>
    match xs with
    | [] => rfl
    | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => contradiction
    | a :: b :: c :: d :: e :: f :: ys => exact False.elim (hshort a b c d e f ys rfl)

private theorem padded_length {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (triangle G ++ List.replicate (padding n) false).length % 6 = 0 := by
  have hv : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  have hs (k : Nat) : (List.range k).sum * 2 = k * (k - 1) := by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.sum_append, List.sum_singleton, Nat.add_mul, ih,
        Nat.succ_sub_one, Nat.succ_mul, Nat.mul_sub, Nat.mul_one]
      have : n ≤ n * n := Nat.le_mul_self n
      omega
  simp only [List.length_append, List.length_replicate, triangle, List.length_flatMap,
    List.length_ofFn, hv, padding, ← hs, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  omega

/-- A fixed sequence of row lengths makes flattening unambiguous. -/
theorem rows_eq {α β : Type*} {f g : α → List β} {xs : List α}
    (hlen : ∀ x, (f x).length = (g x).length)
    (h : xs.flatMap f = xs.flatMap g) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons] at h
    obtain ⟨ha, ht⟩ := List.append_inj h (hlen a)
    exact List.forall_mem_cons.mpr ⟨ha, ih ht⟩

private theorem triangle_injective {n : Nat} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : triangle G = triangle H) : G = H := by
  unfold triangle at h
  have lower (i j : Fin n) (hj : j < i) : G.Adj i j ↔ H.Adj i j := by
    have hi := rows_eq (fun _ => by simp) h i (List.mem_finRange i)
    exact decide_eq_decide.mp (congrFun (List.ofFn_injective hi) ⟨j.val, hj⟩)
  ext i j
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact lower i j hji
  · simp
  · rw [G.adj_comm, H.adj_comm]
    exact lower j i hij

/-- For a fixed order the text uniquely specifies every labelled edge. -/
theorem encode_injective {n : Nat} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : encode G = encode H) : G = H := by
  unfold encode at h
  have hw := List.append_cancel_left (List.append_cancel_right (String.ofList_injective h))
  have hr := congrArg (List.flatMap readChar) hw
  rw [read_write _ (padded_length G), read_write _ (padded_length H)] at hr
  exact triangle_injective (List.append_cancel_right hr)

end CappedGraph6

import Capped.QuotientData

/-!
A certificate for an independent-set upper bound. Each vertex is assigned
a bit in the candidate mask. The conflict mask at v occupies the low bits
of (a >>> (128 * v)). Diagonal bits are allowed. Only the bits tested on
distinct images of nonadjacent vertices matter to the proof.

One instruction contains the pivot and a relative address. The first child
removes its conflict mask. The second child excludes the pivot. Address zero
suppresses the second child only after checking that the pivot has at most
one other candidate neighbour. In this case any independent set loses at
most one point on removing the conflict mask.
-/
namespace CappedKernelSearch
open Finset Witness

def conflict (a v : Nat) : Nat := a >>> (128 * v)
def inside (a p v : Nat) : Nat := p ^^^ (p &&& conflict a v)
def outside (p v : Nat) : Nat := p ^^^ (1 <<< v)
def thin (a p v : Nat) : Bool :=
  let q := (p &&& conflict a v) &&& outside p v
  (q &&& (q - 1)).beq 0

/-- Every independent subset of the candidate set has fewer than k points. -/
def Bound (a p k : Nat) : Prop :=
  ∀ s : Finset Nat, (∀ x ∈ s, p.testBit x = true) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → (conflict a x).testBit y = false) → s.card < k

private theorem unique_bit {q x y : Nat} (h : q &&& (q-1) = 0)
    (hx : q.testBit x = true) (hy : q.testBit y = true) : x = y := by
  have hn : q ≠ 0 := by intro e; simp [e] at hx
  obtain ⟨i, hi⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hn).mp h
  simp [hi, Nat.testBit_two_pow] at hx hy
  exact hx.symm.trans hy

private theorem outside_bit {p v x : Nat} (hx : p.testBit x = true) (hne : x ≠ v) :
    (outside p v).testBit x = true := by
  simp [outside, Nat.shiftLeft_eq, hx, hne.symm]

theorem step {a p v k : Nat} (hi : Bound a (inside a p v) (k - 1))
    (ho : thin a p v = true ∨ Bound a (outside p v) k) : Bound a p k := by
  intro s hp hs
  let hit (x : Nat) := (conflict a v).testBit x = true
  have finish (h : (s.filter hit).card ≤ 1) : s.card < k := by
    have hb := hi (s.filter (fun x => ¬ hit x)) (by
      intro x hx
      obtain ⟨hm, hx⟩ := mem_filter.mp hx
      simp [inside, hp x hm, show (conflict a v).testBit x = false from
        Bool.eq_false_iff.mpr hx]) (by
      intro x hx y hy
      exact hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    have hc := card_filter_add_card_filter_not (s := s) hit
    omega
  by_cases hv : v ∈ s
  · apply finish
    have eq (x) (hx : x ∈ s.filter hit) : x = v := by
      obtain ⟨hm, hc⟩ := mem_filter.mp hx
      by_contra hne
      exact Bool.false_ne_true ((hs v hv x hm (Ne.symm hne)).symm.trans hc)
    exact card_le_one.mpr fun x hx y hy => (eq x hx).trans (eq y hy).symm
  · have hq (x) (hx : x ∈ s) : (outside p v).testBit x = true :=
      outside_bit (hp x hx) (fun e => hv (e ▸ hx))
    rcases ho with ht | hout
    · apply finish
      have hb (x) (hx : x ∈ s.filter hit) :
          ((p &&& conflict a v) &&& outside p v).testBit x = true := by
        obtain ⟨hm, hc⟩ := mem_filter.mp hx
        simp [hp x hm, hq x hm, show (conflict a v).testBit x = true from hc]
      exact card_le_one.mpr fun x hx y hy =>
        unique_bit (Nat.eq_of_beq_eq_true ht) (hb x hx) (hb y hy)
    · exact hout s hq hs

theorem branch {a p k : Nat} (v : Nat) (hi : Bound a (inside a p v) (k - 1))
    (ho : Bound a (outside p v) k) : Bound a p k :=
  step hi (.inr ho)

/-- Twenty bits per instruction. An empty candidate set needs no instruction. -/
def run (a fuel : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool)
    (fun _ _ _ => false)
    (fun _ ih p k code =>
      cond (p.beq 0) (Nat.blt 0 k)
        (let v := code &&& 127
         let offset := (code >>> 7) &&& 8191
         ih (inside a p v) (k - 1) (code >>> 20) &&
           cond (offset.beq 0) (thin a p v)
             (ih (outside p v) k (code >>> (20 * offset)))))
    fuel

theorem run_sound {a fuel p k code : Nat} (h : run a fuel p k code = true) :
    Bound a p k := by
  induction fuel generalizing p k code with
  | zero => contradiction
  | succ fuel ih =>
    change cond (p.beq 0) (Nat.blt 0 k)
        (run a fuel (inside a p (code &&& 127)) (k - 1) (code >>> 20) &&
          cond (((code >>> 7) &&& 8191).beq 0) (thin a p (code &&& 127))
            (run a fuel (outside p (code &&& 127)) k
              (code >>> (20 * ((code >>> 7) &&& 8191))))) = true at h
    cases he : p.beq 0 with
    | true =>
      rw [he, Bool.cond_true] at h
      have hk : 0 < k := by simpa using h
      intro s hp _
      have hs : s = ∅ := eq_empty_of_forall_notMem fun x hx => by
        simpa [Nat.eq_of_beq_eq_true he] using hp x hx
      simpa [hs]
    | false =>
      rw [he, Bool.cond_false, Bool.and_eq_true] at h
      refine step (ih h.1) ?_
      have h2 := h.2
      cases ht : ((code >>> 7) &&& 8191).beq 0 with
      | false =>
        rw [ht, Bool.cond_false] at h2
        exact .inr (ih h2)
      | true =>
        rw [ht, Bool.cond_true] at h2
        exact .inl h2

/-- Mapping an extra vertex to its centre eliminates duplicates in the
search. Verify the proposed map on every nonedge of the actual quotient.
The two directions are checked separately. -/
def imageIndex (m x : Nat) : Nat := (m >>> (7*x)) &&& 127

def projectCheck (n : Nat) (rows : List Nat) (m a p : Nat) : Bool :=
  (List.range n).all fun x =>
    p.testBit (imageIndex m x) && (List.range n).all fun y =>
      x == y || (row rows (max x y)).testBit (min x y) ||
        (imageIndex m x != imageIndex m y &&
          !(conflict a (imageIndex m x)).testBit (imageIndex m y))

theorem quotient {n k m a p : Nat} {rows : List Nat}
    (h : projectCheck n rows m a p = true) (hb : Bound a p k) :
    (rowGraph n rows)ᶜ.CliqueFree k := by
  intro s hs
  let f (x : Fin n) := imageIndex m x.val
  have entry (x : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h x.val (List.mem_range.mpr x.isLt))
  have pair (x : Fin n) (hx : x ∈ s) (y : Fin n) (hy : y ∈ s) (hne : x ≠ y) :
      f x ≠ f y ∧ (conflict a (f x)).testBit (f y) = false := by
    have he := List.all_eq_true.mp (entry x).2 y.val (List.mem_range.mpr y.isLt)
    have hxy := (SimpleGraph.compl_adj _ _ _).mp (hs.isClique hx hy hne)
    have hbit : (row rows (max x.val y.val)).testBit (min x.val y.val) ≠ true :=
      fun hh => hxy.2 ⟨hne, hh⟩
    have hn : x.val ≠ y.val := fun hh => hne (Fin.ext hh)
    simpa [f, hn, hbit] using he
  have hinj : Set.InjOn f s := by
    intro x hx y hy hxy
    exact by_contra fun hne => (pair x hx y hy hne).1 hxy
  have hl := hb (s.image f) (by
    intro u hu
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    exact (entry x).1) (by
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    exact (pair x hx y hy (fun e => huv (congrArg f e))).2)
  rw [card_image_of_injOn hinj, hs.card_eq] at hl
  exact (lt_irrefl k) hl

end CappedKernelSearch

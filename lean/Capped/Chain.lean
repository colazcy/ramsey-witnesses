import Capped.Options
import Capped.ChainData

/- A finite inductive invariant for the 21-label chain. -/

set_option maxRecDepth 10000

namespace CappedKernelChain
open Capped21

/- A relabeling need only preserve the operations used by a chain step.
   The inductive argument never needs an inverse. -/
private structure Relabel (g : Nat → Nat) : Prop where
  zero : g 0 = 0
  inter : ∀ x y, g (x &&& y) = g x &&& g y
  union : ∀ x y, g (x ||| y) = g x ||| g y
  opt : ∀ u b, (u, b) ∈ options →
    (g u, g b) ∈ options ∧ pop21 (g u) = pop21 u

private theorem identity : Relabel id :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => ⟨h, rfl⟩⟩

private theorem Relabel.comp {g h : Nat → Nat} (hg : Relabel g) (hh : Relabel h) :
    Relabel (g ∘ h) := by
  constructor
  · simp [hh.zero, hg.zero]
  · intro x y
    simp [hh.inter, hg.inter]
  · intro x y
    simp [hh.union, hg.union]
  · intro u b hu
    obtain ⟨h₁, e₁⟩ := hh.opt u b hu
    obtain ⟨h₂, e₂⟩ := hg.opt _ _ h₁
    exact ⟨h₂, e₂.trans e₁⟩

private theorem Relabel.iter {g : Nat → Nat} (hg : Relabel g) (n : Nat) :
    Relabel (g^[n]) := by
  induction n with
  | zero => exact identity
  | succ _ ih => exact ih.comp hg

private def pull (p : Nat → Nat) (x : Nat) (n : Nat := 21) : Nat :=
  (List.range n).foldl (fun z i => if bit x (p i) then z ||| 2^i else z) 0

private lemma pull_testBit (p : Nat → Nat) (x n i : Nat) :
    (pull p x n).testBit i = (decide (i < n) && x.testBit (p i)) := by
  induction n with
  | zero => simp [pull]
  | succ n ih =>
    have he : pull p x (n+1) =
        if bit x (p n) then pull p x n ||| 2^n else pull p x n := by
      simp [pull, List.range_succ]
    rw [he]
    by_cases h : i = n
    · subst i
      have hb : bit x (p n) = x.testBit (p n) := by
        rw [Bool.eq_iff_iff]
        simp [bit, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
      rw [hb]
      cases x.testBit (p n) <;> simp [ih]
    · have e : i < n+1 ↔ i < n := by omega
      split <;> simp [ih, e, Ne.symm h]

private def checkRelabel (g : Nat → Nat) : Bool :=
  options.all (fun p =>
    pop21 (g p.1) == pop21 p.1 &&
    options.any (fun q => q.1 == g p.1 && q.2 == g p.2))

private lemma pull_ok (p : Nat → Nat) (h : checkRelabel (fun x => pull p x) = true) :
    Relabel (fun x => pull p x) := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    simp [pull_testBit]
  · intro x y
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 21 <;> simp [pull_testBit, hi]
  · intro x y
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 21 <;> simp [pull_testBit, hi]
  · intro u b hu
    have he := List.all_eq_true.mp h (u,b) hu
    rw [Bool.and_eq_true] at he
    obtain ⟨⟨v,c⟩,hv,hvc⟩ := List.any_eq_true.mp he.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hvc
    rw [hvc.1, hvc.2] at hv
    exact ⟨hv, eq_of_beq he.1⟩

private def shift (x : Nat) := pull (fun i => (i+1)%21) x
private def double (x : Nat) := pull (fun i => (2*i)%21) x

private theorem shift_checked : checkRelabel shift = true := by decide +kernel
private theorem double_checked : checkRelabel double = true := by decide +kernel

private def action (w : Nat) : Nat → Nat := shift^[w % 21] ∘ double^[(w / 21) % 6]

private theorem action_ok (w : Nat) : Relabel (action w) := by
  have hs : Relabel shift := pull_ok (fun i => (i+1)%21) shift_checked
  have hd : Relabel double := pull_ok (fun i => (2*i)%21) double_checked
  exact (hs.iter _).comp (hd.iter _)

/- A row supplies six upper bounds. For longer chains extend the last
   entry by one per step. This affine tail needs only one extra check. -/
private def capacity (r : Row) (m : Nat) : Nat :=
  ((r.profile >>> (4 * min m 5)) % 16) + (m - 5)

private def checkStep (r : Row) (p : Nat × Nat) (w : Nat) : Bool :=
  match rows[w / 126]? with
  | none => false
  | some s =>
    (s.mask &&& action w (r.mask ||| p.2)) == s.mask &&
    (List.range 6).all (fun m => capacity r m + pop21 p.1 ≤ capacity s (m+1))

private def checkRow (r : Row) : Bool :=
  capacity r 5 ≤ 10 &&
  List.all₂ (checkStep r) (options.filter (fun p => (p.1 &&& r.mask) == 0)) r.witnesses

private theorem checked : rows.all checkRow = true := by decide +kernel

private lemma tail_capacity (r : Row) {m : Nat} (h : 5 ≤ m) :
    capacity r m = capacity r 5 + (m - 5) := by
  simp [capacity, min_eq_right h]

private theorem capacity_step {r s : Row} {z : Nat}
    (h : (List.range 6).all (fun i => capacity r i + z ≤ capacity s (i+1)) = true)
    (m : Nat) : capacity r m + z ≤ capacity s (m+1) := by
  have hf (i : Nat) (hi : i < 6) : capacity r i + z ≤ capacity s (i+1) :=
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  by_cases hm : m < 6
  · exact hf m hm
  · have h5 := hf 5 (by decide)
    rw [tail_capacity s (m := 6) (by decide)] at h5
    rw [tail_capacity r (by omega), tail_capacity s (by omega)]
    omega

private lemma find_witness {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y, R x y := by
  induction h with
  | nil => simp at hx
  | cons hab _ ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact ⟨_, hab⟩
    · exact ih ht

private lemma next_row {r : Row} (hr : r ∈ rows) {u b : Nat}
    (hu : (u,b) ∈ options) (hd : u &&& r.mask = 0) (m : Nat) :
    ∃ s ∈ rows, ∃ g, Relabel g ∧
      s.mask &&& g (r.mask ||| b) = s.mask ∧ capacity r m + pop21 u ≤ capacity s (m+1) := by
  have hc := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r hr)).2
  have hm : (u,b) ∈ options.filter (fun p => (p.1 &&& r.mask) == 0) :=
    List.mem_filter.mpr ⟨hu, beq_iff_eq.mpr hd⟩
  obtain ⟨w, hw⟩ := find_witness ((List.all₂_eq_true _ _).mp hc) hm
  change checkStep r (u,b) w = true at hw
  unfold checkStep at hw
  split at hw
  · contradiction
  next s he =>
    rw [Bool.and_eq_true] at hw
    exact ⟨s, List.mem_of_getElem? he, action w, action_ok w,
      eq_of_beq hw.1, capacity_step hw.2 m⟩

private lemma subset_trans {x y z : Nat} (h : x &&& y = x) (k : y &&& z = y) :
    x &&& z = x := by
  calc
    x &&& z = (x &&& y) &&& z := by rw [h]
    _ = x := by rw [Nat.and_assoc, k, h]

/- The table mask may forbid fewer labels than the relabeled chain does.
   Every actual next option therefore occurs in the checked row. -/
private theorem invariant {m f score : Nat} (h : Chain m f score) :
    ∃ r ∈ rows, ∃ g, Relabel g ∧ r.mask &&& g f = r.mask ∧ score ≤ capacity r m := by
  induction h with
  | zero =>
    have h0 : rows.any (fun r => r.mask == 0) = true := by decide +kernel
    obtain ⟨r, hr, he⟩ := List.any_eq_true.mp h0
    exact ⟨r, hr, id, identity, by simp [eq_of_beq he], Nat.zero_le _⟩
  | @step m f score u b _ hu hd ih =>
    obtain ⟨r, hr, g, hg, hsub, hcap⟩ := ih
    obtain ⟨ho, hpop⟩ := hg.opt u b hu
    have hdis : g u &&& r.mask = 0 := by
      calc
        g u &&& r.mask = g u &&& (r.mask &&& g f) := by rw [hsub]
        _ = 0 := by rw [Nat.and_comm r.mask, ← Nat.and_assoc, ← hg.inter, hd, hg.zero,
          Nat.zero_and]
    obtain ⟨s, hs, t, ht, hsub', hcap'⟩ := next_row hr ho hdis m
    refine ⟨s, hs, t ∘ g, ht.comp hg, subset_trans hsub' ?_, ?_⟩
    · rw [Function.comp_apply, hg.union, ← ht.inter, ← Nat.or_and_distrib_right, hsub]
    · rw [hpop] at hcap'
      exact (Nat.add_le_add_right hcap _).trans hcap'

/-- The checked invariant gives the required bound at every height from five on. -/
theorem bound {m f score : Nat} (h : Chain m f score) (hm : 5 ≤ m) : score ≤ m + 5 := by
  obtain ⟨r, hr, _, _, _, hcap⟩ := invariant h
  have hend : capacity r 5 ≤ 10 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r hr)).1
  rw [tail_capacity r hm] at hcap
  omega

/-- The maximum score stabilizes at ten for heights four and five,
    then increases by one at each further step. -/
def value (m : Nat) : Nat :=
  if m = 0 then 0 else if m < 5 then m + 6 else m + 5

private theorem short_checked :
    rows.all (fun r => (List.range 5).all (fun m => capacity r m ≤ value m)) = true := by
  decide +kernel

theorem score_le_value {m f score : Nat} (h : Chain m f score) : score ≤ value m := by
  by_cases hm : m < 5
  · obtain ⟨r, hr, _, _, _, hcap⟩ := invariant h
    have hc := List.all_eq_true.mp short_checked r hr
    exact hcap.trans (of_decide_eq_true (List.all_eq_true.mp hc m (List.mem_range.mpr hm)))
  · simpa [value, hm, show m ≠ 0 by omega] using bound h (by omega)

/- Repeating label zero leaves the forbidden mask unchanged. The final
   option contains the six labels congruent to one modulo three that
   remain available. -/
private theorem singletons (n : Nat) : Chain (n + 1) 20680 (n + 1) := by
  have ho : (1, 20680) ∈ options := by decide +kernel
  induction n with
  | zero => exact Chain.zero.step ho rfl
  | succ n ih => exact ih.step ho rfl

private theorem long_chain (n : Nat) : Chain (n + 2) 2097150 (n + 7) := by
  have ho : (599058, 2080766) ∈ options := by decide +kernel
  exact (singletons n).step ho rfl

/-- Explicit witnesses for every height. Heights two through four share
    an initial sequence of two-label options. -/
theorem attainable (m : Nat) : ∃ f, Chain m f (value m) := by
  have h₁ : Chain 1 554185 2 :=
    Chain.zero.step (show (129, 554185) ∈ options by decide +kernel) rfl
  have h₂ : Chain 2 849371 4 :=
    h₁.step (show (32770, 303571) ∈ options by decide +kernel) rfl
  have h₃ : Chain 3 915423 6 :=
    h₂.step (show (66048, 627335) ∈ options by decide +kernel) rfl
  match m with
  | 0 => exact ⟨0, Chain.zero⟩
  | 1 => exact ⟨_, Chain.zero.step (show (299593, 2097151) ∈ options by decide +kernel) rfl⟩
  | 2 => exact ⟨_, h₁.step (show (1181988, 2097022) ∈ options by decide +kernel) rfl⟩
  | 3 => exact ⟨_, h₂.step (show (1181732, 2064252) ∈ options by decide +kernel) rfl⟩
  | 4 => exact ⟨_, h₃.step (show (1181728, 1998204) ∈ options by decide +kernel) rfl⟩
  | n + 5 =>
    have he : value (n + 5) = n + 10 := by simp [value]
    rw [he]
    exact ⟨_, long_chain (n + 3)⟩

/-- Exact optimum over all chains, without restricting the terminal mask. -/
theorem sharp (m : Nat) :
    (∀ f score, Chain m f score → score ≤ value m) ∧ ∃ f, Chain m f (value m) :=
  ⟨fun _ _ h => score_le_value h, attainable m⟩

/-- Size of the checked transition table, including the empty options. -/
theorem table_size :
    rows.length = 62 ∧ (rows.map fun r => r.witnesses.length).sum = 1526 := by
  decide +kernel

end CappedKernelChain

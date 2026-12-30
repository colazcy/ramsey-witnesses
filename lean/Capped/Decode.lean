import Capped.Recipes

namespace CappedDecodeBridge
open CappedSemantic CappedRecipes CappedRowsBridge Witness SimpleGraph

theorem decode_injective (r : Recipe) :
    Function.Injective (fun i : Fin (n r) => decode r i.val) := by
  intro i j h
  by_cases hi : i.val < 21 * r.b
  · by_cases hj : j.val < 21 * r.b
    · simp [decode, hi, hj] at h
      have hq := congrArg Fin.val h.1
      have hr := congrArg Fin.val h.2
      simp [mkFin] at hq hr
      apply Fin.ext
      have hi' := Nat.div_add_mod i.val 21
      have hj' := Nat.div_add_mod j.val 21
      have hqi : i.val / 21 < r.b := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 21)).2
        omega
      have hqj : j.val / 21 < r.b := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 21)).2
        omega
      rw [Nat.mod_eq_of_lt hqi, Nat.mod_eq_of_lt hqj] at hq
      omega
    · simp [decode, hi, hj] at h
  · by_cases hj : j.val < 21 * r.b
    · simp [decode, hi, hj] at h
    · simp [decode, hi, hj] at h
      have hc := congrArg Fin.val h
      simp [mkFin] at hc
      have hiN := i.isLt
      have hjN := j.isLt
      simp [n] at hiN hjN
      have hi' : i.val - 21 * r.b < z r := by omega
      have hj' : j.val - 21 * r.b < z r := by omega
      have hc' : i.val - 21 * r.b = j.val - 21 * r.b := by
        simpa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hc
      apply Fin.ext
      omega

private theorem fold_range_bit (p : Nat → Bool) : ∀ i j, i ≤ j →
    ((List.range i).foldl (fun m k => if p k then m ||| (2 ^ k) else m) 0).testBit j = false := by
  intro i
  induction i with
  | zero => intro j hj; simp
  | succ i ih =>
    intro j hij
    have hij' : i ≤ j := by omega
    have hne : i ≠ j := by omega
    by_cases h : p i = true <;>
      simp [List.range_succ, List.foldl_append, h, ih j hij', hne]

theorem fold_bit (p : Nat → Bool) : ∀ i j, j < i →
    ((List.range i).foldl (fun m k => if p k then m ||| (2 ^ k) else m) 0).testBit j = p j := by
  intro i
  induction i with
  | zero => intro j hj; omega
  | succ i ih =>
    intro j hj
    by_cases hji : j = i
    · subst j
      by_cases h : p i = true
      · simp [List.range_succ, List.foldl_append, h]
      · simp [List.range_succ, List.foldl_append, h, fold_range_bit p i i (by rfl)]
    · have hj' : j < i := by omega
      have hi := ih j hj'
      have hne : i ≠ j := Ne.symm hji
      by_cases h : p i = true <;>
        simp [List.range_succ, List.foldl_append, h, hne, hi]

theorem semanticRow_bit (r : Recipe) {i j : Nat} (hj : j < i) :
    (semanticRow r i).testBit j = (adj r (decode r j) (decode r i)) := by
  exact fold_bit (fun k => adj r (decode r k) (decode r i)) i j hj

def decodeFin (r : Recipe) : Fin (n r) → Vertex r.b (z r) :=
  fun i => decode r i.val

private lemma row_append_left : ∀ (l₁ l₂ : List Nat) i, i < l₁.length →
    row (l₁ ++ l₂) i = row l₁ i := by
  intro l₁
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    intro l₂ i hi
    cases i with
    | zero => rfl
    | succ i =>
      change row (l ++ l₂) i = row l i
      exact ih l₂ i (by simpa using hi)

private lemma row_append_right : ∀ (l₁ l₂ : List Nat) i,
    row (l₁ ++ l₂) (l₁.length + i) = row l₂ i := by
  intro l₁
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    intro l₂ i
    simpa [row, List.length_cons, Nat.succ_add] using ih l₂ i

lemma row_map_range (f : Nat → Nat) : ∀ N i, i < N →
    row ((List.range N).map f) i = f i := by
  intro N
  induction N with
  | zero => intro i hi; omega
  | succ N ih =>
    intro i hi
    cases i with
    | zero =>
      rw [List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil]
      cases N with
      | zero => rfl
      | succ N =>
        rw [row_append_left (List.map f (List.range (N + 1))) [f (N + 1)] 0 (by simp)]
        exact ih 0 (by simp)
    | succ i =>
      have hi' : i < N := by omega
      rw [List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil]
      by_cases hiN : i + 1 < N
      · have hr := row_append_left (List.map f (List.range N)) [f N] (i + 1)
          (by simp [List.length_map, hiN])
        rw [hr]
        exact ih (i + 1) hiN
      · have hiEq : i + 1 = N := by omega
        rw [hiEq]
        have hlen : (List.map f (List.range N)).length = N := by simp
        have hr : row (List.map f (List.range N) ++ [f N]) N = row [f N] 0 := by
          simpa [hlen] using row_append_right (List.map f (List.range N)) [f N] 0
        calc
          row (List.map f (List.range N) ++ [f N]) N = row [f N] 0 := hr
          _ = f N := by rfl

lemma row_semanticRows (r : Recipe) {i : Nat} (hi : i < n r) :
    row (semanticRows r) i = semanticRow r i := by
  exact row_map_range (semanticRow r) (n r) i hi

theorem semanticGraphFin_eq_comap (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b →
      baseAdj r u v = baseAdj r v u) :
    semanticGraphFin r = (semanticGraph r hsym).comap (decodeFin r) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [semanticGraphFin, Witness.rowGraph, SimpleGraph.comap]
  · have hlt : min i.val j.val < max i.val j.val := by omega
    have hb := semanticRow_bit r hlt
    by_cases hltij : i.val < j.val
    · have hb' : (semanticRow r (max i.val j.val)).testBit (min i.val j.val) =
          adj r (decode r i.val) (decode r j.val) := by
        simpa [min_eq_left hltij.le, max_eq_right hltij.le] using hb
      have hrow := row_semanticRows r (max_lt i.isLt j.isLt)
      simp [semanticGraphFin, Witness.rowGraph, SimpleGraph.comap,
        semanticGraph, decodeFin, hij, hrow, hb']
    · have hltji : j.val < i.val := by omega
      have hs := adj_swap r hsym (decode r j.val) (decode r i.val)
      have hb' : (semanticRow r (max i.val j.val)).testBit (min i.val j.val) =
          adj r (decode r i.val) (decode r j.val) := by
        simpa [min_eq_right hltji.le, max_eq_left hltji.le, hs] using hb
      have hrow := row_semanticRows r (max_lt i.isLt j.isLt)
      simp [semanticGraphFin, Witness.rowGraph, SimpleGraph.comap,
        semanticGraph, decodeFin, hij, hrow, hb']

end CappedDecodeBridge

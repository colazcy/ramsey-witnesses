import Capped.Foundation

/-! The old vertices are 21-label blocks. Extra vertices are matched
in consecutive pairs and join the blocks in their centres' closed neighbourhoods. -/
namespace CappedSemantic

set_option maxRecDepth 10000

open Witness

structure Recipe where
  b : Nat
  t : Nat
  baseRows : List Nat
  centres : List Nat
  hb : 0 < b
  hz : 0 < t - 6
  hbase : baseRows.length = b
  hcentres : centres.length = t - 6
  hcentresBound : centres.all (fun c => c < b) = true

def z (r : Recipe) : Nat := r.t - 6
def n (r : Recipe) : Nat := 21 * r.b + z r

abbrev Vertex (b z : Nat) := (Fin b × Fin 21) ⊕ Fin z

theorem vertex_card (b z : Nat) :
    Fintype.card (Vertex b z) = 21 * b + z := by
  simp [Vertex]
  omega

def mkFin (m v : Nat) (hm : 0 < m) : Fin m := ⟨v % m, Nat.mod_lt _ hm⟩

def decode (r : Recipe) (i : Nat) : Vertex r.b (z r) :=
  if h : i < 21 * r.b then
    Sum.inl (⟨mkFin r.b (i / 21) r.hb, mkFin 21 i (by omega)⟩)
  else
    Sum.inr (mkFin (z r) (i - 21 * r.b) r.hz)

def bit (m i : Nat) : Bool := ((m >>> i) % 2).beq 1

def baseAdj (r : Recipe) (u v : Nat) : Bool :=
  if u = v then false
  else if u < v then bit (row r.baseRows v) u
  else bit (row r.baseRows u) v

def unitAdj (x y : Nat) : Bool :=
  min (x % 3) (y % 3) != max (x % 3) (y % 3) &&
    min ((x + 21 - y) % 7) ((y + 21 - x) % 7) != 0

def crossAdj (x y : Nat) : Bool :=
  let d := (y + 21 - x) % 7
  (x % 3 != y % 3 && d = 0) ||
    (x % 3 = y % 3 && (d = 3 || d = 5 || d = 6))

def oldAdj (r : Recipe) (u : Fin r.b) (x : Fin 21)
    (v : Fin r.b) (y : Fin 21) : Bool :=
  if u.val = v.val then unitAdj x.val y.val
  else if baseAdj r u.val v.val then true
  else if u.val < v.val then crossAdj x.val y.val else crossAdj y.val x.val

theorem oldAdj_swap (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b →
      baseAdj r u v = baseAdj r v u)
    (u v : Fin r.b) (x y : Fin 21) :
    oldAdj r u x v y = oldAdj r v y u x := by
  by_cases huv : u.val = v.val
  · have huv' : u = v := Fin.ext huv
    cases huv'
    simp [oldAdj, unitAdj, min_comm, max_comm]
  · by_cases hlt : u.val < v.val
    · have hgt : ¬ v.val < u.val := by omega
      have hvu : ¬ v.val = u.val := Ne.symm huv
      have hab := hsym u.isLt v.isLt
      simp [oldAdj, huv, hvu, hlt, hgt, hab]
    · have hgt : v.val < u.val := by omega
      have hlt' : ¬ u.val < v.val := by omega
      have hvu : ¬ v.val = u.val := Ne.symm huv
      have hab := hsym u.isLt v.isLt
      simp [oldAdj, huv, hvu, hlt', hgt, hab]

def extraOldAdj (r : Recipe) (c : Fin (z r))
    (u : Fin r.b) (_x : Fin 21) : Bool :=
  let centre := r.centres[c.val]!
  u.val = centre || baseAdj r u.val centre

def extraExtraAdj (c d : Nat) : Bool := (c ^^^ d).beq 1

def adj (r : Recipe) : Vertex r.b (z r) → Vertex r.b (z r) → Bool
  | Sum.inl p, Sum.inl q => oldAdj r p.1 p.2 q.1 q.2
  | Sum.inl p, Sum.inr c => extraOldAdj r c p.1 p.2
  | Sum.inr c, Sum.inl p => extraOldAdj r c p.1 p.2
  | Sum.inr c, Sum.inr d => extraExtraAdj c.val d.val

theorem adj_swap (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b →
      baseAdj r u v = baseAdj r v u)
    (a b : Vertex r.b (z r)) : adj r a b = adj r b a := by
  cases a with
  | inl p =>
    cases b with
    | inl q => exact oldAdj_swap r hsym p.1 q.1 p.2 q.2
    | inr c => rfl
  | inr c =>
    cases b with
    | inl p => rfl
    | inr d =>
      change (c.val ^^^ d.val).beq 1 = (d.val ^^^ c.val).beq 1
      rw [Nat.xor_comm]

theorem adj_loopless (r : Recipe) (a : Vertex r.b (z r)) :
    adj r a a = false := by
  cases a with
  | inl p => simp [adj, oldAdj, unitAdj]
  | inr c => simp [adj, extraExtraAdj]; decide

def semanticGraph (r : Recipe)
    (hsym : ∀ ⦃u v⦄, u < r.b → v < r.b →
      baseAdj r u v = baseAdj r v u) :
    SimpleGraph (Vertex r.b (z r)) where
  Adj a b := adj r a b = true
  symm := ⟨fun a b hab => by
    rw [← adj_swap r hsym a b]
    exact hab⟩
  loopless := ⟨fun a haa => by
    rw [adj_loopless r a] at haa
    cases haa⟩

def semanticRow (r : Recipe) (i : Nat) : Nat :=
  (List.range i).foldl (fun m j =>
    if adj r (decode r j) (decode r i) then
      m ||| (2 ^ j) else m) 0

def semanticRows (r : Recipe) : List Nat :=
  (List.range (n r)).map (semanticRow r)

end CappedSemantic

namespace CappedBaseChecks
open CappedSemantic

theorem base_symmetric (r : Recipe) (u v : Nat) : baseAdj r u v = baseAdj r v u := by
  rcases lt_trichotomy u v with h | h | h
  · simp [baseAdj, h, h.ne, h.ne', h.not_gt]
  · rw [h]
  · simp [baseAdj, h, h.ne, h.ne', h.not_gt]

end CappedBaseChecks

namespace CappedRowsBridge
open CappedSemantic Witness

def semanticGraphFin (r : Recipe) : SimpleGraph (Fin (n r)) :=
  rowGraph (n r) (semanticRows r)

end CappedRowsBridge

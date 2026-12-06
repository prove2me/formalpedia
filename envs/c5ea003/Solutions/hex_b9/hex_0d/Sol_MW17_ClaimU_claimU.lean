-- Prove2me | solution 1 for MW17.ClaimU.claimU
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T05:17:25.459263+00:00
-- url     : https://prove2.me/submissions/036d1307-0542-4a97-8850-98becd8ef434

import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_e4.hex_ed.Def_Tile_ATAM_Replay_r3
import Definitions.hex_ce.hex_9b.Def_Tile_ATAM_SingletonRoot_r3
import Definitions.hex_5d.hex_07.Def_Tile_ATAM_Transitivity_r3
import Definitions.hex_6a.hex_1e.Def_MW17_shape

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Tile.Geometry.Planar.Lattice -/

section

namespace Tile

namespace Geometry

namespace Planar

/-- A point of the common planar microgrid (plan D9: tile `(x, y)` at `(4x, 4y)`). -/
abbrev Point := ℤ × ℤ

namespace Point

/-- The coordinates of a planar tile position, read as a microgrid point at scale one. -/
def ofPosition (p : Position 2) : Point := (p 0, p 1)

@[simp] theorem ofPosition_fst (p : Position 2) : (ofPosition p).1 = p 0 := rfl

@[simp] theorem ofPosition_snd (p : Position 2) : (ofPosition p).2 = p 1 := rfl

end Point

/-- Nearest-neighbour unit step of the microgrid, written coordinatewise. -/
def UnitStep (p q : Point) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)

instance (p q : Point) : Decidable (UnitStep p q) := by
  unfold UnitStep; infer_instance

namespace UnitStep

end UnitStep

end Planar

end Geometry

end Tile

end

/- Tile.Geometry.Planar.CycleParity -/

section

namespace Tile

namespace Geometry

namespace Planar

open Finset

/-- The indicator of a decidable proposition in `ZMod 2`. -/
def ind (P : Prop) [Decidable P] : ZMod 2 := if P then 1 else 0

theorem ind_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ind P = ind Q := by
  unfold ind; split_ifs <;> simp_all

private theorem zmod2_add_ne_self_iff (a m : ZMod 2) : a + m ≠ a ↔ m = 1 := by
  revert a m; decide

/-- A primal unit edge of the microgrid: `horizontal b` joins `b` and `b + (1, 0)`,
`vertical b` joins `b` and `b + (0, 1)`. -/
inductive UnitEdge
  | horizontal (base : Point)
  | vertical (base : Point)
  deriving DecidableEq

namespace UnitEdge

/-- The lower-left endpoint. -/
def base : UnitEdge → Point
  | horizontal b => b
  | vertical b => b

/-- The other endpoint. -/
def tip : UnitEdge → Point
  | horizontal b => (b.1 + 1, b.2)
  | vertical b => (b.1, b.2 + 1)

/-- A step `p → q` runs along the edge, in either direction. -/
def Traverses (e : UnitEdge) (p q : Point) : Prop :=
  (p = e.base ∧ q = e.tip) ∨ (p = e.tip ∧ q = e.base)

instance (e : UnitEdge) (p q : Point) : Decidable (e.Traverses p q) := by
  unfold Traverses; infer_instance

end UnitEdge

/-- A dual cell `(a, b)`: the unit square with centre `(a + 1/2, b + 1/2)`. -/
abbrev Cell := ℤ × ℤ

/-- The dual cell above. -/
def Cell.north (c : Cell) : Cell := (c.1, c.2 + 1)

/-- The dual cell to the right. -/
def Cell.east (c : Cell) : Cell := (c.1 + 1, c.2)

/-- The primal edge separating `c` from `c.north`. -/
def Cell.northEdge (c : Cell) : UnitEdge := .horizontal (c.1, c.2 + 1)

/-- The primal edge separating `c` from `c.east`. -/
def Cell.eastEdge (c : Cell) : UnitEdge := .vertical (c.1 + 1, c.2)

/-- The step `p → q` crosses the downward ray from the centre of the dual cell `c`. -/
def RayCross (c : Cell) (p q : Point) : Prop :=
  p.2 = q.2 ∧ p.2 ≤ c.2 ∧ ((p.1 = c.1 ∧ q.1 = c.1 + 1) ∨ (p.1 = c.1 + 1 ∧ q.1 = c.1))

instance (c : Cell) (p q : Point) : Decidable (RayCross c p q) := by
  unfold RayCross; infer_instance

/-- Per-step form of the vertical local difference. -/
theorem ind_rayCross_north (c : Cell) (p q : Point) :
    ind (RayCross c.north p q) = ind (RayCross c p q) + ind (c.northEdge.Traverses p q) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  unfold ind
  by_cases h1 : RayCross (Cell.north (a, b)) (x, y) (x', y') <;>
  by_cases h2 : RayCross (a, b) (x, y) (x', y') <;>
  by_cases h3 : (Cell.northEdge (a, b)).Traverses (x, y) (x', y') <;>
  simp only [h1, h2, h3, ↓reduceIte] <;>
  first
    | decide
    | (exfalso
       simp only [RayCross, Cell.north, Cell.northEdge, UnitEdge.Traverses, UnitEdge.base,
         UnitEdge.tip, Prod.mk.injEq] at h1 h2 h3
       omega)

/-- Membership in the half-column `{(c.1 + 1, y) | y ≤ c.2}` below the east neighbour. -/
def StripIn (c : Cell) (r : Point) : Prop := r.1 = c.1 + 1 ∧ r.2 ≤ c.2

instance (c : Cell) (r : Point) : Decidable (StripIn c r) := by
  unfold StripIn; infer_instance

/-- Per-step form of the horizontal local difference: the extra term is the cut indicator
of the half-column `{(c.1 + 1, y) | y ≤ c.2}`. -/
theorem ind_rayCross_east (c : Cell) {p q : Point} (h : UnitStep p q) :
    ind (RayCross c.east p q) = ind (RayCross c p q) + ind (c.eastEdge.Traverses p q) +
      (ind (StripIn c p) + ind (StripIn c q)) := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at h
  unfold ind
  by_cases h1 : RayCross (Cell.east (a, b)) (x, y) (x', y') <;>
  by_cases h2 : RayCross (a, b) (x, y) (x', y') <;>
  by_cases h3 : (Cell.eastEdge (a, b)).Traverses (x, y) (x', y') <;>
  by_cases h4 : StripIn (a, b) (x, y) <;>
  by_cases h5 : StripIn (a, b) (x', y') <;>
  simp only [h1, h2, h3, h4, h5, ↓reduceIte] <;>
  first
    | decide
    | (exfalso
       simp only [RayCross, Cell.east, Cell.eastEdge, UnitEdge.Traverses, UnitEdge.base,
         UnitEdge.tip, StripIn, Prod.mk.injEq] at h1 h2 h3 h4 h5
       omega)

/-- An axis-parallel closed box `[xmin, xmax] × [ymin, ymax]`. -/
structure Box where
  xmin : ℤ
  xmax : ℤ
  ymin : ℤ
  ymax : ℤ

/-- The box contains a lattice point. -/
def Box.Contains (b : Box) (p : Point) : Prop :=
  b.xmin ≤ p.1 ∧ p.1 ≤ b.xmax ∧ b.ymin ≤ p.2 ∧ p.2 ≤ b.ymax

instance (b : Box) (p : Point) : Decidable (b.Contains p) := by
  unfold Box.Contains; infer_instance

/-- A finite closed nearest-neighbour walk `vertex 0, …, vertex length = vertex 0`.
Values of `vertex` beyond `length` are irrelevant. -/
structure ClosedWalk where
  length : ℕ
  vertex : ℕ → Point
  step : ∀ i < length, UnitStep (vertex i) (vertex (i + 1))
  closed : vertex length = vertex 0

namespace ClosedWalk

variable (w : ClosedWalk)

/-- The walk visits a lattice point. -/
def Visits (p : Point) : Prop := ∃ i ≤ w.length, w.vertex i = p

/-- Sum over the steps of the walk of a per-step value. -/
def stepSum (F : Point → Point → ZMod 2) : ZMod 2 :=
  ∑ i ∈ range w.length, F (w.vertex i) (w.vertex (i + 1))

/-- Traversal multiplicity of an edge: the number of steps along it, either direction. -/
def multiplicity (e : UnitEdge) : ℕ :=
  #{i ∈ range w.length | e.Traverses (w.vertex i) (w.vertex (i + 1))}

/-- Plain membership of an edge in the walk (traversed at least once). -/
def OnWalk (e : UnitEdge) : Prop := ∃ i < w.length, e.Traverses (w.vertex i) (w.vertex (i + 1))

/-- Crossings, with multiplicity, of the downward ray from the centre of `c`. -/
def crossingCount (c : Cell) : ℕ :=
  #{i ∈ range w.length | RayCross c (w.vertex i) (w.vertex (i + 1))}

/-- The GEO1 dual-cell parity `π(c)`. -/
def parity (c : Cell) : ZMod 2 := (w.crossingCount c : ZMod 2)

/-- Parity attached to a lattice point: that of the dual cell to its upper right. -/
def vertexParity (p : Point) : ZMod 2 := w.parity p

/-- A simple cycle: at least three steps and no repeated vertex before closing. -/
def IsSimple : Prop :=
  3 ≤ w.length ∧ ∀ i < w.length, ∀ j < w.length, w.vertex i = w.vertex j → i = j

theorem cast_card_eq_stepSum (P : Point → Point → Prop) [∀ p q, Decidable (P p q)] :
    ((#{i ∈ range w.length | P (w.vertex i) (w.vertex (i + 1))} : ℕ) : ZMod 2) =
      w.stepSum (fun p q => ind (P p q)) := by
  rw [natCast_card_filter]; rfl

theorem parity_eq_stepSum (c : Cell) :
    w.parity c = w.stepSum (fun p q => ind (RayCross c p q)) :=
  w.cast_card_eq_stepSum (fun p q => RayCross c p q)

theorem cast_multiplicity_eq_stepSum (e : UnitEdge) :
    (w.multiplicity e : ZMod 2) = w.stepSum (fun p q => ind (e.Traverses p q)) :=
  w.cast_card_eq_stepSum (fun p q => e.Traverses p q)

theorem stepSum_congr {F G : Point → Point → ZMod 2}
    (h : ∀ i < w.length, F (w.vertex i) (w.vertex (i + 1)) = G (w.vertex i) (w.vertex (i + 1))) :
    w.stepSum F = w.stepSum G :=
  Finset.sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem stepSum_add (F G : Point → Point → ZMod 2) :
    w.stepSum (fun p q => F p q + G p q) = w.stepSum F + w.stepSum G :=
  Finset.sum_add_distrib

/-- Telescoping: the endpoint indicators of a closed walk sum to zero modulo two. -/
theorem stepSum_ind_add_ind (A : Point → Prop) [DecidablePred A] :
    w.stepSum (fun p q => ind (A p) + ind (A q)) = 0 := by
  have h : ∀ i, ind (A (w.vertex i)) + ind (A (w.vertex (i + 1))) =
      ind (A (w.vertex (i + 1))) - ind (A (w.vertex i)) := by
    intro i; unfold ind; split_ifs <;> decide
  calc w.stepSum (fun p q => ind (A p) + ind (A q))
      = ∑ i ∈ range w.length, ((fun k => ind (A (w.vertex k))) (i + 1) -
          (fun k => ind (A (w.vertex k))) i) := Finset.sum_congr rfl fun i _ => h i
    _ = ind (A (w.vertex w.length)) - ind (A (w.vertex 0)) := Finset.sum_range_sub _ _
    _ = 0 := by rw [w.closed, sub_self]

/-- **GEO1, local difference (vertical neighbours).** -/
theorem parity_north (c : Cell) :
    w.parity c.north = w.parity c + w.multiplicity c.northEdge := by
  rw [w.parity_eq_stepSum c.north, w.parity_eq_stepSum c, w.cast_multiplicity_eq_stepSum,
    ← stepSum_add]
  exact w.stepSum_congr fun i _ => ind_rayCross_north c _ _

/-- **GEO1, local difference (horizontal neighbours).** Uses the even cut of the
half-column `{(c.1 + 1, y) | y ≤ c.2}`. -/
theorem parity_east (c : Cell) :
    w.parity c.east = w.parity c + w.multiplicity c.eastEdge := by
  rw [w.parity_eq_stepSum c.east, w.parity_eq_stepSum c, w.cast_multiplicity_eq_stepSum]
  have hz := w.stepSum_ind_add_ind (StripIn c)
  calc w.stepSum (fun p q => ind (RayCross c.east p q))
      = w.stepSum (fun p q => ind (RayCross c p q) + ind (c.eastEdge.Traverses p q) +
          (ind (StripIn c p) + ind (StripIn c q))) :=
        w.stepSum_congr fun i hi => ind_rayCross_east c (w.step i hi)
    _ = w.stepSum (fun p q => ind (RayCross c p q)) +
          w.stepSum (fun p q => ind (c.eastEdge.Traverses p q)) + 0 := by
        rw [stepSum_add, stepSum_add, ← hz]
    _ = _ := add_zero _

/-- An edge with an unvisited endpoint has multiplicity zero. -/
theorem multiplicity_eq_zero_of_not_visits {e : UnitEdge}
    (h : ¬w.Visits e.base ∨ ¬w.Visits e.tip) : w.multiplicity e = 0 := by
  unfold multiplicity
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi ht
  have hi' := mem_range.mp hi
  have v1 : w.Visits (w.vertex i) := ⟨i, hi'.le, rfl⟩
  have v2 : w.Visits (w.vertex (i + 1)) := ⟨i + 1, hi', rfl⟩
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at v1 <;> rw [h2] at v2 <;> tauto

theorem parity_east_of_not_visits (a b : ℤ)
    (h : ¬w.Visits (a + 1, b) ∨ ¬w.Visits (a + 1, b + 1)) :
    w.parity (a + 1, b) = w.parity (a, b) := by
  have := w.parity_east (a, b)
  rw [w.multiplicity_eq_zero_of_not_visits (e := Cell.eastEdge (a, b)) h, Nat.cast_zero,
    add_zero] at this
  exact this

theorem parity_north_of_not_visits (a b : ℤ)
    (h : ¬w.Visits (a, b + 1) ∨ ¬w.Visits (a + 1, b + 1)) :
    w.parity (a, b + 1) = w.parity (a, b) := by
  have := w.parity_north (a, b)
  rw [w.multiplicity_eq_zero_of_not_visits (e := Cell.northEdge (a, b)) h, Nat.cast_zero,
    add_zero] at this
  exact this

/-- **GEO1, off-walk vertices.** The four dual cells at an unvisited vertex `(a + 1, b + 1)`
have the same parity. -/
theorem parity_around_of_not_visits (a b : ℤ) (h : ¬w.Visits (a + 1, b + 1)) :
    w.parity (a, b) = w.parity (a + 1, b + 1) ∧ w.parity (a + 1, b) = w.parity (a + 1, b + 1) ∧
      w.parity (a, b + 1) = w.parity (a + 1, b + 1) := by
  have h1 := w.parity_east_of_not_visits a b (Or.inr h)
  have h2 := w.parity_north_of_not_visits a b (Or.inr h)
  have h3 := w.parity_east_of_not_visits a (b + 1) (Or.inl h)
  refine ⟨?_, ?_, ?_⟩
  · rw [h3, h2]
  · rw [h3, h2, h1]
  · rw [h3]

/-- **GEO1, local constancy.** Adjacent unvisited lattice points have equal vertex parity. -/
theorem vertexParity_eq_of_unitStep {p q : Point} (hpq : UnitStep p q) (hp : ¬w.Visits p)
    (hq : ¬w.Visits q) : w.vertexParity p = w.vertexParity q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [UnitStep] at hpq
  unfold vertexParity
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hq ⊢
  · exact (w.parity_east_of_not_visits x y (Or.inl hq)).symm
  · have := w.parity_east_of_not_visits (x - 1) y (Or.inl (by simpa using hp))
    simpa using this
  · exact (w.parity_north_of_not_visits x y (Or.inl hq)).symm
  · have := w.parity_north_of_not_visits x (y - 1) (Or.inl (by simpa using hp))
    simpa using this

theorem onWalk_iff_pos (e : UnitEdge) : w.OnWalk e ↔ 0 < w.multiplicity e := by
  unfold OnWalk multiplicity
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi, ht⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨mem_range.mpr hi, ht⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨hi, ht⟩ := Finset.mem_filter.mp hi
    exact ⟨i, mem_range.mp hi, ht⟩

/-- On a simple cycle every edge is traversed at most once. -/
theorem multiplicity_le_one (hs : w.IsSimple) (e : UnitEdge) : w.multiplicity e ≤ 1 := by
  unfold multiplicity
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hi hj
  obtain ⟨hn, hinj⟩ := hs
  have succ_idx : ∀ k < w.length, ∃ k' < w.length, w.vertex (k + 1) = w.vertex k' ∧
      (k' = k + 1 ∨ (k + 1 = w.length ∧ k' = 0)) := by
    intro k hk
    by_cases hk1 : k + 1 < w.length
    · exact ⟨k + 1, hk1, rfl, Or.inl rfl⟩
    · refine ⟨0, by omega, ?_, Or.inr ⟨by omega, rfl⟩⟩
      rw [show k + 1 = w.length by omega, w.closed]
  obtain ⟨i', hi'n, hvi', hi'⟩ := succ_idx i hi.1
  obtain ⟨j', hj'n, hvj', hj'⟩ := succ_idx j hj.1
  rcases hi.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hj.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact hinj i hi.1 j hj.1 (a1.trans b1.symm)
  · have e1 := hinj i hi.1 j' hj'n (a1.trans (b2.symm.trans hvj'))
    have e2 := hinj i' hi'n j hj.1 (hvi'.symm.trans (a2.trans b1.symm))
    omega
  · have e1 := hinj i hi.1 j' hj'n (a1.trans (b2.symm.trans hvj'))
    have e2 := hinj i' hi'n j hj.1 (hvi'.symm.trans (a2.trans b1.symm))
    omega
  · exact hinj i hi.1 j hj.1 (a1.trans b1.symm)

/-- On a simple cycle, odd multiplicity is ordinary edge membership. -/
theorem cast_multiplicity_eq_one_iff (hs : w.IsSimple) (e : UnitEdge) :
    (w.multiplicity e : ZMod 2) = 1 ↔ w.OnWalk e := by
  rw [w.onWalk_iff_pos]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (w.multiplicity_le_one hs e) with h | h <;>
    rw [h] <;> decide

/-- **GEO1, simple-cycle corollary (vertical neighbours).** -/
theorem simpleCycle_parity_north_ne_iff (hs : w.IsSimple) (c : Cell) :
    w.parity c.north ≠ w.parity c ↔ w.OnWalk c.northEdge := by
  rw [w.parity_north, zmod2_add_ne_self_iff, w.cast_multiplicity_eq_one_iff hs]

/-- **GEO1, simple-cycle corollary (horizontal neighbours).** -/
theorem simpleCycle_parity_east_ne_iff (hs : w.IsSimple) (c : Cell) :
    w.parity c.east ≠ w.parity c ↔ w.OnWalk c.eastEdge := by
  rw [w.parity_east, zmod2_add_ne_self_iff, w.cast_multiplicity_eq_one_iff hs]

end ClosedWalk

/-- The dual cell on the left of the unit step `p → q` (sharing the step's edge). -/
def leftCell (p q : Point) : Cell :=
  if q.1 = p.1 + 1 ∧ q.2 = p.2 then (p.1, p.2)
  else if q.1 = p.1 - 1 ∧ q.2 = p.2 then (p.1 - 1, p.2 - 1)
  else if q.1 = p.1 ∧ q.2 = p.2 + 1 then (p.1 - 1, p.2)
  else (p.1, p.2 - 1)

/-- The dual cell on the right of the unit step `p → q` (sharing the step's edge). -/
def rightCell (p q : Point) : Cell :=
  if q.1 = p.1 + 1 ∧ q.2 = p.2 then (p.1, p.2 - 1)
  else if q.1 = p.1 - 1 ∧ q.2 = p.2 then (p.1 - 1, p.2)
  else if q.1 = p.1 ∧ q.2 = p.2 + 1 then (p.1, p.2)
  else (p.1 - 1, p.2 - 1)

section CellValues

variable (a b : ℤ)

theorem leftCell_east : leftCell (a, b) (a + 1, b) = (a, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_west : leftCell (a, b) (a - 1, b) = (a - 1, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_north : leftCell (a, b) (a, b + 1) = (a - 1, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_south : leftCell (a, b) (a, b - 1) = (a, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_from_west : leftCell (a - 1, b) (a, b) = (a - 1, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_from_east : leftCell (a + 1, b) (a, b) = (a, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> first | omega | simp

theorem leftCell_from_south : leftCell (a, b - 1) (a, b) = (a - 1, b - 1) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem leftCell_from_north : leftCell (a, b + 1) (a, b) = (a, b) := by
  unfold leftCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> first | omega | simp

theorem rightCell_east : rightCell (a, b) (a + 1, b) = (a, b - 1) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem rightCell_west : rightCell (a, b) (a - 1, b) = (a - 1, b) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem rightCell_north : rightCell (a, b) (a, b + 1) = (a, b) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem rightCell_south : rightCell (a, b) (a, b - 1) = (a - 1, b - 1) := by
  unfold rightCell; dsimp only; split_ifs <;> simp only [Prod.mk.injEq] <;> omega

end CellValues

private theorem zmod2_eq_add_one_of_ne {a b : ZMod 2} (h : a ≠ b) : a = b + 1 := by
  revert a b; decide

private theorem unitStep_to_cases {x q : Point} (h : UnitStep x q) :
    q = (x.1 + 1, x.2) ∨ q = (x.1 - 1, x.2) ∨ q = (x.1, x.2 + 1) ∨ q = (x.1, x.2 - 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := q
  simp only [UnitStep] at h
  simp only [Prod.mk.injEq]
  omega

private theorem unitStep_from_cases {u x : Point} (h : UnitStep u x) :
    u = (x.1 - 1, x.2) ∨ u = (x.1 + 1, x.2) ∨ u = (x.1, x.2 - 1) ∨ u = (x.1, x.2 + 1) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := u
  simp only [UnitStep] at h
  simp only [Prod.mk.injEq]
  omega

namespace ClosedWalk

variable (w : ClosedWalk)

/-- **GEO2, local turn consistency.** At a vertex `x` entered from `u` and left towards
`y ≠ u` (straight, left or right turn), if every walk edge at `x` is one of the two used
edges, the left cells of the two steps have equal parity. -/
theorem leftCell_parity_eq_of_turn {u x y : Point} (hux : UnitStep u x) (hxy : UnitStep x y)
    (hyu : y ≠ u)
    (hfree : ∀ e : UnitEdge, (e.base = x ∨ e.tip = x) → w.OnWalk e →
      e.Traverses u x ∨ e.Traverses x y) :
    w.parity (leftCell u x) = w.parity (leftCell x y) := by
  have hu := unitStep_from_cases hux
  have hy := unitStep_to_cases hxy
  obtain ⟨a, b⟩ := x
  simp only at hu hy
  have free : ∀ e : UnitEdge, (e.base = (a, b) ∨ e.tip = (a, b)) → ¬e.Traverses u (a, b) →
      ¬e.Traverses (a, b) y → (w.multiplicity e : ZMod 2) = 0 := by
    intro e he h1 h2
    have hn : ¬w.OnWalk e := fun hon => (hfree e he hon).elim h1 h2
    rw [w.onWalk_iff_pos, not_lt, Nat.le_zero] at hn
    rw [hn, Nat.cast_zero]
  have zN := free (.vertical (a, b)) (Or.inl rfl)
  have zE := free (.horizontal (a, b)) (Or.inl rfl)
  have zW := free (.horizontal (a - 1, b)) (Or.inr (by simp [UnitEdge.tip]))
  have zS := free (.vertical (a, b - 1)) (Or.inr (by simp [UnitEdge.tip]))
  have hN := w.parity_east (a - 1, b)
  have hE := w.parity_north (a, b - 1)
  have hW := w.parity_north (a - 1, b - 1)
  have hS := w.parity_east (a - 1, b - 1)
  simp only [Cell.east, Cell.north, Cell.eastEdge, Cell.northEdge, sub_add_cancel] at hN hE hW hS
  clear free hfree hux hxy
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hyu
    | (simp only [leftCell_from_west, leftCell_from_east, leftCell_from_south,
          leftCell_from_north, leftCell_east, leftCell_west, leftCell_north, leftCell_south] <;>
       (first
         | rw [zN (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hN
         | clear hN) <;>
       (first
         | rw [zE (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hE
         | clear hE) <;>
       (first
         | rw [zW (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hW
         | clear hW) <;>
       (first
         | rw [zS (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega)
             (by simp only [UnitEdge.Traverses, UnitEdge.base, UnitEdge.tip, Prod.mk.injEq]; omega), add_zero] at hS
         | clear hS) <;>
       (clear zN zE zW zS hyu
        generalize w.parity (a, b) = tNE at *
        generalize w.parity (a - 1, b) = tNW at *
        generalize w.parity (a - 1, b - 1) = tSW at *
        generalize w.parity (a, b - 1) = tSE at *
        subst_vars
        try rfl))

/-- On a simple cycle with `i + 1 < length` the walk does not immediately backtrack. -/
theorem IsSimple.no_backtrack {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i + 1 < w.length) : w.vertex (i + 1 + 1) ≠ w.vertex i := by
  intro h
  by_cases h2 : i + 1 + 1 < w.length
  · have := hs.2 (i + 1 + 1) h2 i (by omega) h
    omega
  · have hn : i + 1 + 1 = w.length := by omega
    rw [hn, w.closed] at h
    have := hs.2 0 (by omega) i (by omega) h
    have := hs.1
    omega

/-- On a simple cycle the only walk edges at `vertex (i + 1)` are those of steps `i` and
`i + 1`. -/
theorem IsSimple.incident {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    (e : UnitEdge) (he : e.base = w.vertex (i + 1) ∨ e.tip = w.vertex (i + 1))
    (hon : w.OnWalk e) :
    e.Traverses (w.vertex i) (w.vertex (i + 1)) ∨
      e.Traverses (w.vertex (i + 1)) (w.vertex (i + 1 + 1)) := by
  obtain ⟨m, hm, ht⟩ := hon
  have hx : w.vertex (i + 1) = w.vertex m ∨ w.vertex (i + 1) = w.vertex (m + 1) := by
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with he | he <;>
      first
      | exact Or.inl (he.symm.trans h1.symm)
      | exact Or.inr (he.symm.trans h2.symm)
  rcases hx with hx | hx
  · have : i + 1 = m := hs.2 (i + 1) hi m hm hx
    subst this
    exact Or.inr ht
  · by_cases hm1 : m + 1 < w.length
    · have h1 : i + 1 = m + 1 := hs.2 (i + 1) hi (m + 1) hm1 hx
      have : m = i := by omega
      subst this
      exact Or.inl ht
    · have hn : m + 1 = w.length := by omega
      rw [hn, w.closed] at hx
      have := hs.2 (i + 1) hi 0 (by omega) hx
      omega

/-- **GEO2, propagation step.** Consecutive steps of a simple cycle have equal left-side
parity. -/
theorem IsSimple.leftCell_parity_succ {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i + 1 < w.length) :
    w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex (i + 1)) (w.vertex (i + 1 + 1))) :=
  w.leftCell_parity_eq_of_turn (w.step i (by omega)) (w.step (i + 1) hi) (hs.no_backtrack hi)
    (fun e he hon => hs.incident hi e he hon)

private theorem parity_ne_south {w : ClosedWalk} (hs : w.IsSimple) (a b : ℤ)
    (h : w.OnWalk (.horizontal (a, b))) : w.parity (a, b - 1) ≠ w.parity (a, b) := by
  have h' := (w.simpleCycle_parity_north_ne_iff hs (a, b - 1)).mpr
    (by simp only [Cell.northEdge, sub_add_cancel]; exact h)
  simp only [Cell.north, sub_add_cancel] at h'
  exact Ne.symm h'

private theorem parity_ne_west {w : ClosedWalk} (hs : w.IsSimple) (a b : ℤ)
    (h : w.OnWalk (.vertical (a, b))) : w.parity (a - 1, b) ≠ w.parity (a, b) := by
  have h' := (w.simpleCycle_parity_east_ne_iff hs (a - 1, b)).mpr
    (by simp only [Cell.eastEdge, sub_add_cancel]; exact h)
  simp only [Cell.east, sub_add_cancel] at h'
  exact Ne.symm h'

/-- **GEO2, opposite sides.** The right and left cells of every step of a simple cycle
have opposite parity. -/
theorem IsSimple.rightCell_parity {w : ClosedWalk} (hs : w.IsSimple) {i : ℕ}
    (hi : i < w.length) :
    w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) + 1 := by
  have hstep := w.step i hi
  have htr : ∀ e : UnitEdge, e.Traverses (w.vertex i) (w.vertex (i + 1)) → w.OnWalk e :=
    fun e he => ⟨i, hi, he⟩
  have hq := unitStep_to_cases hstep
  generalize w.vertex (i + 1) = q at *
  generalize w.vertex i = p at *
  obtain ⟨a, b⟩ := p
  simp only at hq
  apply zmod2_eq_add_one_of_ne
  rcases hq with rfl | rfl | rfl | rfl
  · rw [rightCell_east, leftCell_east]
    exact parity_ne_south hs a b (htr _ (Or.inl ⟨rfl, rfl⟩))
  · rw [rightCell_west, leftCell_west]
    exact Ne.symm (parity_ne_south hs (a - 1) b
      (htr _ (Or.inr ⟨by simp [UnitEdge.tip], rfl⟩)))
  · rw [rightCell_north, leftCell_north]
    exact Ne.symm (parity_ne_west hs a b (htr _ (Or.inl ⟨rfl, rfl⟩)))
  · rw [rightCell_south, leftCell_south]
    exact parity_ne_west hs a (b - 1) (htr _ (Or.inr ⟨by simp [UnitEdge.tip], rfl⟩))

/-- **GEO2, constancy.** Left-side parity is the same at every step of a simple cycle. -/
theorem IsSimple.leftCell_parity_const {w : ClosedWalk} (hs : w.IsSimple) :
    ∀ i < w.length, w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (leftCell (w.vertex 0) (w.vertex 1)) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ k ih =>
      rw [← hs.leftCell_parity_succ (by omega : k + 1 < w.length)]
      exact ih (by omega)

end ClosedWalk

end Planar

end Geometry

end Tile

end

/- Lemmas.PlanarToolkit -/

section

namespace MW17.Planar

open Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk

/-- The doubled-lattice point of a tile cell. -/
def dbl (p : MW17.Pos) : Point := (2 * p 0, 2 * p 1)

/-- The doubled-lattice point of the midpoint of the lattice edge `p q`. -/
def midP (p q : MW17.Pos) : Point := (p 0 + q 0, p 1 + q 1)

theorem unitStep_dbl_midP {p q : MW17.Pos} (h : UnitStep (Point.ofPosition p) (Point.ofPosition q)) :
    UnitStep (dbl p) (midP p q) ∧ UnitStep (midP p q) (dbl q) := by
  simp only [UnitStep, Point.ofPosition_fst, Point.ofPosition_snd, dbl, midP] at h ⊢
  omega

/-- Clockwise quarter turn on points, `(x, y) ↦ (y, -x)` (frozen `rho`). -/
def rhoP (v : Point) : Point := (v.2, -v.1)

/-- Index of `x` in `τ = (ρu, ρ²u, ρ³u)` (`1, 2, 3`), `0` if absent (frozen `tauIndex`). -/
def tauP (u x : Point) : ℕ :=
  if x = rhoP u then 1 else if x = rhoP (rhoP u) then 2 else if x = rhoP (rhoP (rhoP u)) then 3
    else 0

theorem unitStep_add {p q : Point} (h : UnitStep p q) (t : Point) : UnitStep (p + t) (q + t) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨t1, t2⟩ := t
  simp only [UnitStep, Prod.mk_add_mk] at h ⊢
  omega

/-- The walk translated by `t`. -/
def shift (w : ClosedWalk) (t : Point) : ClosedWalk where
  length := w.length
  vertex j := w.vertex j + t
  step i hi := unitStep_add (w.step i hi) t
  closed := by
    show w.vertex w.length + t = w.vertex 0 + t
    rw [w.closed]

theorem rayCross_add (c : Cell) (p q t : Point) :
    RayCross c (p + t) (q + t) ↔ RayCross (c - t) p q := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨t1, t2⟩ := t
  simp only [RayCross, Prod.mk_add_mk, Prod.mk_sub_mk]
  constructor <;> intro h <;> omega

theorem parity_shift (w : ClosedWalk) (t : Point) (c : Cell) :
    (shift w t).parity c = w.parity (c - t) := by
  unfold ClosedWalk.parity ClosedWalk.crossingCount
  congr 2
  apply Finset.filter_congr
  intro j _
  exact rayCross_add c _ _ t

theorem isSimple_shift {w : ClosedWalk} (hs : w.IsSimple) (t : Point) : (shift w t).IsSimple :=
  ⟨hs.1, fun i hi j hj h => hs.2 i hi j hj (add_right_cancel h)⟩

theorem leftCell_add (p q t : Point) : leftCell (p + t) (q + t) = leftCell p q + t := by
  unfold leftCell
  simp only [Prod.fst_add, Prod.snd_add, add_left_inj]
  split_ifs <;> refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

theorem rightCell_add (p q t : Point) : rightCell (p + t) (q + t) = rightCell p q + t := by
  unfold rightCell
  simp only [Prod.fst_add, Prod.snd_add, add_left_inj]
  split_ifs <;> refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

open Classical in
theorem cast_mult_eq_ind (w : ClosedWalk) (hs : w.IsSimple) (e : UnitEdge) :
    (w.multiplicity e : ZMod 2) = ind (w.OnWalk e) := by
  unfold ind
  split_ifs with h
  · exact (w.cast_multiplicity_eq_one_iff hs e).mpr h
  · have h' : (w.multiplicity e : ZMod 2) ≠ 1 := fun h'' =>
      h ((w.cast_multiplicity_eq_one_iff hs e).mp h'')
    generalize (w.multiplicity e : ZMod 2) = x at h' ⊢
    revert x
    decide

theorem cast_mult_at (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    (e : UnitEdge) (he : e.base = w.vertex (i + 1) ∨ e.tip = w.vertex (i + 1)) :
    (w.multiplicity e : ZMod 2) =
      ind (e.Traverses (w.vertex i) (w.vertex (i + 1)) ∨
        e.Traverses (w.vertex (i + 1)) (w.vertex (i + 1 + 1))) := by
  classical
  rw [cast_mult_eq_ind w hs e]
  apply ind_congr
  constructor
  · exact hs.incident hi e he
  · rintro (h | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨i + 1, hi, h⟩

theorem unitStep_to_zero {p : Point} (h : UnitStep p (0, 0)) :
    p = (-1, 0) ∨ p = (1, 0) ∨ p = (0, -1) ∨ p = (0, 1) := by
  obtain ⟨a, b⟩ := p
  simp only [UnitStep, Prod.mk.injEq] at h ⊢
  omega

theorem unitStep_from_zero {q : Point} (h : UnitStep (0, 0) q) :
    q = (1, 0) ∨ q = (-1, 0) ∨ q = (0, 1) ∨ q = (0, -1) := by
  obtain ⟨a, b⟩ := q
  simp only [UnitStep, Prod.mk.injEq] at h ⊢
  omega

/-- (LS) at a vertex placed at the origin. -/
theorem side_of_turn_zero (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    (hz : w.vertex (i + 1) = (0, 0)) {m : Point} (hm : UnitStep (0, 0) m)
    (hmu : m ≠ w.vertex i) (hmb : m ≠ w.vertex (i + 1 + 1)) :
    w.parity (leftCell (0, 0) m) = w.parity (rightCell (0, 0) (w.vertex (i + 1 + 1))) ↔
      tauP (w.vertex i) (w.vertex (i + 1 + 1)) < tauP (w.vertex i) m := by
  have hu := w.step i (by omega)
  have hb := w.step (i + 1) hi
  have hub := hs.no_backtrack hi
  have r1 := w.parity_north (-1, -1)
  have r2 := w.parity_north (0, -1)
  have r3 := w.parity_east (-1, -1)
  have r4 := w.parity_east (-1, 0)
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r1
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r2
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r3
  rw [cast_mult_at w hs hi _ (by rw [hz]; decide)] at r4
  rw [hz] at r1 r2 r3 r4 hu hb
  generalize w.vertex i = u at *
  generalize w.vertex (i + 1 + 1) = b at *
  rcases unitStep_to_zero hu with rfl | rfl | rfl | rfl <;>
  rcases unitStep_from_zero hb with rfl | rfl | rfl | rfl <;>
  rcases unitStep_from_zero hm with rfl | rfl | rfl | rfl <;>
  first
    | exact absurd rfl hub
    | exact absurd rfl hmu
    | exact absurd rfl hmb
    | (revert r1 r2 r3 r4
       simp only [Cell.north, Cell.east, Cell.northEdge, Cell.eastEdge]
       norm_num [leftCell, rightCell, tauP, rhoP, ind, UnitEdge.Traverses, UnitEdge.base,
         UnitEdge.tip] <;>
       (generalize w.parity (-1, -1) = A
        generalize w.parity (0, -1) = B
        generalize w.parity (-1, 0) = C
        generalize w.parity (0, 0) = D
        revert A B C D
        decide))

/-- **(LS), (LS-half).**  At the vertex `z = w.vertex (i+1)` of a simple closed walk, entered
from `u = w.vertex i` and left towards `b = w.vertex (i+2)`, a neighbour `m ∉ {u, b}` of `z` lies on
the right side of the walk (the parity of the right cell of `z → b`) iff it makes a right turn. -/
theorem side_of_turn (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i + 1 < w.length)
    {m : Point} (hm : UnitStep (w.vertex (i + 1)) m)
    (hmu : m ≠ w.vertex i) (hmb : m ≠ w.vertex (i + 1 + 1)) :
    w.parity (leftCell (w.vertex (i + 1)) m) =
        w.parity (rightCell (w.vertex (i + 1)) (w.vertex (i + 1 + 1))) ↔
      tauP (w.vertex i - w.vertex (i + 1)) (w.vertex (i + 1 + 1) - w.vertex (i + 1)) <
        tauP (w.vertex i - w.vertex (i + 1)) (m - w.vertex (i + 1)) := by
  set z := w.vertex (i + 1) with hzdef
  have hz' : (shift w (-z)).vertex (i + 1) = (0, 0) := by
    show w.vertex (i + 1) + -z = (0, 0)
    rw [← hzdef, add_neg_cancel]
    rfl
  have hm' : UnitStep (0, 0) (m + -z) := by
    have := unitStep_add hm (-z)
    rwa [add_neg_cancel] at this
  have key := side_of_turn_zero (shift w (-z)) (isSimple_shift hs (-z)) hi hz' hm'
    (fun h => hmu (add_right_cancel h)) (fun h => hmb (add_right_cancel h))
  have h0z : ((0, 0) : Point) + z = z := zero_add z
  have eL : leftCell (0, 0) (m + -z) - -z = leftCell z m := by
    have := leftCell_add (0, 0) (m + -z) z
    rw [h0z, neg_add_cancel_right] at this
    rw [sub_neg_eq_add, ← this]
  have eR : rightCell (0, 0) (w.vertex (i + 1 + 1) + -z) - -z =
      rightCell z (w.vertex (i + 1 + 1)) := by
    have := rightCell_add (0, 0) (w.vertex (i + 1 + 1) + -z) z
    rw [h0z, neg_add_cancel_right] at this
    rw [sub_neg_eq_add, ← this]
  rw [parity_shift, parity_shift] at key
  change w.parity (leftCell (0, 0) (m + -z) - -z) =
      w.parity (rightCell (0, 0) (w.vertex (i + 1 + 1) + -z) - -z) ↔
    tauP (w.vertex i + -z) (w.vertex (i + 1 + 1) + -z) < tauP (w.vertex i + -z) (m + -z) at key
  rw [eL, eR] at key
  simpa only [sub_eq_add_neg] using key

/-- The four dual cells at an off-walk point all have its vertex parity. -/
theorem parity_eq_vertexParity_of_corner (w : ClosedWalk) {m : Point} (hm : ¬ w.Visits m)
    {c : Cell} (h1 : c.1 = m.1 - 1 ∨ c.1 = m.1) (h2 : c.2 = m.2 - 1 ∨ c.2 = m.2) :
    w.parity c = w.vertexParity m := by
  obtain ⟨a, b⟩ := m
  obtain ⟨c1, c2⟩ := c
  simp only at h1 h2
  have hm' : ¬ w.Visits ((a - 1) + 1, (b - 1) + 1) := by simpa using hm
  obtain ⟨e1, e2, e3⟩ := w.parity_around_of_not_visits (a - 1) (b - 1) hm'
  simp only [sub_add_cancel] at e1 e2 e3
  unfold ClosedWalk.vertexParity
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact e1
  · exact e3
  · exact e2
  · rfl

theorem leftCell_corner {z m : Point} (h : UnitStep z m) :
    ((leftCell z m).1 = m.1 - 1 ∨ (leftCell z m).1 = m.1) ∧
      ((leftCell z m).2 = m.2 - 1 ∨ (leftCell z m).2 = m.2) := by
  obtain ⟨x, y⟩ := z
  obtain ⟨a, b⟩ := m
  simp only [UnitStep] at h
  unfold leftCell
  split_ifs <;> simp only <;> omega

/-- The side of the edge `z → m` (its left cell) is the side of its off-walk end `m`. -/
theorem vertexParity_eq_leftCell (w : ClosedWalk) {z m : Point} (h : UnitStep z m)
    (hm : ¬ w.Visits m) : w.vertexParity m = w.parity (leftCell z m) :=
  (parity_eq_vertexParity_of_corner w hm (leftCell_corner h).1 (leftCell_corner h).2).symm

/-- **(G)** Adjacent tiles whose doubled cells and edge midpoint are off the walk are on the
same side. -/
theorem side_eq_of_adjacent (w : ClosedWalk) {p q : MW17.Pos}
    (h : UnitStep (Point.ofPosition p) (Point.ofPosition q)) (hp : ¬ w.Visits (dbl p))
    (hpq : ¬ w.Visits (midP p q)) (hq : ¬ w.Visits (dbl q)) :
    w.vertexParity (dbl p) = w.vertexParity (dbl q) :=
  (w.vertexParity_eq_of_unitStep (unitStep_dbl_midP h).1 hp hpq).trans
    (w.vertexParity_eq_of_unitStep (unitStep_dbl_midP h).2 hpq hq)

/-- **(G)** along a lattice path `f 0, …, f n` avoiding the walk. -/
theorem side_eq_along (w : ClosedWalk) (f : ℕ → MW17.Pos) (n : ℕ)
    (hstep : ∀ j < n, UnitStep (Point.ofPosition (f j)) (Point.ofPosition (f (j + 1))))
    (hcell : ∀ j ≤ n, ¬ w.Visits (dbl (f j)))
    (hmid : ∀ j < n, ¬ w.Visits (midP (f j) (f (j + 1)))) :
    w.vertexParity (dbl (f n)) = w.vertexParity (dbl (f 0)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [← ih (fun j hj => hstep j (by omega)) (fun j hj => hcell j (by omega))
      (fun j hj => hmid j (by omega))]
    exact (side_eq_of_adjacent w (hstep k (by omega)) (hcell k (by omega)) (hmid k (by omega))
      (hcell (k + 1) le_rfl)).symm

/-- A dual cell whose downward ray, on one of its two bounding columns, meets no vertex of the
walk has parity `0`. -/
theorem parity_eq_zero_of_ray (w : ClosedWalk) (c : Cell) (x : ℤ) (hx : x = c.1 ∨ x = c.1 + 1)
    (hray : ∀ j ≤ w.length, (w.vertex j).1 = x → c.2 < (w.vertex j).2) : w.parity c = 0 := by
  have h0 : w.crossingCount c = 0 := by
    unfold ClosedWalk.crossingCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj hc
    have hj' := Finset.mem_range.mp hj
    obtain ⟨hy, hle, hxs⟩ := hc
    have a1 := hray j hj'.le
    have a2 := hray (j + 1) hj'
    rcases hx with rfl | rfl <;> rcases hxs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (a1 h1) (by omega)
    · exact absurd (a2 h2) (by omega)
    · exact absurd (a2 h2) (by omega)
    · exact absurd (a1 h1) (by omega)
  unfold ClosedWalk.parity
  rw [h0, Nat.cast_zero]

/-- **(SR), eastward step.**  If the open south ray below the end `b` of an eastward step
`a → b` meets no vertex of the walk, the right (south) cell is exterior (parity 0) and, for a
simple walk, the left cell has parity 1. -/
theorem sr_east (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i < w.length)
    (hE : w.vertex (i + 1) = ((w.vertex i).1 + 1, (w.vertex i).2))
    (hray : ∀ j ≤ w.length, (w.vertex j).1 = (w.vertex (i + 1)).1 →
      (w.vertex (i + 1)).2 ≤ (w.vertex j).2) :
    w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) = 0 ∧
      w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = 1 := by
  have hr : w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) = 0 := by
    have hc : rightCell (w.vertex i) (w.vertex (i + 1)) = ((w.vertex i).1, (w.vertex i).2 - 1) := by
      rw [hE]; exact rightCell_east _ _
    rw [hc]
    refine parity_eq_zero_of_ray w _ ((w.vertex i).1 + 1) (Or.inr rfl) fun j hj hjx => ?_
    have := hray j hj (by rw [hjx, hE])
    rw [hE] at this
    simp only at this ⊢
    omega
  refine ⟨hr, ?_⟩
  have h2 := hs.rightCell_parity hi
  rw [hr] at h2
  generalize w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = x at h2 ⊢
  revert x
  decide

/-- **(SR), westward step.**  Mirror image: the left (south) cell is exterior, the right cell
has parity 1. -/
theorem sr_west (w : ClosedWalk) (hs : w.IsSimple) {i : ℕ} (hi : i < w.length)
    (hW : w.vertex (i + 1) = ((w.vertex i).1 - 1, (w.vertex i).2))
    (hray : ∀ j ≤ w.length, (w.vertex j).1 = (w.vertex (i + 1)).1 →
      (w.vertex (i + 1)).2 ≤ (w.vertex j).2) :
    w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = 0 ∧
      w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) = 1 := by
  have hl : w.parity (leftCell (w.vertex i) (w.vertex (i + 1))) = 0 := by
    have hc : leftCell (w.vertex i) (w.vertex (i + 1)) =
        ((w.vertex i).1 - 1, (w.vertex i).2 - 1) := by
      rw [hW]; exact leftCell_west _ _
    rw [hc]
    refine parity_eq_zero_of_ray w _ ((w.vertex i).1 - 1) (Or.inl rfl) fun j hj hjx => ?_
    have := hray j hj (by rw [hjx, hW])
    rw [hW] at this
    simp only at this ⊢
    omega
  refine ⟨hl, ?_⟩
  rw [hs.rightCell_parity hi, hl]
  decide

end MW17.Planar

end

/- lemmas.TNPrefix -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u

@[simp] theorem mkTile_east {L : Type*} (n e s w : GluePort L) : mkTile n e s w east = e := rfl

@[simp] theorem mkTile_west {L : Type*} (n e s w : GluePort L) : mkTile n e s w west = w := rfl

@[simp] theorem mkTile_north {L : Type*} (n e s w : GluePort L) :
    mkTile n e s w north = n := rfl

@[simp] theorem mkTile_south {L : Type*} (n e s w : GluePort L) :
    mkTile n e s w south = s := rfl

@[simp] theorem east_opposite : east.opposite = west := rfl

@[simp] theorem west_opposite : west.opposite = east := rfl

@[simp] theorem north_opposite : north.opposite = south := rfl

@[simp] theorem south_opposite : south.opposite = north := rfl

@[simp] theorem east_step_zero : east.step 0 = 1 := by
  simp [east, Direction.step, AxisSign.coefficient]

@[simp] theorem east_step_one : east.step 1 = 0 := by
  simp [east, Direction.step]

@[simp] theorem west_step_zero : west.step 0 = -1 := by
  simp [west, Direction.step, AxisSign.coefficient]

@[simp] theorem west_step_one : west.step 1 = 0 := by
  simp [west, Direction.step]

@[simp] theorem north_step_zero : north.step 0 = 0 := by
  simp [north, Direction.step]

@[simp] theorem north_step_one : north.step 1 = 1 := by
  simp [north, Direction.step, AxisSign.coefficient]

@[simp] theorem south_step_zero : south.step 0 = 0 := by
  simp [south, Direction.step]

@[simp] theorem south_step_one : south.step 1 = -1 := by
  simp [south, Direction.step, AxisSign.coefficient]

/-- The four directions of the plane. -/
theorem dir_cases (e : Direction 2) : e = east ∨ e = west ∨ e = north ∨ e = south := by
  rcases e with ⟨a, s⟩
  fin_cases a <;> cases s
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- Two points of the plane with equal coordinates are equal. -/
theorem pos_ext {p q : Pos} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

namespace FlippedL

variable (N : ℕ)

end FlippedL

end MW17

end

/- Lemmas.CurveKit -/

section

namespace MW17.Curve

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk

open MW17 MW17.Planar

/-- Two tile positions are lattice neighbours. -/
def Nbr (p q : MW17.Pos) : Prop := UnitStep (Point.ofPosition p) (Point.ofPosition q)

theorem nbr_iff (p q : MW17.Pos) : Nbr p q ↔
    (q 0 = p 0 + 1 ∧ q 1 = p 1) ∨ (q 0 = p 0 - 1 ∧ q 1 = p 1) ∨
      (q 0 = p 0 ∧ q 1 = p 1 + 1) ∨ (q 0 = p 0 ∧ q 1 = p 1 - 1) := by
  simp [Nbr, UnitStep, Point.ofPosition]

theorem nbr_of_interacts {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {a b : PTile Label} (h : Interacts S a b) : Nbr a.1 b.1 := by
  obtain ⟨e, he, -⟩ := h
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  simp only [Position.translate_apply] at h0 h1
  rw [nbr_iff]
  rcases dir_cases e with rfl | rfl | rfl | rfl <;>
    simp only [east_step_zero, east_step_one, west_step_zero, west_step_one, north_step_zero,
      north_step_one, south_step_zero, south_step_one] at h0 h1 <;> omega

theorem nbr_of_isPath {Label : Type*} [DecidableEq Label] {S : System 2 Label}
    {P : List (PTile Label)} (hP : IsPath S P) {i : ℕ} (hi : i + 1 < P.length) :
    Nbr (ps P i) (ps P (i + 1)) :=
  nbr_of_interacts (hP.1 i hi)

/-- The midpoint of a lattice edge determines the edge. -/
theorem midP_inj {p q p' q' : MW17.Pos} (h : Nbr p q) (h' : Nbr p' q')
    (e : midP p q = midP p' q') : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  simp only [midP, Prod.mk.injEq] at e
  rw [nbr_iff] at h h'
  rcases h with h | h | h | h <;> rcases h' with h' | h' | h' | h' <;>
    first
    | (left; exact ⟨pos_ext (by omega) (by omega), pos_ext (by omega) (by omega)⟩)
    | (right; exact ⟨pos_ext (by omega) (by omega), pos_ext (by omega) (by omega)⟩)

theorem dbl_ne_midP {p q r : MW17.Pos} (h : Nbr q r) : dbl p ≠ midP q r := by
  intro e
  simp only [dbl, midP, Prod.mk.injEq] at e
  rw [nbr_iff] at h
  omega

theorem dbl_inj {p q : MW17.Pos} (e : dbl p = dbl q) : p = q := by
  simp only [dbl, Prod.mk.injEq] at e
  exact pos_ext (by omega) (by omega)

/-- A finite family of integers has a lower bound. -/
theorem exists_lower_bound (f : ℕ → ℤ) (n : ℕ) : ∃ M, ∀ i < n, M ≤ f i := by
  induction n with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨min M (f n), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact le_trans (min_le_left _ _) (hM i h)
    · subst h; exact min_le_right _ _

/-- A finite point sequence `f 0, …, f (n - 1)`. -/
structure Seg where
  n : ℕ
  f : ℕ → Point

namespace Seg

def Mem (A : Seg) (p : Point) : Prop := ∃ i < A.n, A.f i = p

def Steps (A : Seg) : Prop := ∀ i, i + 1 < A.n → UnitStep (A.f i) (A.f (i + 1))

def Inj (A : Seg) : Prop := ∀ i < A.n, ∀ j < A.n, A.f i = A.f j → i = j

def cat (A B : Seg) : Seg := ⟨A.n + B.n, fun i => if i < A.n then A.f i else B.f (i - A.n)⟩

theorem cat_n (A B : Seg) : (A.cat B).n = A.n + B.n := rfl

theorem cat_f (A B : Seg) (i : ℕ) :
    (A.cat B).f i = if i < A.n then A.f i else B.f (i - A.n) := rfl

theorem cat_f_left (A B : Seg) {i : ℕ} (hi : i < A.n) : (A.cat B).f i = A.f i := by
  simp [cat_f, hi]

theorem cat_f_right (A B : Seg) (j : ℕ) : (A.cat B).f (A.n + j) = B.f j := by
  simp [cat_f]

theorem cat_f_ge (A B : Seg) {i : ℕ} (hi : A.n ≤ i) : (A.cat B).f i = B.f (i - A.n) := by
  simp [cat_f, show ¬ i < A.n by omega]

theorem cat_f_last (A B : Seg) (hB : 0 < B.n) : (A.cat B).f ((A.cat B).n - 1) = B.f (B.n - 1) := by
  rw [cat_n, cat_f_ge A B (by omega)]
  congr 1
  omega

theorem cat_mem {A B : Seg} {p : Point} : (A.cat B).Mem p ↔ A.Mem p ∨ B.Mem p := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < A.n
    · exact Or.inl ⟨i, h, (cat_f_left A B h).symm⟩
    · refine Or.inr ⟨i - A.n, by rw [cat_n] at hi; omega, ?_⟩
      rw [cat_f_ge A B (by omega)]
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨i, by rw [cat_n]; omega, cat_f_left A B hi⟩
    · exact ⟨A.n + j, by rw [cat_n]; omega, cat_f_right A B j⟩

theorem cat_steps {A B : Seg} (hA : A.Steps) (hB : B.Steps)
    (hj : 0 < A.n → 0 < B.n → UnitStep (A.f (A.n - 1)) (B.f 0)) : (A.cat B).Steps := by
  intro i hi
  rw [cat_n] at hi
  by_cases h1 : i + 1 < A.n
  · rw [cat_f_left A B h1, cat_f_left A B (by omega)]
    exact hA i h1
  · by_cases h2 : i < A.n
    · have hi' : i = A.n - 1 := by omega
      rw [cat_f_left A B h2, cat_f_ge A B (by omega), show i + 1 - A.n = 0 by omega, hi']
      exact hj (by omega) (by omega)
    · rw [cat_f_ge A B (by omega), cat_f_ge A B (by omega),
        show i + 1 - A.n = i - A.n + 1 by omega]
      exact hB _ (by omega)

theorem cat_inj {A B : Seg} (hA : A.Inj) (hB : B.Inj)
    (hd : ∀ p, A.Mem p → B.Mem p → False) : (A.cat B).Inj := by
  intro i hi j hj h
  rw [cat_n] at hi hj
  rw [cat_f, cat_f] at h
  split_ifs at h with h1 h2 h2
  · exact hA i h1 j h2 h
  · exact (hd _ ⟨i, h1, rfl⟩ ⟨j - A.n, by omega, h.symm⟩).elim
  · exact (hd _ ⟨j, h2, rfl⟩ ⟨i - A.n, by omega, h⟩).elim
  · have := hB _ (by omega) _ (by omega) h
    omega

/-- Close a sequence into a closed walk (the last point steps back to the first). -/
def close (A : Seg) (hs : A.Steps) (hc : 0 < A.n → UnitStep (A.f (A.n - 1)) (A.f 0)) :
    ClosedWalk where
  length := A.n
  vertex := fun i => A.f (i % A.n)
  step := by
    intro i hi
    show UnitStep (A.f (i % A.n)) (A.f ((i + 1) % A.n))
    rw [Nat.mod_eq_of_lt hi]
    by_cases h : i + 1 < A.n
    · rw [Nat.mod_eq_of_lt h]
      exact hs i h
    · rw [show i + 1 = A.n by omega, Nat.mod_self, show i = A.n - 1 by omega]
      exact hc (by omega)
  closed := by simp [Nat.mod_self]

variable {A : Seg} {hs : A.Steps} {hc : 0 < A.n → UnitStep (A.f (A.n - 1)) (A.f 0)}

theorem close_vertex {i : ℕ} (hi : i < A.n) : (A.close hs hc).vertex i = A.f i := by
  show A.f (i % A.n) = A.f i
  rw [Nat.mod_eq_of_lt hi]

theorem close_visits (hpos : 0 < A.n) {p : Point} : (A.close hs hc).Visits p ↔ A.Mem p := by
  constructor
  · rintro ⟨i, -, h⟩
    exact ⟨i % A.n, Nat.mod_lt _ hpos, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, le_of_lt hi, by rw [close_vertex hi]; exact h⟩

theorem close_isSimple (h3 : 3 ≤ A.n) (hi : A.Inj) : (A.close hs hc).IsSimple :=
  ⟨h3, fun i hi' j hj h => by
    rw [close_vertex hi', close_vertex hj] at h
    exact hi i hi' j hj h⟩

section cat4

variable {A B C D : Seg}

theorem cat4_mem {p : Point} :
    (((A.cat B).cat C).cat D).Mem p ↔ A.Mem p ∨ B.Mem p ∨ C.Mem p ∨ D.Mem p := by
  simp only [cat_mem, or_assoc]

theorem cat4_f_A {t : ℕ} (ht : t < A.n) : (((A.cat B).cat C).cat D).f t = A.f t := by
  rw [cat_f_left _ _ (show t < ((A.cat B).cat C).n by rw [cat_n, cat_n]; omega),
    cat_f_left _ _ (show t < (A.cat B).n by rw [cat_n]; omega), cat_f_left _ _ ht]

theorem cat4_f_B {t : ℕ} (ht : t < B.n) : (((A.cat B).cat C).cat D).f (A.n + t) = B.f t := by
  rw [cat_f_left _ _ (show A.n + t < ((A.cat B).cat C).n by rw [cat_n, cat_n]; omega),
    cat_f_left _ _ (show A.n + t < (A.cat B).n by rw [cat_n]; omega), cat_f_right]

theorem cat4_f_C {t : ℕ} (ht : t < C.n) :
    (((A.cat B).cat C).cat D).f (A.n + B.n + t) = C.f t := by
  rw [cat_f_left _ _ (show A.n + B.n + t < ((A.cat B).cat C).n by rw [cat_n, cat_n]; omega)]
  exact cat_f_right (A.cat B) C t

theorem cat4_f_D (t : ℕ) : (((A.cat B).cat C).cat D).f (A.n + B.n + C.n + t) = D.f t :=
  cat_f_right _ D t

theorem cat4_f_last (hD : 0 < D.n) :
    (((A.cat B).cat C).cat D).f ((((A.cat B).cat C).cat D).n - 1) = D.f (D.n - 1) :=
  cat_f_last _ _ hD

theorem cat4_steps (hA : A.Steps) (hB : B.Steps) (hC : C.Steps) (hD : D.Steps)
    (pB : 0 < B.n) (pC : 0 < C.n)
    (j1 : UnitStep (A.f (A.n - 1)) (B.f 0)) (j2 : UnitStep (B.f (B.n - 1)) (C.f 0))
    (j3 : UnitStep (C.f (C.n - 1)) (D.f 0)) : (((A.cat B).cat C).cat D).Steps :=
  cat_steps (cat_steps (cat_steps hA hB fun _ _ => j1) hC
    fun _ _ => by rw [cat_f_last A B pB]; exact j2) hD
    fun _ _ => by rw [cat_f_last (A.cat B) C pC]; exact j3

theorem cat4_inj (hA : A.Inj) (hB : B.Inj) (hC : C.Inj) (hD : D.Inj)
    (dAB : ∀ p, A.Mem p → B.Mem p → False) (dAC : ∀ p, A.Mem p → C.Mem p → False)
    (dAD : ∀ p, A.Mem p → D.Mem p → False) (dBC : ∀ p, B.Mem p → C.Mem p → False)
    (dBD : ∀ p, B.Mem p → D.Mem p → False) (dCD : ∀ p, C.Mem p → D.Mem p → False) :
    (((A.cat B).cat C).cat D).Inj := by
  refine cat_inj (cat_inj (cat_inj hA hB dAB) hC ?_) hD ?_
  · intro p h1 h2
    rcases cat_mem.1 h1 with h1 | h1
    · exact dAC p h1 h2
    · exact dBC p h1 h2
  · intro p h1 h2
    rcases cat_mem.1 h1 with h1 | h1
    · rcases cat_mem.1 h1 with h1 | h1
      · exact dAD p h1 h2
      · exact dBD p h1 h2
    · exact dCD p h1 h2

end cat4

end Seg

/-- Vertical run `(x, y0 + σ i)`, `i < n`. -/
def vert (x y0 σ : ℤ) (n : ℕ) : Seg := ⟨n, fun i => (x, y0 + σ * i)⟩

/-- Horizontal run `(x0 + σ i, y)`, `i < n`. -/
def horiz (x0 y σ : ℤ) (n : ℕ) : Seg := ⟨n, fun i => (x0 + σ * i, y)⟩

@[simp] theorem vert_n (x y0 σ : ℤ) (n : ℕ) : (vert x y0 σ n).n = n := rfl

@[simp] theorem horiz_n (x0 y σ : ℤ) (n : ℕ) : (horiz x0 y σ n).n = n := rfl

theorem vert_f (x y0 σ : ℤ) (n i : ℕ) : (vert x y0 σ n).f i = (x, y0 + σ * i) := rfl

theorem horiz_f (x0 y σ : ℤ) (n i : ℕ) : (horiz x0 y σ n).f i = (x0 + σ * i, y) := rfl

theorem vert_mem {x y0 σ : ℤ} {n : ℕ} {p : Point} :
    (vert x y0 σ n).Mem p ↔ ∃ i < n, p = (x, y0 + σ * i) := by
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem horiz_mem {x0 y σ : ℤ} {n : ℕ} {p : Point} :
    (horiz x0 y σ n).Mem p ↔ ∃ i < n, p = (x0 + σ * i, y) := by
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem unitStep_vert (x y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : UnitStep (x, y) (x, y + σ) := by
  unfold UnitStep
  rcases hσ with rfl | rfl
  · right; right; left; exact ⟨rfl, rfl⟩
  · right; right; right; exact ⟨rfl, by ring⟩

theorem unitStep_horiz (x y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : UnitStep (x, y) (x + σ, y) := by
  unfold UnitStep
  rcases hσ with rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · right; left; exact ⟨by ring, rfl⟩

theorem vert_steps (x y0 σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (vert x y0 σ n).Steps := by
  intro i _
  rw [vert_f, vert_f, show y0 + σ * ((i + 1 : ℕ) : ℤ) = (y0 + σ * i) + σ by push_cast; ring]
  exact unitStep_vert _ _ _ hσ

theorem horiz_steps (x0 y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (horiz x0 y σ n).Steps := by
  intro i _
  rw [horiz_f, horiz_f, show x0 + σ * ((i + 1 : ℕ) : ℤ) = (x0 + σ * i) + σ by push_cast; ring]
  exact unitStep_horiz _ _ _ hσ

theorem vert_inj (x y0 σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (vert x y0 σ n).Inj := by
  intro i _ j _ h
  simp only [vert, Prod.mk.injEq] at h
  rcases hσ with rfl | rfl <;> omega

theorem horiz_inj (x0 y σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ) : (horiz x0 y σ n).Inj := by
  intro i _ j _ h
  simp only [horiz, Prod.mk.injEq] at h
  rcases hσ with rfl | rfl <;> omega

/-- The `j`-th doubled point of the cell sequence `c`: `dbl (c i)` for `j = 2i`,
`midP (c i) (c (i+1))` for `j = 2i + 1`. -/
def dpt (c : ℕ → MW17.Pos) (j : ℕ) : Point :=
  (c (j / 2) 0 + c ((j + 1) / 2) 0, c (j / 2) 1 + c ((j + 1) / 2) 1)

theorem dpt_even (c : ℕ → MW17.Pos) (i : ℕ) : dpt c (2 * i) = dbl (c i) := by
  simp only [dpt, dbl, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]
  ext <;> simp only <;> ring

theorem dpt_odd (c : ℕ → MW17.Pos) (i : ℕ) : dpt c (2 * i + 1) = midP (c i) (c (i + 1)) := by
  simp only [dpt, midP, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1 + 1) / 2 = i + 1 by omega]

/-- Arc: the points `dpt c (a + i)`, `i < n`. -/
def arc (c : ℕ → MW17.Pos) (a n : ℕ) : Seg := ⟨n, fun i => dpt c (a + i)⟩

theorem arc_f (c : ℕ → MW17.Pos) (a n i : ℕ) : (arc c a n).f i = dpt c (a + i) := rfl

theorem arc_n (c : ℕ → MW17.Pos) (a n : ℕ) : (arc c a n).n = n := rfl

theorem arc_mem {c : ℕ → MW17.Pos} {a n : ℕ} {p : Point} :
    (arc c a n).Mem p ↔ ∃ j, a ≤ j ∧ j < a + n ∧ dpt c j = p := by
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [arc_n] at hi; exact ⟨a + i, by omega, by omega, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩
    exact ⟨j - a, by rw [arc_n]; omega, by simp only [arc_f]; congr 1; omega⟩

theorem dpt_of_even {c : ℕ → MW17.Pos} {t i : ℕ} (h : t = 2 * i) : dpt c t = dbl (c i) := by
  subst h; exact dpt_even c i

theorem dpt_of_odd {c : ℕ → MW17.Pos} {t i : ℕ} (h : t = 2 * i + 1) :
    dpt c t = midP (c i) (c (i + 1)) := by
  subst h; exact dpt_odd c i

/-- A point of an arc is a doubled cell or a glue midpoint, in coordinates. -/
theorem arc_pt {c : ℕ → MW17.Pos} {a n : ℕ} {q : Point} (h : (arc c a n).Mem q) :
    (∃ i, a ≤ 2 * i ∧ 2 * i < a + n ∧ q = (2 * c i 0, 2 * c i 1)) ∨
      (∃ i, a ≤ 2 * i + 1 ∧ 2 * i + 1 < a + n ∧
        q = (c i 0 + c (i + 1) 0, c i 1 + c (i + 1) 1)) := by
  obtain ⟨t, h1, h2, rfl⟩ := arc_mem.1 h
  rcases Nat.even_or_odd' t with ⟨i, rfl | rfl⟩
  · exact Or.inl ⟨i, h1, h2, dpt_even c i⟩
  · exact Or.inr ⟨i, h1, h2, dpt_odd c i⟩

theorem dpt_step (c : ℕ → MW17.Pos) (j : ℕ) (h : Nbr (c (j / 2)) (c (j / 2 + 1))) :
    UnitStep (dpt c j) (dpt c (j + 1)) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · rw [show 2 * i / 2 = i by omega] at h
    rw [dpt_even, show 2 * i + 1 = 2 * i + 1 from rfl, dpt_odd]
    exact (unitStep_dbl_midP h).1
  · rw [show (2 * i + 1) / 2 = i by omega] at h
    rw [dpt_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, dpt_even]
    exact (unitStep_dbl_midP h).2

theorem arc_steps (c : ℕ → MW17.Pos) (a n : ℕ)
    (hadj : ∀ j, a ≤ j → j + 1 < a + n → Nbr (c (j / 2)) (c (j / 2 + 1))) :
    (arc c a n).Steps := by
  intro i hi
  rw [arc_n] at hi
  simp only [arc_f, show a + (i + 1) = a + i + 1 by omega]
  exact dpt_step c (a + i) (hadj _ (by omega) (by omega))

/-- Two equal doubled points: both cells (equal), or both midpoints of the same edge. -/
theorem dpt_eq (c : ℕ → MW17.Pos) {j j' : ℕ} (hj : Nbr (c (j / 2)) (c (j / 2 + 1)))
    (hj' : Nbr (c (j' / 2)) (c (j' / 2 + 1))) (h : dpt c j = dpt c j') :
    (∃ i i', j = 2 * i ∧ j' = 2 * i' ∧ c i = c i') ∨
      (∃ i i', j = 2 * i + 1 ∧ j' = 2 * i' + 1 ∧
        ((c i = c i' ∧ c (i + 1) = c (i' + 1)) ∨ (c i = c (i' + 1) ∧ c (i + 1) = c i'))) := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' j' with ⟨i', rfl | rfl⟩
  · rw [dpt_even, dpt_even] at h
    exact Or.inl ⟨i, i', rfl, rfl, dbl_inj h⟩
  · rw [show (2 * i' + 1) / 2 = i' by omega] at hj'
    rw [dpt_even, dpt_odd] at h
    exact absurd h (dbl_ne_midP hj')
  · rw [show (2 * i + 1) / 2 = i by omega] at hj
    rw [dpt_odd, dpt_even] at h
    exact absurd h.symm (dbl_ne_midP hj)
  · rw [show (2 * i + 1) / 2 = i by omega] at hj
    rw [show (2 * i' + 1) / 2 = i' by omega] at hj'
    rw [dpt_odd, dpt_odd] at h
    exact Or.inr ⟨i, i', rfl, rfl, midP_inj hj hj' h⟩

/-- An arc of a cell sequence without repeated cells has no repeated point. -/
theorem arc_inj (c : ℕ → MW17.Pos) (a n : ℕ)
    (hadj : ∀ j, a ≤ j → j < a + n → Nbr (c (j / 2)) (c (j / 2 + 1)))
    (hinj : ∀ i i', a ≤ 2 * i + 1 → 2 * i ≤ a + n → a ≤ 2 * i' + 1 → 2 * i' ≤ a + n →
      c i = c i' → i = i') :
    (arc c a n).Inj := by
  intro u hu v hv h
  rw [arc_n] at hu hv
  simp only [arc_f] at h
  rcases dpt_eq c (hadj _ (by omega) (by omega)) (hadj _ (by omega) (by omega)) h with
    ⟨i, i', e1, e2, hc⟩ | ⟨i, i', e1, e2, hc | hc⟩
  · have := hinj i i' (by omega) (by omega) (by omega) (by omega) hc
    omega
  · have := hinj i i' (by omega) (by omega) (by omega) (by omega) hc.1
    omega
  · have h1 := hinj i (i' + 1) (by omega) (by omega) (by omega) (by omega) hc.1
    have h2 := hinj (i + 1) i' (by omega) (by omega) (by omega) (by omega) hc.2
    omega

theorem vp_vert (w : ClosedWalk) (x y0 σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (n : ℕ)
    (hoff : ∀ i ≤ n, ¬ w.Visits (x, y0 + σ * i)) :
    w.vertexParity (x, y0 + σ * n) = w.vertexParity (x, y0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih (fun i hi => hoff i (by omega))]
    refine (w.vertexParity_eq_of_unitStep ?_ (hoff n (by omega)) (hoff (n + 1) le_rfl)).symm
    rw [show y0 + σ * ((n + 1 : ℕ) : ℤ) = (y0 + σ * n) + σ by push_cast; ring]
    exact unitStep_vert _ _ _ hσ

/-- On a simple closed walk all right cells have the same parity. -/
theorem rightParity_eq (w : ClosedWalk) (hs : w.IsSimple) {i j : ℕ} (hi : i < w.length)
    (hj : j < w.length) :
    w.parity (rightCell (w.vertex i) (w.vertex (i + 1))) =
      w.parity (rightCell (w.vertex j) (w.vertex (j + 1))) := by
  rw [hs.rightCell_parity hi, hs.rightCell_parity hj, hs.leftCell_parity_const i hi,
    hs.leftCell_parity_const j hj]

end MW17.Curve

end

/- Lemmas.ClaimU -/

section

namespace MW17.ClaimU

open Tile Tile.ATAM Tile.Geometry Tile.Geometry.Planar Tile.Geometry.Planar.ClosedWalk

open MW17 MW17.Planar MW17.Curve MW17.Curve.Seg

/-- Hypotheses of the Claim U core. -/
structure UHyp (c : ℕ → MW17.Pos) (len p1 k : ℕ) (σ Xl Yl Xk Yk M : ℤ) : Prop where
  hσ : σ = 1 ∨ σ = -1
  hadj : ∀ i, i + 1 < len → Nbr (c i) (c (i + 1))
  hinj : ∀ i j, i < len → j < len → c i = c j → i = j
  hp1k : p1 < k
  hk : k + 1 < len
  hg1 : c (p1 + 1) 0 = c p1 0 + σ ∧ c (p1 + 1) 1 = c p1 1
  hgk : c (k + 1) 0 = c k 0 + σ ∧ c (k + 1) 1 = c k 1
  hXl : c p1 0 + c (p1 + 1) 0 = Xl
  hYl : c p1 1 + c (p1 + 1) 1 = Yl
  hXk : c k 0 + c (k + 1) 0 = Xk
  hYk : c k 1 + c (k + 1) 1 = Yk
  hdir : 0 < σ * (Xk - Xl)
  hvl : ∀ i, i + 1 < len → i ≠ p1 → c i 0 + c (i + 1) 0 = Xl → Yl ≤ c i 1 + c (i + 1) 1
  hvk : ∀ i, i + 1 < len → i ≠ k → c i 0 + c (i + 1) 0 = Xk → Yk ≤ c i 1 + c (i + 1) 1
  hM : ∀ i, i < len → M ≤ c i 1

variable {c : ℕ → MW17.Pos} {len p1 k : ℕ} {σ Xl Yl Xk Yk M : ℤ} {nU nD nB : ℕ}

theorem UHyp.arith (h : UHyp c len p1 k σ Xl Yl Xk Yk M) :
    Xl = 2 * c p1 0 + σ ∧ Yl = 2 * c p1 1 ∧ Xk = 2 * c k 0 + σ ∧ Yk = 2 * c k 1 ∧
      2 * M ≤ Yl ∧ 2 * M ≤ Yk ∧ Xl % 2 = 1 ∧ Xk % 2 = 1 ∧ 2 ≤ σ * (Xk - Xl) := by
  have h1 := h.hg1
  have h2 := h.hgk
  have e1 := h.hXl
  have e2 := h.hYl
  have e3 := h.hXk
  have e4 := h.hYk
  have hp := h.hp1k
  have hk := h.hk
  have m1 := h.hM p1 (by omega)
  have m2 := h.hM (p1 + 1) (by omega)
  have m3 := h.hM k (by omega)
  have m4 := h.hM (k + 1) hk
  have hd := h.hdir
  rcases h.hσ with rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem UHyp.glue_low (h : UHyp c len p1 k σ Xl Yl Xk Yk M) {i : ℕ} (hi : i + 1 < len) :
    2 * M ≤ c i 1 + c (i + 1) 1 := by
  have := h.hM i (by omega)
  have := h.hM (i + 1) hi
  omega

/-- The closed curve of Claim U, bottom row at height `2M - 1`. -/
def gam (c : ℕ → MW17.Pos) (p1 k : ℕ) (σ Xl Xk Yk M : ℤ) (nU nD nB : ℕ) : Seg :=
  (((vert Xl (2 * M - 1) 1 nU).cat (arc c (2 * p1 + 1) (2 * (k - p1) + 1))).cat
    (vert Xk (Yk - 1) (-1) nD)).cat (horiz (Xk - σ) (2 * M - 1) (-σ) nB)

theorem gam_n : (gam c p1 k σ Xl Xk Yk M nU nD nB).n = nU + (2 * (k - p1) + 1) + nD + nB := rfl

theorem memA (hnU : (nU : ℤ) = Yl - 2 * M + 1) {x y : ℤ}
    (hq : (vert Xl (2 * M - 1) 1 nU).Mem (x, y)) : x = Xl ∧ 2 * M - 1 ≤ y ∧ y ≤ Yl - 1 := by
  obtain ⟨i, hi, e⟩ := vert_mem.1 hq
  simp only [Prod.mk.injEq] at e
  omega

theorem memB (h : UHyp c len p1 k σ Xl Yl Xk Yk M) {x y : ℤ}
    (hq : (arc c (2 * p1 + 1) (2 * (k - p1) + 1)).Mem (x, y)) :
    (∃ i, p1 + 1 ≤ i ∧ i ≤ k ∧ x = 2 * c i 0 ∧ y = 2 * c i 1) ∨
      (∃ i, p1 ≤ i ∧ i ≤ k ∧ x = c i 0 + c (i + 1) 0 ∧ y = c i 1 + c (i + 1) 1) := by
  have hp := h.hp1k
  rcases arc_pt hq with ⟨i, h1, h2, e⟩ | ⟨i, h1, h2, e⟩ <;>
    simp only [Prod.mk.injEq] at e
  · exact Or.inl ⟨i, by omega, by omega, e.1, e.2⟩
  · exact Or.inr ⟨i, by omega, by omega, e.1, e.2⟩

theorem memC (hnD : (nD : ℤ) = Yk - 2 * M + 1) {x y : ℤ}
    (hq : (vert Xk (Yk - 1) (-1) nD).Mem (x, y)) : x = Xk ∧ 2 * M - 1 ≤ y ∧ y ≤ Yk - 1 := by
  obtain ⟨i, hi, e⟩ := vert_mem.1 hq
  simp only [Prod.mk.injEq] at e
  omega

theorem memD (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1)
    {x y : ℤ} (hq : (horiz (Xk - σ) (2 * M - 1) (-σ) nB).Mem (x, y)) :
    y = 2 * M - 1 ∧ min Xl Xk < x ∧ x < max Xl Xk := by
  obtain ⟨i, hi, e⟩ := horiz_mem.1 hq
  simp only [Prod.mk.injEq] at e
  have hd := h.hdir
  rcases h.hσ with rfl | rfl <;> omega

theorem gam_low (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) :
    ∀ q, (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem q → 2 * M - 1 ≤ q.2 := by
  rintro ⟨x, y⟩ hq
  show 2 * M - 1 ≤ y
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · exact (memA hnU hq).2.1
  · rcases memB h hq with ⟨i, h1, h2, -, rfl⟩ | ⟨i, h1, h2, -, rfl⟩
    · have := h.hM i (by have := h.hk; omega)
      omega
    · have := h.glue_low (i := i) (by have := h.hk; omega)
      omega
  · exact (memC hnD hq).2.1
  · have := (memD h hnB hq).1
    omega

theorem gam_steps (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).Steps := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -, -⟩ := h.arith
  have hp := h.hp1k
  have hk := h.hk
  refine cat4_steps (vert_steps _ _ _ (Or.inl rfl) _)
    (arc_steps _ _ _ fun j hj1 hj2 => h.hadj _ (by omega)) (vert_steps _ _ _ (Or.inr rfl) _)
    (horiz_steps _ _ _ (by rcases h.hσ with rfl | rfl <;> simp) _) (by simp only [arc_n]; omega)
    (by simp only [vert_n]; omega) ?_ ?_ ?_
  · simp only [vert_n, vert_f, arc_f]
    rw [dpt_of_odd (show 2 * p1 + 1 + 0 = 2 * p1 + 1 from rfl)]
    have e1 := h.hXl
    have e2 := h.hYl
    simp only [UnitStep, midP]
    omega
  · simp only [vert_f, arc_f, arc_n]
    rw [dpt_of_odd (show 2 * p1 + 1 + (2 * (k - p1) + 1 - 1) = 2 * k + 1 by omega)]
    have e1 := h.hXk
    have e2 := h.hYk
    simp only [UnitStep, midP]
    omega
  · simp only [vert_n, vert_f, horiz_f]
    rcases h.hσ with rfl | rfl <;> simp only [UnitStep] <;> omega

theorem gam_close (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) :
    0 < (gam c p1 k σ Xl Xk Yk M nU nD nB).n →
      UnitStep ((gam c p1 k σ Xl Xk Yk M nU nD nB).f ((gam c p1 k σ Xl Xk Yk M nU nD nB).n - 1))
        ((gam c p1 k σ Xl Xk Yk M nU nD nB).f 0) := by
  intro _
  obtain ⟨-, -, -, -, a5, -, -, -, a9⟩ := h.arith
  unfold gam
  rw [cat4_f_last (by simp only [horiz_n]; omega), cat4_f_A (by simp only [vert_n]; omega)]
  simp only [horiz_n, horiz_f, vert_f]
  rcases h.hσ with rfl | rfl <;> simp only [UnitStep] <;> omega

theorem gam_inj (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).Inj := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hp := h.hp1k
  have hk := h.hk
  have hd := h.hdir
  have hXX : Xl ≠ Xk := by rcases h.hσ with rfl | rfl <;> omega
  refine cat4_inj (vert_inj _ _ _ (Or.inl rfl) _) ?_ (vert_inj _ _ _ (Or.inr rfl) _)
    (horiz_inj _ _ _ (by rcases h.hσ with rfl | rfl <;> simp) _) ?_ ?_ ?_ ?_ ?_ ?_
  · refine arc_inj _ _ _ (fun j hj1 hj2 => h.hadj _ (by omega)) ?_
    intro i i' _ h2 _ h4 e
    exact h.hinj i i' (by omega) (by omega) e
  · rintro ⟨x, y⟩ hA hB
    have a := memA hnU hA
    rcases memB h hB with ⟨i, h1, h2, e1, e2⟩ | ⟨i, h1, h2, e1, e2⟩
    · omega
    · by_cases hi : i = p1
      · subst hi
        have := h.hYl
        omega
      · have := h.hvl i (by omega) hi (by omega)
        omega
  · rintro ⟨x, y⟩ hA hC
    have := memA hnU hA
    have := memC hnD hC
    omega
  · rintro ⟨x, y⟩ hA hD
    have := memA hnU hA
    have := memD h hnB hD
    omega
  · rintro ⟨x, y⟩ hB hC
    have a := memC hnD hC
    rcases memB h hB with ⟨i, h1, h2, e1, e2⟩ | ⟨i, h1, h2, e1, e2⟩
    · omega
    · by_cases hi : i = k
      · subst hi
        have := h.hYk
        omega
      · have := h.hvk i (by omega) hi (by omega)
        omega
  · rintro ⟨x, y⟩ hB hD
    have a := memD h hnB hD
    rcases memB h hB with ⟨i, h1, h2, e1, e2⟩ | ⟨i, h1, h2, e1, e2⟩
    · have := h.hM i (by omega)
      omega
    · have := h.glue_low (i := i) (by omega)
      omega
  · rintro ⟨x, y⟩ hC hD
    have := memC hnD hC
    have := memD h hnB hD
    omega

theorem off_dbl (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) {i : ℕ}
    (hi1 : k + 1 ≤ i) (hi2 : i < len) : ¬ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem (dbl (c i)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hk := h.hk
  intro hq
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · have := memA hnU hq
    omega
  · rcases memB h hq with ⟨i', h1, h2, e1, e2⟩ | ⟨i', h1, h2, e1, e2⟩
    · have := h.hinj i i' hi2 (by omega) (pos_ext (by omega) (by omega))
      omega
    · have hn := h.hadj i' (by omega)
      rw [nbr_iff] at hn
      omega
  · have := memC hnD hq
    omega
  · have := memD h hnB hq
    omega

theorem off_mid (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) {i : ℕ}
    (hi1 : k + 1 ≤ i) (hi2 : i + 1 < len) :
    ¬ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem (midP (c i) (c (i + 1))) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hk := h.hk
  have hp := h.hp1k
  have hgl := h.glue_low hi2
  intro hq
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · have := memA hnU hq
    have := h.hvl i hi2 (by omega) (by omega)
    omega
  · rcases memB h hq with ⟨i', h1, h2, e1, e2⟩ | ⟨i', h1, h2, e1, e2⟩
    · have hn := h.hadj i hi2
      rw [nbr_iff] at hn
      omega
    · have e : midP (c i) (c (i + 1)) = midP (c i') (c (i' + 1)) := by
        simp only [midP, Prod.mk.injEq]
        exact ⟨e1, e2⟩
      rcases midP_inj (h.hadj i hi2) (h.hadj i' (by omega)) e with ⟨e3, -⟩ | ⟨-, e4⟩
      · have := h.hinj i i' (by omega) (by omega) e3
        omega
      · have := h.hinj (i + 1) i' hi2 (by omega) e4
        omega
  · have := memC hnD hq
    have := h.hvk i hi2 (by omega) (by omega)
    omega
  · have := memD h hnB hq
    omega

theorem off_col (h : UHyp c len p1 k σ Xl Yl Xk Yk M) (hnU : (nU : ℤ) = Yl - 2 * M + 1)
    (hnD : (nD : ℤ) = Yk - 2 * M + 1) (hnB : (nB : ℤ) = σ * (Xk - Xl) - 1) {X Yg : ℤ}
    (hXo : X % 2 = 1) (hX1 : min Xl Xk < X) (hX2 : X < max Xl Xk)
    (harc : ∀ i, p1 ≤ i → i ≤ k → c i 0 + c (i + 1) 0 = X → Yg ≤ c i 1 + c (i + 1) 1)
    {y : ℤ} (hy1 : 2 * M - 1 < y) (hy2 : y < Yg) :
    ¬ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem (X, y) := by
  intro hq
  rcases cat4_mem.1 hq with hq | hq | hq | hq
  · have := memA hnU hq
    omega
  · rcases memB h hq with ⟨i', h1, h2, e1, e2⟩ | ⟨i', h1, h2, e1, e2⟩
    · omega
    · have := harc i' h1 h2 e1.symm
      omega
  · have := memC hnD hq
    omega
  · have := memD h hnB hq
    omega

theorem gam_f_B (t : ℕ) (ht : t < 2 * (k - p1) + 1) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).f (nU + t) = dpt c (2 * p1 + 1 + t) :=
  cat4_f_B ht

theorem gam_f_C (t : ℕ) (ht : t < nD) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).f (nU + (2 * (k - p1) + 1) + t) =
      (Xk, Yk - 1 + -1 * (t : ℤ)) :=
  cat4_f_C ht

theorem gam_f_D (t : ℕ) :
    (gam c p1 k σ Xl Xk Yk M nU nD nB).f (nU + (2 * (k - p1) + 1) + nD + t) =
      (Xk - σ + -σ * (t : ℤ), 2 * M - 1) :=
  cat4_f_D t

/-- **Claim U core.** A glue `j ≥ k + 1` of the tail on a line `X` strictly between `Xl` and
`Xk` is not below the glues of `c[p1..k]` on `X`. -/
theorem coreU (h : UHyp c len p1 k σ Xl Yl Xk Yk M) {X Yg : ℤ} (hXo : X % 2 = 1)
    (hX1 : min Xl Xk < X) (hX2 : X < max Xl Xk)
    (harc : ∀ i, p1 ≤ i → i ≤ k → c i 0 + c (i + 1) 0 = X → Yg ≤ c i 1 + c (i + 1) 1)
    {j : ℕ} (hj : k + 1 ≤ j) (hjl : j + 1 < len) (hjX : c j 0 + c (j + 1) 0 = X) :
    Yg ≤ c j 1 + c (j + 1) 1 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h.arith
  have hk := h.hk
  have hp := h.hp1k
  have hd := h.hdir
  have hgl := h.glue_low hjl
  obtain ⟨nU, hnU⟩ : ∃ n : ℕ, (n : ℤ) = Yl - 2 * M + 1 :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨nD, hnD⟩ : ∃ n : ℕ, (n : ℤ) = Yk - 2 * M + 1 :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨nB, hnB⟩ : ∃ n : ℕ, (n : ℤ) = σ * (Xk - Xl) - 1 :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hb1 : 2 ≤ σ * (Xk - X) := by rcases h.hσ with rfl | rfl <;> omega
  have hb2 : σ * (Xk - X) < σ * (Xk - Xl) := by rcases h.hσ with rfl | rfl <;> omega
  obtain ⟨t0, ht0⟩ : ∃ t : ℕ, (t : ℤ) = σ * (Xk - X) - 2 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have ex0 : Xk - σ + -σ * (t0 : ℤ) = X + σ := by rcases h.hσ with rfl | rfl <;> omega
  have ex1 : Xk - σ + -σ * ((t0 + 1 : ℕ) : ℤ) = X := by
    rcases h.hσ with rfl | rfl <;> push_cast <;> omega
  -- the closed walk
  obtain ⟨w, hw⟩ : ∃ w : ClosedWalk,
      w = (gam c p1 k σ Xl Xk Yk M nU nD nB).close (gam_steps h hnU hnD)
        (gam_close h hnU hnB) := ⟨_, rfl⟩
  have hwl : w.length = nU + (2 * (k - p1) + 1) + nD + nB := by subst hw; rfl
  have hwv : ∀ i, i < nU + (2 * (k - p1) + 1) + nD + nB →
      w.vertex i = (gam c p1 k σ Xl Xk Yk M nU nD nB).f i := by
    intro i hi; subst hw; exact close_vertex hi
  have hwvis : ∀ q, w.Visits q ↔ (gam c p1 k σ Xl Xk Yk M nU nD nB).Mem q := by
    intro q; subst hw; exact close_visits (by rw [gam_n]; omega)
  have hws : w.IsSimple := by
    subst hw; exact close_isSimple (by rw [gam_n]; omega) (gam_inj h hnU hnD hnB)
  -- chain: the bottom point of the column `X` and the first tail cell are on the same side
  obtain ⟨nY, hnY⟩ : ∃ n : ℕ, (n : ℤ) = c j 1 + c (j + 1) 1 - (2 * M - 1 + 1) :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hcol := vp_vert w X (2 * M - 1 + 1) 1 (Or.inl rfl) nY (fun i hi => by
    rw [hwvis]
    exact off_col h hnU hnD hnB hXo hX1 hX2 harc (by omega) (by omega))
  have e1 : ((X, 2 * M - 1 + 1 + 1 * (nY : ℤ)) : Point) = midP (c j) (c (j + 1)) := by
    simp only [midP, Prod.mk.injEq]; omega
  rw [e1] at hcol
  have hstep := w.vertexParity_eq_of_unitStep (unitStep_dbl_midP (h.hadj j hjl)).1
    (by rw [hwvis]; exact off_dbl h hnU hnD hnB hj (by omega))
    (by rw [hwvis]; exact off_mid h hnU hnD hnB hj hjl)
  have halong := side_eq_along w (fun t => c (k + 1 + t)) (j - (k + 1))
    (fun t ht => by
      show Nbr (c (k + 1 + t)) (c (k + 1 + (t + 1)))
      rw [← Nat.add_assoc]; exact h.hadj _ (by omega))
    (fun t ht => by
      show ¬ w.Visits (dbl (c (k + 1 + t)))
      rw [hwvis]; exact off_dbl h hnU hnD hnB (by omega) (by omega))
    (fun t ht => by
      show ¬ w.Visits (midP (c (k + 1 + t)) (c (k + 1 + (t + 1))))
      rw [hwvis, ← Nat.add_assoc]; exact off_mid h hnU hnD hnB (by omega) (by omega))
  simp only [show k + 1 + (j - (k + 1)) = j by omega, Nat.add_zero] at halong
  have hm : dbl (c (k + 1)) = (Xk + σ, Yk) := by
    have := h.hgk
    simp only [dbl, Prod.mk.injEq]; omega
  rw [hm] at halong
  have chain : w.vertexParity (X, 2 * M - 1 + 1) = w.vertexParity (Xk + σ, Yk) := by
    rw [← hcol, ← hstep, halong]
  have hmoff : ¬ w.Visits (Xk + σ, Yk) := by
    rw [hwvis, ← hm]; exact off_dbl h hnU hnD hnB le_rfl hk
  have hXoff : ¬ w.Visits (X, 2 * M - 1 + 1) := by
    rw [hwvis]; exact off_col h hnU hnD hnB hXo hX1 hX2 harc (by omega) (by omega)
  -- the corner at `mid g_k`
  have hv0 : w.vertex (nU + (2 * (k - p1) - 1)) = (Xk - σ, Yk) := by
    rw [hwv _ (by omega), gam_f_B _ (by omega),
      dpt_of_even (show 2 * p1 + 1 + (2 * (k - p1) - 1) = 2 * k by omega)]
    simp only [dbl, Prod.mk.injEq]; omega
  have hv1 : w.vertex (nU + (2 * (k - p1) - 1) + 1) = (Xk, Yk) := by
    rw [hwv _ (by omega), show nU + (2 * (k - p1) - 1) + 1 = nU + 2 * (k - p1) by omega,
      gam_f_B _ (by omega), dpt_of_odd (show 2 * p1 + 1 + 2 * (k - p1) = 2 * k + 1 by omega)]
    have := h.hXk
    have := h.hYk
    simp only [midP, Prod.mk.injEq]; omega
  have hv2 : w.vertex (nU + (2 * (k - p1) - 1) + 1 + 1) = (Xk, Yk - 1) := by
    rw [hwv _ (by omega),
      show nU + (2 * (k - p1) - 1) + 1 + 1 = nU + (2 * (k - p1) + 1) + 0 by omega,
      gam_f_C _ (by omega)]
    simp
  have hmstep : UnitStep (w.vertex (nU + (2 * (k - p1) - 1) + 1)) (Xk + σ, Yk) := by
    rw [hv1]; exact unitStep_horiz _ _ _ h.hσ
  have T := side_of_turn w hws (i := nU + (2 * (k - p1) - 1)) (by rw [hwl]; omega) hmstep
    (by rw [hv0]; intro e; simp only [Prod.mk.injEq] at e; rcases h.hσ with rfl | rfl <;> omega)
    (by rw [hv2]; intro e; simp only [Prod.mk.injEq] at e; omega)
  have VPm := vertexParity_eq_leftCell w hmstep hmoff
  -- the bottom step below `X`
  have hvb : w.vertex (nU + (2 * (k - p1) + 1) + nD + t0) = (X + σ, 2 * M - 1) := by
    rw [hwv _ (by omega), gam_f_D, ex0]
  have hvb1 : w.vertex (nU + (2 * (k - p1) + 1) + nD + t0 + 1) = (X, 2 * M - 1) := by
    rw [hwv _ (by omega), show nU + (2 * (k - p1) + 1) + nD + t0 + 1 =
      nU + (2 * (k - p1) + 1) + nD + (t0 + 1) by omega, gam_f_D, ex1]
  have hray : ∀ j' ≤ w.length, (w.vertex j').1 = (w.vertex (nU + (2 * (k - p1) + 1) + nD + t0 + 1)).1 →
      (w.vertex (nU + (2 * (k - p1) + 1) + nD + t0 + 1)).2 ≤ (w.vertex j').2 := by
    intro j' hj' _
    rw [hvb1]
    exact gam_low h hnU hnD hnB _ ((hwvis _).1 ⟨j', hj', rfl⟩)
  have R := rightParity_eq w hws (i := nU + (2 * (k - p1) - 1) + 1)
    (j := nU + (2 * (k - p1) + 1) + nD + t0) (by rw [hwl]; omega) (by rw [hwl]; omega)
  rw [hv2, hv1, hv0] at T
  rw [hv2, hv1] at R
  rw [hv1] at VPm
  rcases h.hσ with rfl | rfl
  · -- σ = 1: the bottom step runs west, inside is on the right
    have sr := sr_west w hws (i := nU + (2 * (k - p1) + 1) + nD + t0) (by rw [hwl]; omega)
      (by rw [hvb, hvb1]; simp) hray
    rw [hvb, hvb1] at sr R
    have hc : rightCell (X + 1, 2 * M - 1) (X, 2 * M - 1) = (X, 2 * M - 1) := by
      have := rightCell_west (a := X + 1) (b := 2 * M - 1)
      simpa using this
    rw [hc] at sr R
    have corner := parity_eq_vertexParity_of_corner w hXoff (c := (X, 2 * M - 1)) (Or.inr rfl)
      (Or.inl (by show (2 * M - 1 : ℤ) = 2 * M - 1 + 1 - 1; ring))
    have hL : w.parity (leftCell (Xk, Yk) (Xk + 1, Yk)) = 1 := by
      rw [← VPm, ← chain, ← corner, sr.2]
    have hR : w.parity (rightCell (Xk, Yk) (Xk, Yk - 1)) = 1 := by rw [R, sr.2]
    have ht := T.1 (by rw [hL, hR])
    have e2 : ((Xk - 1, Yk) : Point) - (Xk, Yk) = (-1, 0) := by ext <;> simp
    have e3 : ((Xk, Yk - 1) : Point) - (Xk, Yk) = (0, -1) := by ext <;> simp
    have e4 : ((Xk + 1, Yk) : Point) - (Xk, Yk) = (1, 0) := by ext <;> simp
    rw [e2, e3, e4] at ht
    revert ht
    simp [tauP, rhoP]
  · -- σ = -1: the bottom step runs east, inside is on the left
    have sr := sr_east w hws (i := nU + (2 * (k - p1) + 1) + nD + t0) (by rw [hwl]; omega)
      (by rw [hvb, hvb1]; simp) hray
    rw [hvb, hvb1] at sr R
    have hc : leftCell (X + -1, 2 * M - 1) (X, 2 * M - 1) = (X + -1, 2 * M - 1) := by
      have := leftCell_east (a := X + -1) (b := 2 * M - 1)
      simpa using this
    rw [hc] at sr
    have corner := parity_eq_vertexParity_of_corner w hXoff (c := (X + -1, 2 * M - 1))
      (Or.inl (by show X + -1 = X - 1; ring))
      (Or.inl (by show (2 * M - 1 : ℤ) = 2 * M - 1 + 1 - 1; ring))
    have hL : w.parity (leftCell (Xk, Yk) (Xk + -1, Yk)) = 1 := by
      rw [← VPm, ← chain, ← corner, sr.2]
    have e2 : ((Xk - -1, Yk) : Point) - (Xk, Yk) = (1, 0) := by ext <;> simp
    have e3 : ((Xk, Yk - 1) : Point) - (Xk, Yk) = (0, -1) := by ext <;> simp
    have e4 : ((Xk + -1, Yk) : Point) - (Xk, Yk) = (-1, 0) := by ext <;> simp
    rw [e2, e3, e4] at T
    have heq := T.2 (by simp [tauP, rhoP])
    rw [hL, R, sr.1] at heq
    exact absurd heq (by decide)

section List

variable {Label : Type*} [DecidableEq Label]

omit [DecidableEq Label] in
theorem tl_take_append_le (P Q : List (PTile Label)) {k j : ℕ} (hk : k < P.length) (hj : j ≤ k) :
    tl (P.take (k + 1) ++ Q) j = tl P j := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp only [List.length_take]; omega),
    List.getElem?_take_of_lt (by omega)]

omit [DecidableEq Label] in
theorem tl_take_append_gt (P Q : List (PTile Label)) {k j : ℕ} (hk : k < P.length) (hj : k < j) :
    tl (P.take (k + 1) ++ Q) j = tl Q (j - (k + 1)) := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp only [List.length_take]; omega)]
  congr 2
  simp only [List.length_take]
  omega

omit [DecidableEq Label] in
theorem tl_dropLast_zero {D : List (PTile Label)} (hD : 2 ≤ D.length) :
    tl D.dropLast 0 = tl D 0 := by
  unfold tl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.dropLast_eq_take,
    List.getElem?_take_of_lt (by omega)]

/-- **Claim U** (ANSWER-d7 §3) for one line `X`, list form. -/
theorem claimU_proof {S : System 2 Label} {P D : List (PTile Label)} {k p1 g : ℕ} {x2 X : ℤ}
    (hE : IsPath S (P.take (k + 1) ++ D.dropLast)) (hD2 : 2 ≤ D.length)
    (hk : k + 1 < P.length) (hD0 : (tl D 0).1 = ps P (k + 1)) (hp1k : p1 < k)
    (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn (P.take (k + 1) ++ D.dropLast) x2 p1)
    (hvisk : Visible (P.take (k + 1) ++ D.dropLast) k)
    (hdirk : ps P (k + 1) 0 - ps P k 0 = ps P (p1 + 1) 0 - ps P p1 0)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2))
    (hXo : X % 2 = 1) (hX1 : min x2 (mid2 P k 0) < X) (hX2 : X < max x2 (mid2 P k 0))
    (hg : VisibleGlueOn P X g) (hgk : g < k) :
    VisibleGlueOn (P.take (k + 1) ++ D.dropLast) X g := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = P.take (k + 1) ++ D.dropLast := ⟨_, rfl⟩
  rw [← hEdef] at hE hl hvisk ⊢
  have hlen : E.length = k + 1 + (D.length - 1) := by
    subst hEdef; simp only [List.length_append, List.length_take, List.length_dropLast]; omega
  have hpsl : ∀ i, i ≤ k → ps E i = ps P i := fun i hi => by
    subst hEdef; unfold ps; rw [tl_take_append_le P _ (by omega) hi]
  have hpsk : ps E (k + 1) = ps P (k + 1) := by
    subst hEdef; unfold ps
    rw [tl_take_append_gt P _ (by omega) (by omega), Nat.sub_self, tl_dropLast_zero hD2, hD0]
    rfl
  have hXk : mid2 P k 0 = ps E k 0 + ps E (k + 1) 0 := by
    show ps P k 0 + ps P (k + 1) 0 = _
    rw [hpsl k le_rfl, hpsk]
  rw [hXk] at hX1 hX2 hbeyond
  rw [← hpsl (p1 + 1) (by omega), ← hpsl p1 (by omega)] at hbeyond hdirk
  rw [← hpsl k le_rfl, ← hpsk] at hdirk
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ps E (p1 + 1) 0 - ps E p1 0 := ⟨_, rfl⟩
  rw [← hσ] at hbeyond hdirk
  obtain ⟨M, hM⟩ := exists_lower_bound (fun i => ps E i 1) E.length
  have n1 := nbr_of_isPath hE (i := p1) (by omega)
  rw [nbr_iff] at n1
  have hXl : ps E p1 0 + ps E (p1 + 1) 0 = x2 := hl.2.1
  have hU : UHyp (ps E) E.length p1 k σ x2 (ps E p1 1 + ps E (p1 + 1) 1)
      (ps E k 0 + ps E (k + 1) 0) (ps E k 1 + ps E (k + 1) 1) M :=
    { hσ := by omega
      hadj := fun i hi => nbr_of_isPath hE hi
      hinj := hE.2
      hp1k := hp1k
      hk := by omega
      hg1 := ⟨by omega, by omega⟩
      hgk := ⟨by omega, hvisk.2.1⟩
      hXl := hXl
      hYl := rfl
      hXk := rfl
      hYk := rfl
      hdir := hbeyond
      hvl := fun i hi hne hx => not_lt.1 (hl.2.2 i hi hne hx)
      hvk := fun i hi hne hx => by
        have := hvisk.2.2 i hi hne
        change ¬ (ps E i 0 + ps E (i + 1) 0 = ps E k 0 + ps E (k + 1) 0 ∧
          ps E i 1 + ps E (i + 1) 1 ≤ ps E k 1 + ps E (k + 1) 1) at this
        omega
      hM := hM }
  have harc : ∀ i, p1 ≤ i → i ≤ k → ps E i 0 + ps E (i + 1) 0 = X →
      mid2 P g 1 ≤ ps E i 1 + ps E (i + 1) 1 := by
    intro i hi1 hi2 hix
    by_cases hik : i = k
    · subst hik; omega
    · rw [hpsl i (by omega), hpsl (i + 1) (by omega)] at hix ⊢
      by_cases hig : i = g
      · subst hig; exact le_rfl
      · exact not_lt.1 (hg.2.2 i (show i + 1 < P.length by omega) hig hix)
  refine ⟨show g + 1 < E.length by omega, ?_, ?_⟩
  · show ps E g 0 + ps E (g + 1) 0 = X
    rw [hpsl g (by omega), hpsl (g + 1) (by omega)]
    exact hg.2.1
  · intro j hj hne hjx
    change ps E j 0 + ps E (j + 1) 0 = X at hjx
    change ¬ (ps E j 1 + ps E (j + 1) 1 < ps E g 1 + ps E (g + 1) 1)
    rw [hpsl g (by omega), hpsl (g + 1) (by omega)]
    rcases Nat.lt_or_ge j k with hjk | hjk
    · rw [hpsl j (by omega), hpsl (j + 1) (by omega)] at hjx ⊢
      exact hg.2.2 j (show j + 1 < P.length by omega) hne hjx
    · rcases Nat.eq_or_lt_of_le hjk with rfl | hjk
      · omega
      · have := coreU hU hXo hX1 hX2 harc (j := j) (by omega) hj hjx
        exact not_lt.2 this

end List

section Profile

variable {Label : Type*} [DecidableEq Label]

end Profile

end MW17.ClaimU

end

section
universe u
open MW17 MW17.ClaimU Tile Tile.ATAM MW17 in
theorem solution :
    ∀ {Label : Type u} [DecidableEq Label] {S : System 2 Label} {P D : List (PTile Label)} {k p1 g : ℕ} {x2 X : ℤ}
    (hE : IsPath S (P.take (k + 1) ++ D.dropLast)) (hD2 : 2 ≤ D.length)
    (hk : k + 1 < P.length) (hD0 : (tl D 0).1 = ps P (k + 1)) (hp1k : p1 < k)
    (hx2 : x2 % 2 = 1) (hl : VisibleGlueOn (P.take (k + 1) ++ D.dropLast) x2 p1)
    (hvisk : Visible (P.take (k + 1) ++ D.dropLast) k)
    (hdirk : ps P (k + 1) 0 - ps P k 0 = ps P (p1 + 1) 0 - ps P p1 0)
    (hbeyond : 0 < (ps P (p1 + 1) 0 - ps P p1 0) * (mid2 P k 0 - x2))
    (hXo : X % 2 = 1) (hX1 : min x2 (mid2 P k 0) < X) (hX2 : X < max x2 (mid2 P k 0))
    (hg : VisibleGlueOn P X g) (hgk : g < k),
    VisibleGlueOn (P.take (k + 1) ++ D.dropLast) X g :=
  @MW17.ClaimU.claimU_proof
end

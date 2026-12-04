-- Prove2me | Definitions.hex_c3.hex_0a.Def_RectangleTilingsBarCocycle
-- name    : RectangleTilingsBarCocycle
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:05:56.452314+00:00
-- url     : https://prove2.me/theorems/c30acf22-2dbc-5a6f-b776-c6b999fab4c7
-- title:
--   RectangleTilingsBarCocycle

import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {d : ℕ} {P : Finset (Box d)}

/-- A positive coordinate step in the integer lattice. -/
def unitSite (i : Fin d) : Site d := fun j => if j = i then 1 else 0

/-- The natural-number offset recorded by one coordinate of a label. -/
def offsetCoordinate (l : TileLabel P) (i : Fin d) : ℕ := (l.offset i).val

theorem offsetCoordinate_lt (l : TileLabel P) (i : Fin d) :
    offsetCoordinate l i < (l.tile.val i : ℕ) := (l.offset i).isLt

def incrementOffset (l : TileLabel P) (i : Fin d)
    (hi : offsetCoordinate l i + 1 < (l.tile.val i : ℕ)) : Offset l.tile.val :=
  fun j => if _h : j = i then
    ⟨(l.offset j).val + 1, by subst j; exact hi⟩
  else l.offset j

def decrementOffset (l : TileLabel P) (i : Fin d)
    (_hi : 0 < offsetCoordinate l i) : Offset l.tile.val :=
  fun j => if _h : j = i then
    ⟨(l.offset j).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (l.offset j).isLt⟩
  else l.offset j

theorem offsetVector_incrementOffset (l : TileLabel P) (i : Fin d)
    (hi : offsetCoordinate l i + 1 < (l.tile.val i : ℕ)) :
    offsetVector (incrementOffset l i hi) = offsetVector l.offset + unitSite i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [offsetVector, incrementOffset, unitSite]
  · simp [offsetVector, incrementOffset, unitSite, h]

theorem offsetVector_decrementOffset (l : TileLabel P) (i : Fin d)
    (hi : 0 < offsetCoordinate l i) :
    offsetVector (decrementOffset l i hi) = offsetVector l.offset - unitSite i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [offsetVector, decrementOffset, unitSite]
    have hpos : 0 < (l.offset i).val := hi
    omega
  · simp [offsetVector, decrementOffset, unitSite, h]

/-- Inside a tile, stepping in one coordinate increments precisely that offset. -/
theorem IsTiling.label_add_unitSite {x : Site d → TileLabel P} (hx : IsTiling x)
    (u : Site d) (i : Fin d)
    (hi : offsetCoordinate (x u) i + 1 < ((x u).tile.val i : ℕ)) :
    x (u + unitSite i) = ⟨(x u).tile, incrementOffset (x u) i hi⟩ := by
  have h := hx u (incrementOffset (x u) i hi)
  rw [offsetVector_incrementOffset] at h
  have heq : u - offsetVector (x u).offset + (offsetVector (x u).offset + unitSite i) =
      u + unitSite i := by abel
  rwa [heq] at h

/-- A positive offset determines the label of the predecessor cell. -/
theorem IsTiling.label_sub_unitSite {x : Site d → TileLabel P} (hx : IsTiling x)
    (u : Site d) (i : Fin d) (hi : 0 < offsetCoordinate (x u) i) :
    x (u - unitSite i) = ⟨(x u).tile, decrementOffset (x u) i hi⟩ := by
  have h := hx u (decrementOffset (x u) i hi)
  rw [offsetVector_decrementOffset] at h
  have heq : u - offsetVector (x u).offset + (offsetVector (x u).offset - unitSite i) =
      u - unitSite i := by abel
  rwa [heq] at h

theorem IsTiling.offset_add_unitSite_of_inside {x : Site d → TileLabel P} (hx : IsTiling x)
    (u : Site d) (i : Fin d)
    (hi : offsetCoordinate (x u) i + 1 < ((x u).tile.val i : ℕ)) :
    offsetCoordinate (x (u + unitSite i)) i = offsetCoordinate (x u) i + 1 := by
  have h := congrArg (fun l : TileLabel P => offsetCoordinate l i) (hx.label_add_unitSite u i hi)
  simpa only [offsetCoordinate, incrementOffset, dif_pos rfl] using h

theorem IsTiling.offset_sub_unitSite {x : Site d → TileLabel P} (hx : IsTiling x)
    (u : Site d) (i : Fin d) (hi : 0 < offsetCoordinate (x u) i) :
    offsetCoordinate (x (u - unitSite i)) i + 1 = offsetCoordinate (x u) i := by
  have h := congrArg (fun l : TileLabel P => offsetCoordinate l i) (hx.label_sub_unitSite u i hi)
  simp [offsetCoordinate, decrementOffset] at h
  change 0 < ((x u).offset i).val at hi
  change ((x (u - unitSite i)).offset i).val + 1 = ((x u).offset i).val
  omega

/-- On leaving the terminal side of a tile, the next cell's offset resets to
zero. Otherwise its predecessor would force the same tile past that side. -/
theorem IsTiling.offset_add_unitSite_of_terminal {x : Site d → TileLabel P}
    (hx : IsTiling x) (u : Site d) (i : Fin d)
    (hi : offsetCoordinate (x u) i + 1 = ((x u).tile.val i : ℕ)) :
    offsetCoordinate (x (u + unitSite i)) i = 0 := by
  by_contra hne
  have hpos : 0 < offsetCoordinate (x (u + unitSite i)) i := Nat.pos_of_ne_zero hne
  have hlabel := hx.label_sub_unitSite (u + unitSite i) i hpos
  have hoff := hx.offset_sub_unitSite (u + unitSite i) i hpos
  have hback : u + unitSite i - unitSite i = u := by abel
  rw [hback] at hlabel hoff
  have htile' := congrArg (fun l : TileLabel P => l.tile) hlabel
  have htile : (x u).tile = (x (u + unitSite i)).tile := htile'
  have hlength := congrArg (fun R : ↥P => (R.val i : ℕ)) htile
  change ((x u).tile.val i : ℕ) = ((x (u + unitSite i)).tile.val i : ℕ) at hlength
  have hlt := offsetCoordinate_lt (x (u + unitSite i)) i
  omega

namespace BarCocycle

abbrev palette (p q : ℕ+) : Finset (Box 2) :=
  {axisBar (0 : Fin 2) p, axisBar (1 : Fin 2) q}

theorem offset_zero_of_unit_side {R : Finset (Box d)} (l : TileLabel R) (i : Fin d)
    (h : l.tile.val i = 1) : offsetCoordinate l i = 0 := by
  have hlt := offsetCoordinate_lt l i
  rw [h] at hlt
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)

theorem horizontal_offsets {p q : ℕ+} (l : TileLabel (palette p q))
    (hl : l.tile.val = axisBar (0 : Fin 2) p) :
    offsetCoordinate l 0 < (p : ℕ) ∧ offsetCoordinate l 1 = 0 := by
  constructor
  · simpa only [hl, axisBar_same] using offsetCoordinate_lt l 0
  · apply offset_zero_of_unit_side
    simp [hl, axisBar]

theorem vertical_offsets {p q : ℕ+} (l : TileLabel (palette p q))
    (hl : l.tile.val = axisBar (1 : Fin 2) q) :
    offsetCoordinate l 0 = 0 ∧ offsetCoordinate l 1 < (q : ℕ) := by
  constructor
  · apply offset_zero_of_unit_side
    simp [hl, axisBar]
  · simpa only [hl, axisBar_same] using offsetCoordinate_lt l 1

theorem horizontal_transitions {p q : ℕ+} {x : Site 2 → TileLabel (palette p q)}
    (hx : IsTiling x) (u : Site 2)
    (hl : (x u).tile.val = axisBar (0 : Fin 2) p) :
    offsetCoordinate (x u) 1 = 0 ∧
      offsetCoordinate (x (u + unitSite (1 : Fin 2))) 1 = 0 ∧
      (offsetCoordinate (x (u + unitSite (0 : Fin 2))) 0 = offsetCoordinate (x u) 0 + 1 ∨
        (offsetCoordinate (x (u + unitSite (0 : Fin 2))) 0 = 0 ∧
          offsetCoordinate (x u) 0 + 1 = (p : ℕ))) := by
  have ho := horizontal_offsets (x u) hl
  refine ⟨ho.2, ?_, ?_⟩
  · apply hx.offset_add_unitSite_of_terminal
    simp [ho.2, hl, axisBar]
  · by_cases hlt : offsetCoordinate (x u) 0 + 1 < (p : ℕ)
    · left
      apply hx.offset_add_unitSite_of_inside
      simpa [hl, axisBar] using hlt
    · right
      have heq : offsetCoordinate (x u) 0 + 1 = (p : ℕ) := by omega
      refine ⟨hx.offset_add_unitSite_of_terminal u 0 ?_, heq⟩
      simpa [hl, axisBar] using heq

theorem vertical_transitions {p q : ℕ+} {x : Site 2 → TileLabel (palette p q)}
    (hx : IsTiling x) (u : Site 2)
    (hl : (x u).tile.val = axisBar (1 : Fin 2) q) :
    offsetCoordinate (x u) 0 = 0 ∧
      offsetCoordinate (x (u + unitSite (0 : Fin 2))) 0 = 0 ∧
      (offsetCoordinate (x (u + unitSite (1 : Fin 2))) 1 = offsetCoordinate (x u) 1 + 1 ∨
        (offsetCoordinate (x (u + unitSite (1 : Fin 2))) 1 = 0 ∧
          offsetCoordinate (x u) 1 + 1 = (q : ℕ))) := by
  have ho := vertical_offsets (x u) hl
  refine ⟨ho.1, ?_, ?_⟩
  · apply hx.offset_add_unitSite_of_terminal
    simp [ho.1, hl, axisBar]
  · by_cases hlt : offsetCoordinate (x u) 1 + 1 < (q : ℕ)
    · left
      apply hx.offset_add_unitSite_of_inside
      simpa [hl, axisBar] using hlt
    · right
      have heq : offsetCoordinate (x u) 1 + 1 = (q : ℕ) := by omega
      refine ⟨hx.offset_add_unitSite_of_terminal u 1 ?_, heq⟩
      simpa [hl, axisBar] using heq

section GroupEdges

variable {G : Type*} [Group G]

/-- The eastward edge, detouring around a vertical bar when needed. -/
def horizontalEdge {p q : ℕ+} (h v : G) (x : Site 2 → TileLabel (palette p q))
    (u : Site 2) : G :=
  (v ^ offsetCoordinate (x u) 1)⁻¹ * h * v ^ offsetCoordinate (x u) 1

/-- The northward edge, detouring around a horizontal bar when needed. -/
def verticalEdge {p q : ℕ+} (h v : G) (x : Site 2 → TileLabel (palette p q))
    (u : Site 2) : G :=
  (h ^ offsetCoordinate (x u) 0)⁻¹ * v * h ^ offsetCoordinate (x u) 0

/-- At a terminal side, the inverse of the last power is the next generator. -/
theorem inverse_pow_of_torsion_wrap (h : G) {a n : ℕ}
    (hpow : h ^ n = 1) (hwrap : a + 1 = n) : (h ^ a)⁻¹ = h := by
  have heq : h ^ a * h = 1 := by rw [← pow_succ, hwrap, hpow]
  calc
    (h ^ a)⁻¹ = (h ^ a)⁻¹ * 1 := (mul_one _).symm
    _ = (h ^ a)⁻¹ * (h ^ a * h) := by rw [heq]
    _ = h := by group

/-- The conjugation formula continues through both an ordinary step and
the torsion wrap from the last offset back to zero. -/
theorem conjugate_step (h v : G) {n a b : ℕ} (hpow : h ^ n = 1)
    (hstep : b = a + 1 ∨ (b = 0 ∧ a + 1 = n)) :
    h * (h ^ b)⁻¹ * v * h ^ b = (h ^ a)⁻¹ * v * h ^ a * h := by
  rcases hstep with rfl | ⟨rfl, hwrap⟩
  · rw [pow_succ, mul_inv_rev]
    group
  · have heq : h ^ a * h = 1 := by rw [← pow_succ, hwrap, hpow]
    have hinv := inverse_pow_of_torsion_wrap h hpow hwrap
    calc
      h * (h ^ 0)⁻¹ * v * h ^ 0 = h * v := by simp
      _ = (h ^ a)⁻¹ * v := by rw [hinv]
      _ = (h ^ a)⁻¹ * v * (h ^ a * h) := by rw [heq, mul_one]
      _ = (h ^ a)⁻¹ * v * h ^ a * h := by group

/-- The two directed paths around every unit square have the same group
product. The only group relations needed are the two bar-length torsion
relations; no freeness or normal-form assumption is imposed on the group. -/
theorem square_flat {p q : ℕ+} (h v : G)
    (hp : h ^ (p : ℕ) = 1) (hq : v ^ (q : ℕ) = 1)
    {x : Site 2 → TileLabel (palette p q)} (hx : IsTiling x) (u : Site 2) :
    horizontalEdge h v x u * verticalEdge h v x (u + unitSite (0 : Fin 2)) =
      verticalEdge h v x u * horizontalEdge h v x (u + unitSite (1 : Fin 2)) := by
  have htile : (x u).tile.val = axisBar (0 : Fin 2) p ∨
      (x u).tile.val = axisBar (1 : Fin 2) q := by
    simpa only [palette, Finset.mem_insert, Finset.mem_singleton] using (x u).tile.property
  rcases htile with hhorizontal | hvertical
  · obtain ⟨hb, hbU, hstep⟩ := horizontal_transitions hx u hhorizontal
    simpa only [horizontalEdge, verticalEdge, hb, hbU, pow_zero, inv_one,
      one_mul, mul_one, mul_assoc] using conjugate_step h v hp hstep
  · obtain ⟨ha, haR, hstep⟩ := vertical_transitions hx u hvertical
    simpa only [horizontalEdge, verticalEdge, ha, haR, pow_zero, inv_one,
      one_mul, mul_one, mul_assoc] using (conjugate_step v h hq hstep).symm

end GroupEdges

end BarCocycle
end ContinuousRectangleTilings



-- Prove2me | Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
-- name    : RectangleTilingsGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:30.189669+00:00
-- url     : https://prove2.me/theorems/bbb01663-6e35-5ba0-9fd8-9d5b5cdaadd7
-- title:
--   RectangleTilingsGeometry

import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {d : ℕ} {palette : Finset (Box d)}

/-- An oriented palette box together with its lower lattice corner. -/
structure AnchoredBox (palette : Finset (Box d)) where
  tile : ↥palette
  anchor : Site d

namespace AnchoredBox

/-- The lattice cells of an anchored box, with no rotations permitted. -/
def cells (B : AnchoredBox palette) : Set (Site d) :=
  Set.range (fun o : Offset B.tile.val => B.anchor + offsetVector o)

theorem mem_cells_iff (B : AnchoredBox palette) (z : Site d) :
    z ∈ B.cells ↔ ∃ o : Offset B.tile.val, B.anchor + offsetVector o = z :=
  Iff.rfl

/-- Offset coordinates describe exactly the usual half-open integer box. -/
theorem mem_cells_iff_bounds (B : AnchoredBox palette) (z : Site d) :
    z ∈ B.cells ↔ ∀ i, B.anchor i ≤ z i ∧
      z i < B.anchor i + ((B.tile.val i : ℕ) : ℤ) := by
  constructor
  · rintro ⟨o, rfl⟩ i
    change B.anchor i ≤ B.anchor i + ((o i).val : ℤ) ∧
      B.anchor i + ((o i).val : ℤ) < B.anchor i + ((B.tile.val i : ℕ) : ℤ)
    have hlo : (0 : ℤ) ≤ (o i).val := by exact_mod_cast (Nat.zero_le (o i).val)
    have hhi : ((o i).val : ℤ) < (B.tile.val i : ℕ) := by exact_mod_cast (o i).isLt
    constructor <;> omega
  · intro hz
    have hnonneg (i : Fin d) : 0 ≤ z i - B.anchor i := sub_nonneg.mpr (hz i).1
    let o : Offset B.tile.val := fun i =>
      ⟨(z i - B.anchor i).toNat, by
        have hc : ((z i - B.anchor i).toNat : ℤ) = z i - B.anchor i :=
          Int.toNat_of_nonneg (hnonneg i)
        have hh := (hz i).2
        omega⟩
    refine ⟨o, ?_⟩
    funext i
    change B.anchor i + ((z i - B.anchor i).toNat : ℤ) = z i
    rw [Int.toNat_of_nonneg (hnonneg i)]
    abel



end AnchoredBox































end ContinuousRectangleTilings



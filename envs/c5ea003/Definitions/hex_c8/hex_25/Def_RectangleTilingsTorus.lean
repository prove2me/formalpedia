-- Prove2me | Definitions.hex_c8.hex_25.Def_RectangleTilingsTorus
-- name    : RectangleTilingsTorus
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:04:55.976211+00:00
-- url     : https://prove2.me/theorems/c82506d9-412e-5cca-9b06-8fe39eb4e508
-- title:
--   RectangleTilingsTorus

import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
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

variable {d m : ℕ} {palette : Finset (Box d)}

/-- The finite periodic lattice of common period `m` in each direction. -/
abbrev TorusSite (d m : ℕ) := Fin d → ZMod m

/-- Reduce a tile offset modulo the torus period, coordinate by coordinate. -/
def torusOffsetVector {R : Box d} (o : Offset R) : TorusSite d m :=
  fun i => ((o i).val : ZMod m)

/-- The literal type-and-offset consistency rule on the finite torus. -/
def IsTorusTiling (x : TorusSite d m → TileLabel palette) : Prop :=
  ∀ (u : TorusSite d m) (v : Offset (x u).tile.val),
    x (u - torusOffsetVector (x u).offset + torusOffsetVector v) = ⟨(x u).tile, v⟩

/-- An oriented palette box with a lower corner in the periodic lattice. -/
structure TorusAnchoredBox (palette : Finset (Box d)) (m : ℕ) where
  tile : ↥palette
  anchor : TorusSite d m

namespace TorusAnchoredBox



end TorusAnchoredBox

/-- Read the type and torus anchor of the tile at a site. -/
def torusTileAt (x : TorusSite d m → TileLabel palette) (u : TorusSite d m) :
    TorusAnchoredBox palette m :=
  ⟨(x u).tile, u - torusOffsetVector (x u).offset⟩

/-- Only generated anchored boxes are counted as tiles. -/
abbrev TorusTileIndex (x : TorusSite d m → TileLabel palette) :=
  ↥(Set.range (torusTileAt x))

def torusTileShape (x : TorusSite d m → TileLabel palette) (t : TorusTileIndex x) :
    ↥palette := t.val.tile

instance torusTileIndexFinite [NeZero m] (x : TorusSite d m → TileLabel palette) :
    Finite (TorusTileIndex x) :=
  (Set.finite_range (torusTileAt x)).to_subtype

noncomputable instance torusTileIndexFintype [NeZero m]
    (x : TorusSite d m → TileLabel palette) : Fintype (TorusTileIndex x) :=
  Fintype.ofFinite _

theorem IsTorusTiling.label_at_offset {x : TorusSite d m → TileLabel palette}
    (hx : IsTorusTiling x) (u : TorusSite d m) (v : Offset (x u).tile.val) :
    x ((torusTileAt x u).anchor + torusOffsetVector v) = ⟨(x u).tile, v⟩ :=
  hx u v

theorem IsTorusTiling.tileAt_offset {x : TorusSite d m → TileLabel palette}
    (hx : IsTorusTiling x) (u : TorusSite d m) (v : Offset (x u).tile.val) :
    torusTileAt x ((torusTileAt x u).anchor + torusOffsetVector v) = torusTileAt x u := by
  unfold torusTileAt
  rw [hx u v]
  congr 1
  change u - torusOffsetVector (x u).offset + torusOffsetVector v - torusOffsetVector v =
    u - torusOffsetVector (x u).offset
  abel

private theorem offset_heq_of_label_eq {a b : TileLabel palette} (h : a = b) :
    HEq a.offset b.offset := by
  cases h
  rfl

/-- Every torus site corresponds to one generated tile and one original
integer offset in that tile. No period-versus-side bound is required:
the label consistency rule itself forbids distinct offsets from colliding. -/
def IsTorusTiling.partitionEquiv {x : TorusSite d m → TileLabel palette}
    (hx : IsTorusTiling x) :
    TorusSite d m ≃ Σ t : TorusTileIndex x, Offset (torusTileShape x t).val where
  toFun u := ⟨⟨torusTileAt x u, Set.mem_range_self u⟩, (x u).offset⟩
  invFun p := p.1.val.anchor + torusOffsetVector p.2
  left_inv u := by
    change u - torusOffsetVector (x u).offset + torusOffsetVector (x u).offset = u
    abel
  right_inv p := by
    obtain ⟨⟨B, hB⟩, v⟩ := p
    obtain ⟨u, rfl⟩ := hB
    apply Sigma.ext
    · apply Subtype.ext
      exact hx.tileAt_offset u v
    · exact offset_heq_of_label_eq (hx.label_at_offset u v)





/-- The quotient homomorphism from the infinite lattice to a periodic one. -/
def torusQuotient (d m : ℕ) : Site d →+ TorusSite d m where
  toFun u := fun i => (u i : ZMod m)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

@[simp] theorem torusQuotient_offsetVector {R : Box d} (o : Offset R) :
    torusQuotient d m (offsetVector o) = torusOffsetVector o := by
  ext i
  simp only [torusQuotient, AddMonoidHom.coe_mk, ZeroHom.coe_mk, offsetVector,
    torusOffsetVector, Int.cast_natCast]



end ContinuousRectangleTilings



-- Prove2me | Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
-- name    : RectangleTilingsRegulatedMarkers
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:09.060486+00:00
-- url     : https://prove2.me/theorems/f9675ca9-7638-5d27-872f-c39a99c301cc
-- title:
--   RectangleTilingsRegulatedMarkers

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Definitions.hex_17.hex_76.Def_RectangleTilingsRegulatedCover
import Definitions.hex_8e.hex_5d.Def_RectangleTilingsColoredMarkers
import Definitions.hex_85.hex_af.Def_RectangleTilingsAdjustedCover
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers

set_option autoImplicit false

namespace ContinuousRectangleTilings

noncomputable def markerCode {d n : ℕ} (M : Set (FreeBinaryShift d))
    (c : FreeBinaryShift d → Site d → Fin n) (x : FreeBinaryShift d) (u : Site d) :
    Option ℕ :=
  if markerConfiguration M x u then some (c x u).val else none








/-- The same finite adjustment parameters can be used on all configurations. -/
structure RegulatedFaceFamily (d nearFactor gap : ℕ) where
  scale : ℕ
  scale_pos : 0 < scale
  room : ℕ
  radius : ℕ
  colors : ℕ
  packing : ℕ
  code : FreeBinaryShift d → Site d → Option ℕ
  code_isClopen : ∀ u k, IsClopen {x | code x u = k}
  code_equivariant : ∀ g x, code (shiftFree g x) = shift g (code x)
  ready (x : FreeBinaryShift d) : FaceAdjustment.Ready
    ⟨code x, scale, radius, room, gap⟩ colors packing
  distance_le : 6 * (scale + room) + nearFactor * scale ≤ radius
  gap_lt_width : gap < 2 * scale + 1
  width_le : 2 * scale + 1 + 2 * room ≤ 3 * scale

namespace RegulatedFaceFamily

variable {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)

def adjustment (x : FreeBinaryShift d) : FaceAdjustment d :=
  ⟨F.code x, F.scale, F.radius, F.room, gap⟩

noncomputable def cover (x : FreeBinaryShift d) : BoundedMarkerBoxCover d :=
  (F.ready x).cover

theorem adjustment_equivariant (g : Site d) (x : FreeBinaryShift d) :
    F.adjustment (shiftFree g x) = (F.adjustment x).translated g := by
  unfold adjustment
  rw [F.code_equivariant]
  rfl

end RegulatedFaceFamily




end ContinuousRectangleTilings



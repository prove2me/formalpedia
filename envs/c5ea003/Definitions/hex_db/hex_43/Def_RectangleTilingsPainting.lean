-- Prove2me | Definitions.hex_db.hex_43.Def_RectangleTilingsPainting
-- name    : RectangleTilingsPainting
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:34:17.668701+00:00
-- url     : https://prove2.me/theorems/db432979-acb2-525f-ae9a-e3241d3d7319
-- title:
--   RectangleTilingsPainting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_45.hex_7c.Def_RectangleTilingsFaceLevels
import Definitions.hex_4c.hex_34.Def_RectangleTilingsAdic
import Definitions.hex_02.hex_3d.Def_RectangleTilingsPaintOwnership
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_07.hex_ca.Def_RectangleTilingsStrongIrreducibility
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers

set_option autoImplicit false

namespace ContinuousRectangleTilings







noncomputable def paintNeighbors (d R : ℕ) : Finset (Site d) :=
  (latticeCube d (2 * R)).erase 0

noncomputable def paintColorCount (d R : ℕ) : ℕ := (paintNeighbors d R).card + 1

noncomputable def paintInputs (d R : ℕ) : Set (Site d → Fin (paintColorCount d R)) :=
  properDisplacementColorings (paintNeighbors d R) (paintColorCount d R)









/-- At a site owned by the marker s, use the translate of the seed by s. -/
noncomputable def paintedConfiguration {d : ℕ} (R : ℕ) (h : Site d → Bool)
    (c : Site d → Fin (paintColorCount d R)) (u : Site d) : Bool :=
  h (u - paintOwner R (paintColorCount d R) (fun v => (c v).val) u)





noncomputable def paintingStage {d : ℕ} (h : Site d → Bool) (R : ℕ) :
    Set (Site d → Bool) := paintedConfiguration R h '' paintInputs d R











end ContinuousRectangleTilings



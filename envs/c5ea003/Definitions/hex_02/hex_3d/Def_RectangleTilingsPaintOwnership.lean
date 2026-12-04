-- Prove2me | Definitions.hex_02.hex_3d.Def_RectangleTilingsPaintOwnership
-- name    : RectangleTilingsPaintOwnership
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:26:54.751299+00:00
-- url     : https://prove2.me/theorems/023d5928-c764-538b-843d-36da2af97f9b
-- title:
--   RectangleTilingsPaintOwnership

import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_07.hex_ca.Def_RectangleTilingsStrongIrreducibility
import Definitions.hex_7d.hex_5e.Def_RectangleTilingsGreedyMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers

set_option autoImplicit false

namespace ContinuousRectangleTilings



/-- Give a site to a covering marker of least color. -/
def PaintOwns {d : ℕ} (R n : ℕ) (c : Site d → ℕ) (u s : Site d) : Prop :=
  s ∈ greedyMarkerStage R c n ∧ CoordinateDistLE R s u ∧
    ∀ t ∈ greedyMarkerStage R c n, CoordinateDistLE R t u → c s ≤ c t



 noncomputable def chooseUniqueMarker {d : ℕ} (P : Site d → Prop) (u : Site d) :
    Site d := by
  classical
  exact if h : ∃! s, P s then h.exists.choose else u

/-- For arbitrary input the fallback is the site itself. For proper
bounded inputs the covering marker exists and is unique. -/
noncomputable def paintOwner {d : ℕ} (R n : ℕ) (c : Site d → ℕ) (u : Site d) : Site d :=
  chooseUniqueMarker (PaintOwns R n c u) u







end ContinuousRectangleTilings



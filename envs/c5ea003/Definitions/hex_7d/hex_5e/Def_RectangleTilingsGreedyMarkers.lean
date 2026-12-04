-- Prove2me | Definitions.hex_7d.hex_5e.Def_RectangleTilingsGreedyMarkers
-- name    : RectangleTilingsGreedyMarkers
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:18:08.030214+00:00
-- url     : https://prove2.me/theorems/7d5e4f70-9329-5e58-b6a1-8ffe4ae43f93
-- title:
--   RectangleTilingsGreedyMarkers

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
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Greedy lattice markers from finitely many proper colors

At stage k all color-k sites having no earlier marker within radius R are
added simultaneously. Properness prevents collisions within one stage.
After every color has been considered the markers are separated and
syndetic. The construction is defined on arbitrary lattice colorings.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

def ProperLatticeColoring {d : ℕ} (R : ℕ) (c : Site d → ℕ) : Prop :=
  ∀ a b : Site d, a ≠ b → CoordinateDistLE R a b → c a ≠ c b

def greedyMarkerStage {d : ℕ} (R : ℕ) (c : Site d → ℕ) : ℕ → Set (Site d)
  | 0 => ∅
  | k + 1 => greedyMarkerStage R c k ∪
      {u | c u = k ∧ ∀ v ∈ greedyMarkerStage R c k, ¬ CoordinateDistLE R v u}















end ContinuousRectangleTilings



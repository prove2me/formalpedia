-- Prove2me | solution 1 for MW17.Final.shapeFacts_false_of_wide_threshold
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:48:16.576244+00:00
-- url     : https://prove2.me/submissions/b8f1c278-d1bc-4ecb-ad44-d5293aa24dc3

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
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.RelClasses
import Definitions.hex_a9.hex_f0.Def_Tile_Simulation_Dynamics_r3
import Definitions.hex_c9.hex_3e.Def_Tile_Simulation_CleanConfinement_r3
import Definitions.hex_70.hex_d2.Def_Tile_Simulation_IntrinsicUniversality_r3
import Definitions.hex_7d.hex_7b.Def_Tile_ATAM_System_r3
import Definitions.hex_31.hex_2f.Def_Tile_ATAM_Terminal_r3
import Definitions.hex_ad.hex_ef.Def_Tile_Simulation_Productions_r3
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Range
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Int.Interval
import Definitions.hex_6a.hex_1e.Def_MW17_shape
import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3
import Definitions.hex_d7.hex_6e.Def_Tile_ATAM_Ancestry_r3
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.CardEmbedding
import Theorems.hex_8b.hex_70.Thm_MW17_Final_shapeFacts_false_of_short_clearance

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Lemmas.TenBound -/

section

namespace MW17.TenBound

/-- The existing threshold supplies the old geometric clearance at every
positive scale, including inventories of size zero or one. -/
theorem old_clearance_of_twenty (K m N : ℕ)
    (hm : 1 ≤ m) (hN : 20 * (K + 1) ≤ N) :
    2 * K * (3 * m + 1) + 2 * m + 3 < N * m := by
  have hNm : 20 * (K + 1) * m ≤ N * m := Nat.mul_le_mul_right m hN
  have hKm : K ≤ K * m := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left K hm
  nlinarith

end MW17.TenBound

end

/- Lemmas.Thm61Core -/

section

namespace MW17.Final

open Tile Tile.ATAM Tile.Blocks MW17

universe u v

/-- Compatibility core at the original wider clearance. -/
theorem shapeFacts_false_of_wide_clearance {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (hclear : 2 * S.tileSet.card * (3 * (m : ℕ) + 1) + 2 * (m : ℕ) + 3 < N * (m : ℕ))
    (hEP : MW17.ShapeFacts S N m) : False := by
  apply shapeFacts_false_of_short_clearance S htemp N m ?_ hEP
  nlinarith only [hclear]

/-- The core, on `ShapeFacts` only (no representation, no `EquivalentProductions`). -/
theorem thm_6_1_core_of_shapeFacts_proof {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) : False := by
  exact shapeFacts_false_of_wide_clearance S htemp N m
    (MW17.TenBound.old_clearance_of_twenty S.tileSet.card (m : ℕ) N m.pos hN) hEP

end MW17.Final

namespace MW17

universe v

end MW17

end

section
universe u v
open MW17 MW17.Final Tile Tile.ATAM Tile.Blocks MW17 in
theorem solution :
    ∀ {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m),
    False :=
  @MW17.Final.thm_6_1_core_of_shapeFacts_proof
end

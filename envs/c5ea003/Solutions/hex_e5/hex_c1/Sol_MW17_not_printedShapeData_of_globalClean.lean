-- Prove2me | solution 1 for MW17.not_printedShapeData_of_globalClean
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T23:03:41.010532+00:00
-- url     : https://prove2.me/submissions/aacc598b-56e6-40ea-9c66-5050309c1ad4

import Definitions.hex_6a.hex_1e.Def_MW17_shape
import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Defs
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
import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3
import Definitions.hex_d7.hex_6e.Def_Tile_ATAM_Ancestry_r3
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Pigeonhole
import Theorems.hex_12.hex_9a.Thm_MW17_not_equivalentTerminalShapes_of_seed_terminal_clean

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Thm_MW17_ten -/

section

namespace MW17

open Tile Tile.ATAM Tile.Blocks

/-- Corollary of `MW17.not_equivalentTerminalShapes_of_seed_terminal_clean`: the printed shape data
(seed shape match and equal terminal shapes) cannot hold at `10 |U|` when every producible simulator
assembly maps cleanly. -/
theorem not_printedShapeData_of_globalClean_proof.{u, v}
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hclean : ∀ a : S.State, S.Producible a →
      R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) :
    ¬ (SeedShapeMatches S N m R ∧ EquivalentTerminalShapes S N m R) := by
  rintro ⟨hseed, hshapes⟩
  exact not_equivalentTerminalShapes_of_seed_terminal_clean S htemp N hN m R hseed
    (hclean S.seedState (System.seed_producible S))
    (fun a ha _ => hclean a ha) hshapes

end MW17

end

section
open MW17 Tile Tile.ATAM Tile.Blocks in
theorem solution.{u, v} :
    ∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hclean : ∀ a : S.State, S.Producible a →
      R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1),
    ¬ (SeedShapeMatches S N m R ∧ EquivalentTerminalShapes S N m R) :=
  @MW17.not_printedShapeData_of_globalClean_proof
end

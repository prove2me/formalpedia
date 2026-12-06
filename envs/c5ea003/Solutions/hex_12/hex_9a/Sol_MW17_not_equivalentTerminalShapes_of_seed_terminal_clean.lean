-- Prove2me | solution 1 for MW17.not_equivalentTerminalShapes_of_seed_terminal_clean
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T23:02:46.293419+00:00
-- url     : https://prove2.me/submissions/6dd79bd0-726c-4080-9494-cec02b2eb87f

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
import Theorems.hex_95.hex_fe.Thm_MW17_shapeFacts_false_of_printed_threshold
import Theorems.hex_2c.hex_b2.Thm_MW17_shapeFacts_of_clean_terminal_shapes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Thm_MW17_ten -/

section

namespace MW17

open Tile Tile.ATAM Tile.Blocks

/-- **Theorem 6.1**, fixed-target form (repaired shape statement, E3), at the printed threshold
`N ≥ 10 |S.tileSet|`: for every planar temperature-1 system `S`, every scale `m` and every valid
`m`-block representation `R`, if the represented seed has the support of the target seed and the seed
and every producible terminal assembly map cleanly, then the represented terminal supports differ from
the terminal supports of the flipped-L system `T_N`.  The printed statement omits the clean clauses and
is false.  The production-equivalence negation and the global-clean form are corollaries below.
Target and simulator label universes are independent. -/
theorem not_equivalentTerminalShapes_of_seed_terminal_clean_proof.{u, v}
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hseed : SeedShapeMatches S N m R)
    (hseedClean : R.MapsCleanly (SliceEmbedding.sameDimension 2) S.seed)
    (hterminalClean : ∀ a : S.State,
      S.Producible a → S.Terminal a →
        R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) :
    ¬ EquivalentTerminalShapes S N m R := by
  intro hshapes
  exact shapeFacts_false_of_printed_threshold S htemp N hN m
    (shapeFacts_of_clean_terminal_shapes S htemp N m R
      hshapes hseed hseedClean hterminalClean)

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
    (hseed : SeedShapeMatches S N m R)
    (hseedClean : R.MapsCleanly (SliceEmbedding.sameDimension 2) S.seed)
    (hterminalClean : ∀ a : S.State,
      S.Producible a → S.Terminal a →
        R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1),
    ¬ EquivalentTerminalShapes S N m R :=
  @MW17.not_equivalentTerminalShapes_of_seed_terminal_clean_proof
end

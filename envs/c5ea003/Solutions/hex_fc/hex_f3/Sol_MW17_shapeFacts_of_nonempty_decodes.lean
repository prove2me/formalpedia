-- Prove2me | solution 1 for MW17.shapeFacts_of_nonempty_decodes
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:31:29.640277+00:00
-- url     : https://prove2.me/submissions/906c3bf1-cfec-44ba-a3ee-2dafc0b82c33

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
import Theorems.hex_2c.hex_b2.Thm_MW17_shapeFacts_of_clean_terminal_shapes
import Theorems.hex_f6.hex_80.Thm_MW17_mapsCleanly_of_nonemptyDecodes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Thm_MW17_shape -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-- Reading A adapter: global no-erasure plus the two support equalities derives
Z, Seed, and T. This gives a smaller physical zone than required and zero fuzz. -/
theorem shapeFacts_of_nonempty_decodes_proof
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hshapes : EquivalentTerminalShapes S N m R)
    (hseed : SeedShapeMatches S N m R)
    (hdecode : NonemptyDecodes R) :
    ShapeFacts S N m :=
  shapeFacts_of_clean_terminal_shapes S htemp N m R hshapes hseed
    (mapsCleanly_of_nonemptyDecodes R hdecode S.seed)
    (fun a _ _ => mapsCleanly_of_nonemptyDecodes R hdecode a.1)

end MW17

end

section
universe u v
open MW17 Tile Tile.ATAM Tile.Geometry Tile.Blocks in
theorem solution :
    ∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hshapes : EquivalentTerminalShapes S N m R)
    (hseed : SeedShapeMatches S N m R)
    (hdecode : NonemptyDecodes R),
    ShapeFacts S N m :=
  @MW17.shapeFacts_of_nonempty_decodes_proof
end

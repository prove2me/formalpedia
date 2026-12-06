-- Prove2me | solution 1 for MW17.not_equivalentTerminalShapes_of_nonemptyDecodes_wide
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:50:57.013151+00:00
-- url     : https://prove2.me/submissions/9a237ce2-d7b9-4138-ae4b-465ef34f3c0b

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
import Theorems.hex_39.hex_fd.Thm_MW17_Final_shapeFacts_false_of_wide_threshold
import Theorems.hex_fc.hex_f3.Thm_MW17_shapeFacts_of_nonempty_decodes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Thm_MW17_shape -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-- Shape-core form of the MW17 lower bound. This is a new proof target obtained
by refactoring the internal proof of Theorem 6.1 to consume `ShapeFacts`; it is
not a logical corollary of the public theorem `MW17.thm_6_1`, whose hypothesis
is the strictly stronger `EquivalentProductions`. -/
theorem thm_6_1_shape_core
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (m : ℕ+) (hshape : ShapeFacts S N m) :
    False :=
  MW17.Final.shapeFacts_false_of_wide_threshold S htemp N hN m hshape

/-- Stronger no-erasure corollary of the repaired shape theorem.

Source: Section 7 footnote 35's chosen occupancy decoder.
Reading followed: A. This is the direct application interface for the Section 7
construction, but it is not imposed on general representations. -/
theorem thm_6_1_shape_of_nonempty_decodes_proof
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hdecode : NonemptyDecodes R)
    (hseed : SeedShapeMatches S N m R) :
    ¬ EquivalentTerminalShapes S N m R := fun hshapes =>
  thm_6_1_shape_core S htemp N hN m
    (shapeFacts_of_nonempty_decodes S htemp N m R hshapes hseed hdecode)

end MW17

end

section
universe u v
open MW17 Tile Tile.ATAM Tile.Geometry Tile.Blocks in
theorem solution :
    ∀ {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N)
    (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hdecode : NonemptyDecodes R)
    (hseed : SeedShapeMatches S N m R),
    ¬ EquivalentTerminalShapes S N m R :=
  @MW17.thm_6_1_shape_of_nonempty_decodes_proof
end

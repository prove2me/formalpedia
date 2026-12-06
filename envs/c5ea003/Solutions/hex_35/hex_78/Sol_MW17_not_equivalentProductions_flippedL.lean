-- Prove2me | solution 1 for MW17.not_equivalentProductions_flippedL
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T23:05:07.769445+00:00
-- url     : https://prove2.me/submissions/7cb24ecf-ba2f-4d6c-8ca3-f6372a6aa722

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
import Theorems.hex_e5.hex_c1.Thm_MW17_not_printedShapeData_of_globalClean

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Tile.Simulation.Zone -/

section

namespace Tile

namespace Simulation

open ATAM

section Projections

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]
  {R : Blocks.Representation simulatorDim targetDim scale
    (TileType simulatorDim (GluePort SimulatorLabel))
    (TileType targetDim (GluePort TargetLabel))}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {S : System simulatorDim SimulatorLabel}
  {T : System targetDim TargetLabel}

/-- **SIM2.**  Under equivalent productions the decoded simulator seed is exactly the
target seed, as typed configurations.  No target-specific premise. -/
theorem represented_seed_eq (h : EquivalentProductions R slice S T) :
    R.represented slice S.seed = T.seed := by
  apply Configuration.IsSubconfiguration.antisymm
  · -- `R*(σ_S) ⊆ σ_T`: a simulator preimage of the target seed contains `σ_S`.
    obtain ⟨source, hsource, himage⟩ := h.image_complete T.seed_producible
    have hseed : Configuration.IsSubconfiguration S.seedState.1 source.1 :=
      System.Produces.isSubconfiguration S hsource
    have hmono := R.represented_mono slice hseed
    rw [himage] at hmono
    exact hmono
  · -- `σ_T ⊆ R*(σ_S)`: the image of the simulator seed is target-producible.
    obtain ⟨targetState, htarget, hvalue⟩ := h.image_sound S.seed_producible
    have hseed : Configuration.IsSubconfiguration T.seedState.1 targetState.1 :=
      System.Produces.isSubconfiguration T htarget
    rw [hvalue] at hseed
    exact hseed

end Projections

section CleanZone

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}
  {slice : Blocks.SliceEmbedding targetDim simulatorDim}
  {α : Configuration (Geometry.Position simulatorDim) simulatorTile}
  {β : Configuration (Geometry.Position targetDim) targetTile}

end CleanZone

end Simulation

end Tile

end

/- Tile.MW17.Errata.Thm61Shape -/

section

namespace Tile.MW17.ErrataProofSteps

universe u v

section ShapeBridge

variable {Label : Type v} [DecidableEq Label]

variable (S : Tile.ATAM.System 2 Label) (N : ℕ) (m : ℕ+)

variable
  (R : Tile.Blocks.Representation 2 2 m
    (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
    (Tile.ATAM.TileType 2
      (Tile.ATAM.GluePort (_root_.MW17.FlippedL.Label.{u} N))))

/-- Full production equivalence implies the terminal-domain equality printed
in MW17 Theorem 6.1.  This forgets target tile values but not terminality. -/
theorem equivalentProductions_implies_terminal_shapes
    (hEP : Tile.Simulation.EquivalentProductions R
      (Tile.Blocks.SliceEmbedding.sameDimension 2) S
      (_root_.MW17.FlippedL.system.{u} N)) :
    _root_.MW17.EquivalentTerminalShapes S N m R := by
  unfold _root_.MW17.EquivalentTerminalShapes
  unfold _root_.MW17.RepresentedTerminalShapes
  unfold _root_.MW17.TargetTerminalShapes
  apply Set.ext
  intro D
  constructor
  · rintro ⟨a, ha, hterminal, hD⟩
    obtain ⟨b, hb, hbterminal, hvalue⟩ :=
      hEP.terminal_sound ha hterminal
    exact ⟨b, hb, hbterminal,
      (congrArg (fun c => c.support) hvalue).trans hD⟩
  · rintro ⟨b, hb, hbterminal, hD⟩
    obtain ⟨a, ha, haterminal, hvalue⟩ :=
      hEP.terminal_complete hb hbterminal
    exact ⟨a, ha, haterminal,
      (congrArg (fun c => c.support) hvalue).trans hD⟩

/-- Full production equivalence also implies the printed represented-seed
shape equality.  The stronger typed seed equality is SIM2. -/
theorem equivalentProductions_implies_seed_shape
    (hEP : Tile.Simulation.EquivalentProductions R
      (Tile.Blocks.SliceEmbedding.sameDimension 2) S
      (_root_.MW17.FlippedL.system.{u} N)) :
    _root_.MW17.SeedShapeMatches S N m R := by
  unfold _root_.MW17.SeedShapeMatches
  exact congrArg (fun c => c.support)
    (Tile.Simulation.represented_seed_eq hEP)

/-- The exact positive implication needed to compare the two negative
statements: production equivalence is stronger than the printed shape data. -/
theorem equivalentProductions_implies_printed_shape_data
    (hEP : Tile.Simulation.EquivalentProductions R
      (Tile.Blocks.SliceEmbedding.sameDimension 2) S
      (_root_.MW17.FlippedL.system.{u} N)) :
    _root_.MW17.SeedShapeMatches S N m R ∧
      _root_.MW17.EquivalentTerminalShapes S N m R := by
  exact ⟨equivalentProductions_implies_seed_shape S N m R hEP,
    equivalentProductions_implies_terminal_shapes S N m R hEP⟩

end ShapeBridge

end Tile.MW17.ErrataProofSteps

end

/- Thm_MW17_ten -/

section

namespace MW17

open Tile Tile.ATAM Tile.Blocks

/-- Corollary of `MW17.not_equivalentTerminalShapes_of_seed_terminal_clean`: fixed-target
production-equivalence form with the printed `10 |U|` threshold.  `EquivalentProductions` carries the
clean mapping and (bridge) the printed shape data, so no clean clause appears among the hypotheses. -/
theorem not_equivalentProductions_flippedL_proof.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N)))) :
    ¬ Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N) := by
  intro hEP
  exact not_printedShapeData_of_globalClean S htemp N hN m R hEP.clean
    (Tile.MW17.ErrataProofSteps.equivalentProductions_implies_printed_shape_data
      S N m R hEP)

end MW17

end

section
open MW17 Tile Tile.ATAM Tile.Blocks in
theorem solution.{u, v} :
    ∀ {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N)))),
    ¬ Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N) :=
  @MW17.not_equivalentProductions_flippedL_proof
end

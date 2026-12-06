-- Prove2me | solution 1 for MW17.thm_1_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-21T22:59:09.860985+00:00
-- url     : https://prove2.me/submissions/30ac807f-0cc1-4b78-9883-fc2b95afd9eb

import Definitions.hex_6a.hex_1e.Def_MW17_shape
import Definitions.hex_e1.hex_e8.Def_MW17_defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.IntervalCases
import Definitions.hex_be.hex_0a.Def_Tile_Geometry_Grid_r3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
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
import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3
import Definitions.hex_d7.hex_6e.Def_Tile_ATAM_Ancestry_r3
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.Pigeonhole
import Theorems.hex_cb.hex_1f.Thm_MW17_section7_shape_reduction
import Theorems.hex_ec.hex_c2.Thm_MW17_not_equivalentTerminalShapes_of_nonemptyDecodes_wide

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Lemmas.Thm12Derive -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

/-- The conclusion of `section7_shape_reduction`, for one instance (verbatim, as a predicate on `F'`). -/
def Section7Conclusion
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t B : ℕ → ℕ)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (F' : SimulatorFamily (Section7Label Label)) : Prop :=
  IsSection7Augmentation F H t B F' ∧
  F'.tileSet.card ≤ F.tileSet.card + 2 ∧
  ∀ x : BoundedTM.Input, M.Accepts x → 2 ≤ t x.length →
    ∃ N : ℕ, ∃ m : ℕ+,
    ∃ R : Representation 2 2 m
      (TTy (Section7Label Label))
      (TTy (FlippedL.Label.{u} N)),
      (m : ℕ) = 2 * B x.length ∧
      N + 1 = t x.length / 2 ∧
      ConstantOccupancyDecoder R (FlippedL.seedTile.{u} N) ∧
      SeedShapeMatches (F'.system x) N m R ∧
      EquivalentTerminalShapes (F'.system x) N m R

/-- The contradiction of Theorem 1.2, given the Section 7 shape reduction for this instance. -/
theorem thm_1_2_of_reduction
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    (hlarge : M.AcceptingTimeUnbounded t)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label)
    (hred : BoundedSimulation M t s B F H → (∃ x : BoundedTM.Input, M.Accepts x) →
      ∃ F' : SimulatorFamily (Section7Label Label), Section7Conclusion.{u, v, w} M t B F H F') :
    ¬ BoundedSimulation M t s B F H := by
  intro hsim
  obtain ⟨x0, hacc0, -⟩ := hlarge 0
  obtain ⟨F', -, hcard, hshape⟩ := hred hsim ⟨x0, hacc0⟩
  obtain ⟨x, hacc, hK⟩ := hlarge (40 * (F.tileSet.card + 3) + 2)
  obtain ⟨N, m, R, -, hN1, hdec, hseed, hshapes⟩ := hshape x hacc (by omega)
  have hN : 20 * ((F'.system x).tileSet.card + 1) ≤ N := by
    rw [F'.same_tileSet x]
    omega
  exact MW17.not_equivalentTerminalShapes_of_nonemptyDecodes_wide.{u} (F'.system x) (F'.temperatureOne x) N hN m R
    (fun c hc => ⟨_, hdec.2 c hc⟩) hseed hshapes

end MW17

end

/- Thm_MW17_thm12 -/

section

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v w

namespace BoundedTM

open Turing

end BoundedTM

/-- General repaired scope of Theorem 1.2.

Source: the actual Section 7 contradiction after replacing the invalid
“large input implies large time” step by accepted-time unboundedness.
Reading followed: the common general form, using the merged reduction above.

The halting/time/space premise records the intended machine-bound semantics;
the contradiction itself selects only an accepted input with a sufficiently
large prescribed time parameter. -/
theorem thm_1_2_unbounded_accepted_time_proof
    {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    (hhalts : M.HaltsWithinTimeSpace t s)
    (hlarge : M.AcceptingTimeUnbounded t)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label) :
    ¬ BoundedSimulation M t s B F H :=
  thm_1_2_of_reduction.{0} M t s B hlarge F H
    (fun hs hacc => section7_shape_reduction M t s B F H hs hacc)

end MW17

end

section
universe u v w
open MW17 Tile Tile.ATAM Tile.Geometry Tile.Blocks in
theorem solution :
    ∀ {Q : Type w} [Inhabited Q] [DecidableEq Q]
    (M : BoundedTM.Machine Q) (t s B : ℕ → ℕ)
    (hhalts : M.HaltsWithinTimeSpace t s)
    (hlarge : M.AcceptingTimeUnbounded t)
    {Label : Type v} [DecidableEq Label]
    (F : SimulatorFamily Label) (H : TTy Label),
    ¬ BoundedSimulation M t s B F H :=
  @MW17.thm_1_2_unbounded_accepted_time_proof
end

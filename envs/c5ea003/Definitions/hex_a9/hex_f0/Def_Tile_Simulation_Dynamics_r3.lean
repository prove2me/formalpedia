-- Prove2me | Definitions.hex_a9.hex_f0.Def_Tile_Simulation_Dynamics_r3
-- name    : Tile_Simulation_Dynamics_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:33:01.19154+00:00
-- url     : https://prove2.me/theorems/a9f00d68-1186-44f8-b832-98984b620389
-- title:
--   Tile.Simulation.Dynamics
-- statement:
--   Module `Tile.Simulation.Dynamics` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Simulation/Dynamics.lean

import Definitions.hex_ad.hex_ef.Def_Tile_Simulation_Productions_r3

/-!
# Follows, models, and simulation

This module transcribes Definitions 2.2--2.4.  In particular, `models`
quantifies over every finite-or-omega target descendant, not merely immediate
successors.  Its backward clause is also packaged in an equivalent cofinal
normal form whose direction is representative-to-arbitrary-realization.
-/

namespace Tile
namespace Simulation

open ATAM

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {SimulatorLabel TargetLabel : Type*}
  [DecidableEq SimulatorLabel] [DecidableEq TargetLabel]

/-- Source Definition 2.2.  Producibility of both simulator endpoints is kept
explicit, exactly as in the displayed source clause. -/
def Follows
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ ⦃before after : simulator.State⦄,
    simulator.Producible before → simulator.Producible after →
      simulator.Produces before after →
        target.RawProduces (R.represented slice before.1)
          (R.represented slice after.1)

/-- Literal representative-family witness for one target-producible state in
Definition 2.3.  The source does not separately require `reps.Nonempty`. -/
structure ModelsWitness
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel)
    (alpha : target.State) where
  reps : Set simulator.State
  typed : ∀ source ∈ reps,
    simulator.Producible source ∧
      R.represented slice source.1 = alpha.1
  forward : ∀ {beta : target.State},
    target.Producible beta → target.Produces alpha beta →
      ∀ source ∈ reps,
        ∃ finish : simulator.State,
          simulator.Producible finish ∧
            R.represented slice finish.1 = beta.1 ∧
              simulator.Produces source finish
  backward : ∀ {beta : target.State},
    target.Producible beta → target.Produces alpha beta →
      ∀ {before finish : simulator.State},
        simulator.Producible before → simulator.Producible finish →
          simulator.Produces before finish →
            R.represented slice before.1 = alpha.1 →
              R.represented slice finish.1 = beta.1 →
                ∃ source ∈ reps, simulator.Produces source before

/-- Source Definition 2.3. -/
def Models
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ alpha : target.State, target.Producible alpha →
    Nonempty (ModelsWitness R slice simulator target alpha)

/-- Minimized but equivalent form of a representative-family witness.  The
backward source clause is exactly cofinality in each decoding fiber. -/
structure CofinalModelsWitness
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel)
    (alpha : target.State) where
  reps : Set simulator.State
  typed : ∀ source ∈ reps,
    simulator.Producible source ∧
      R.represented slice source.1 = alpha.1
  forward : ∀ {beta : target.State},
    target.Producible beta → target.Produces alpha beta →
      ∀ source ∈ reps,
        ∃ finish : simulator.State,
          simulator.Producible finish ∧
            R.represented slice finish.1 = beta.1 ∧
              simulator.Produces source finish
  cofinal : ∀ {realization : simulator.State},
    simulator.Producible realization →
      R.represented slice realization.1 = alpha.1 →
        ∃ source ∈ reps, simulator.Produces source realization

/-- Models stated through the cofinal normal form. -/
def CofinalModels
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop :=
  ∀ alpha : target.State, target.Producible alpha →
    Nonempty (CofinalModelsWitness R slice simulator target alpha)

namespace ModelsWitness

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    {alpha : target.State}

/-- The printed backward clause implies fiber cofinality by taking the
reflexive target production `alpha -> alpha` and the reflexive simulator
production of the arbitrary realization. -/
def toCofinal (w : ModelsWitness R slice simulator target alpha)
    (halpha : target.Producible alpha) :
    CofinalModelsWitness R slice simulator target alpha where
  reps := w.reps
  typed := w.typed
  forward := w.forward
  cofinal := by
    intro realization hrealization hdecode
    have htargetRefl : target.Produces alpha alpha :=
      ATAM.System.FiniteProduces.toProduces target
        (target.dynamics.produces_refl alpha)
    have hsimulatorRefl : simulator.Produces realization realization :=
      ATAM.System.FiniteProduces.toProduces simulator
        (simulator.dynamics.produces_refl realization)
    exact w.backward halpha htargetRefl hrealization hrealization
      hsimulatorRefl hdecode hdecode

end ModelsWitness

namespace CofinalModelsWitness

variable
    {R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel))}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {simulator : System simulatorDim SimulatorLabel}
    {target : System targetDim TargetLabel}
    {alpha : target.State}

/-- Fiber cofinality immediately supplies the predecessor demanded by every
instance of the printed backward clause. -/
def toLiteral (w : CofinalModelsWitness R slice simulator target alpha) :
    ModelsWitness R slice simulator target alpha where
  reps := w.reps
  typed := w.typed
  forward := w.forward
  backward := by
    intro beta _hbeta _halphaBeta before finish hbefore _hfinish
      _hbeforeFinish hdecodeBefore _hdecodeFinish
    exact w.cofinal hbefore hdecodeBefore

end CofinalModelsWitness

/-- Exact equivalence between source Definition 2.3 and its cofinal fiber
normal form. -/
theorem models_iff_cofinalModels
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) :
    Models R slice simulator target ↔
      CofinalModels R slice simulator target := by
  constructor
  · intro hmodels alpha halpha
    rcases hmodels alpha halpha with ⟨w⟩
    exact ⟨w.toCofinal halpha⟩
  · intro hmodels alpha halpha
    rcases hmodels alpha halpha with ⟨w⟩
    exact ⟨w.toLiteral⟩

/-- Source Definition 2.4. -/
structure Simulates
    (R : Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort TargetLabel)))
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (simulator : System simulatorDim SimulatorLabel)
    (target : System targetDim TargetLabel) : Prop where
  equivalentProductions : EquivalentProductions R slice simulator target
  follows : Follows R slice simulator target
  models : Models R slice simulator target

end Simulation
end Tile



-- Prove2me | Definitions.hex_9f.hex_95.Def_Tile_Model_Dynamics
-- name    : Tile_Model_Dynamics
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-13T02:05:09.150985+00:00
-- url     : https://prove2.me/theorems/9f95971a-163e-4a16-9609-614d380d0544
-- title:
--   Model-neutral transition systems
-- statement:
--   # Model-neutral transition systems
--
--   Different tile models disagree about one growth step: the aTAM adds one tile,
--   whereas two-handed and signal-passing models use different state changes.  The
--   generic production closure and terminality notions therefore depend only on
--   an explicit transition relation.  Concrete assembly models instantiate this
--   structure instead of changing these definitions by flags.
--
--   **Formalization Note** Verbatim module `Tile.Model.Dynamics` of the tile formalization (repository commit `e107be34`, branch codex-c7-integration), ported to the platform environment; project imports point at the sibling definition bundles.
-- source:
--   https://github.com/xiangyazi24/tile/blob/e107be345cc7fb3ed5d6e9d5399b0d9553ec907a/Tile/Model/Dynamics.lean

import Mathlib.Logic.Relation

/-!
# Model-neutral transition systems

Different tile models disagree about one growth step: the aTAM adds one tile,
whereas two-handed and signal-passing models use different state changes.  The
generic production closure and terminality notions therefore depend only on
an explicit transition relation.  Concrete assembly models instantiate this
structure instead of changing these definitions by flags.
-/

namespace Tile
namespace Model

/-- A state space equipped with one model-specific transition relation. -/
structure Dynamics (State : Type*) where
  step : State → State → Prop

namespace Dynamics

/-- Zero or more model-specific transitions, necessarily a finite history. -/
def FiniteProduces {State : Type*} (M : Dynamics State) : State → State → Prop :=
  Relation.ReflTransGen M.step

/-- Backwards-compatible generic name for finite reflexive-transitive closure.
Concrete models that support infinite results add a separate result operation;
an arbitrary state space has no canonical limit. -/
abbrev Produces {State : Type*} (M : Dynamics State) : State → State → Prop :=
  M.FiniteProduces

/-- A `Nat`-indexed infinite trajectory beginning at `initial`.  This generic
record deliberately has no limit field: irreversible configurations have a
pointwise-union result, while models with detachment or signal updates need a
different convergence notion. -/
structure OmegaRun {State : Type*} (M : Dynamics State) (initial : State) where
  state : Nat → State
  start : state 0 = initial
  step : ∀ n, M.step (state n) (state (n + 1))

/-- A state with no outgoing transition. -/
def Terminal {State : Type*} (M : Dynamics State) (s : State) : Prop :=
  ∀ s', ¬M.step s s'

theorem produces_refl {State : Type*} (M : Dynamics State) (s : State) :
    M.Produces s s := Relation.ReflTransGen.refl

theorem produces_step {State : Type*} (M : Dynamics State) {s t : State}
    (h : M.step s t) : M.Produces s t :=
  Relation.ReflTransGen.single h

theorem produces_trans {State : Type*} (M : Dynamics State) {r s t : State}
    (hrs : M.Produces r s) (hst : M.Produces s t) : M.Produces r t :=
  hrs.trans hst

namespace OmegaRun

/-- Every finite stage of an omega run is reached by a finite prefix. -/
theorem finiteProduces_state {State : Type*} {M : Dynamics State}
    {initial : State} (run : M.OmegaRun initial) (n : Nat) :
    M.FiniteProduces initial (run.state n) := by
  induction n with
  | zero =>
      change Relation.ReflTransGen M.step initial (run.state 0)
      rw [run.start]
  | succ n ih =>
      exact ih.tail (by simpa [Nat.add_comm] using run.step n)

end OmegaRun

end Dynamics
end Model
end Tile



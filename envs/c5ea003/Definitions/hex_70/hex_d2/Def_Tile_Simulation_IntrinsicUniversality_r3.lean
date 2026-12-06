-- Prove2me | Definitions.hex_70.hex_d2.Def_Tile_Simulation_IntrinsicUniversality_r3
-- name    : Tile_Simulation_IntrinsicUniversality_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:33:45.200157+00:00
-- url     : https://prove2.me/theorems/70d2ca89-ed15-4b24-9582-c1082f4cd55b
-- title:
--   Tile.Simulation.IntrinsicUniversality
-- statement:
--   Module `Tile.Simulation.IntrinsicUniversality` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Simulation/IntrinsicUniversality.lean

import Definitions.hex_a9.hex_f0.Def_Tile_Simulation_Dynamics_r3
import Definitions.hex_4a.hex_69.Def_Tile_ATAM_LocalConsistency_r3

/-!
# The pointwise core of intrinsic universality

The intrinsic-universality definition after Definition 2.4 fixes one finite
tile platform (glue physics plus tile inventory), then computes a seed, scale,
and representation for every target in a class.  The negative results do not
use the compiler's running time—or even its computability.  They refute the
strictly weaker assertion that suitable output merely *exists* for every
target while the platform remains fixed.

This file isolates that pointwise semantic core.  It deliberately does not
call the resulting predicate `IntrinsicUniversalAt`: an eventual faithful
positive formalization must additionally choose finite encodings and prove
that the two source compiler projections are executable.  Any such compiler
immediately supplies `PointwiseUniversalAt`, so disproving the predicate below
is a stronger negative result and loses no force in Theorems 1.1, 1.2, or 1.5.

Targets are packed with their glue-label type because the paper's class ranges
over arbitrary finite TAS descriptions, whose private glue alphabets need not
be definitionally the same type.  The simulator label type, by contrast, is
fixed by the alleged universal platform.
-/

namespace Tile
namespace Simulation

open ATAM

universe u v

/-- A heterogeneous target TAS together with the decidable equality required
by the standard finite-inventory model.  Packing only changes the metalanguage
carrier; it does not quotient or relabel the target system. -/
structure PackedSystem (d : ℕ) where
  Label : Type u
  labelDecidableEq : DecidableEq Label
  system : @System d Label labelDecidableEq

namespace PackedSystem

instance {d : ℕ} (target : PackedSystem.{u} d) :
    DecidableEq target.Label :=
  target.labelDecidableEq

end PackedSystem

/-- The data that the source calls a fixed tile set: glue interaction and a
finite inventory.  A programmable seed and the temperature belong to each
initialized `System`, rather than to this reusable platform. -/
structure TilePlatform (d : ℕ) (Label : Type v) [DecidableEq Label] where
  glue : GluePhysics Label
  tileSet : Finset (TileType d (GluePort Label))

namespace TilePlatform

variable {d : ℕ} {Label : Type v} [DecidableEq Label]

/-- An initialized simulator uses exactly the fixed platform and advertised
temperature.  Its finite stable seed remains free to depend on the target, as
required by the intrinsic-universality definition. -/
structure ProgramsAt (platform : TilePlatform d Label) (temperature : ℕ)
    (simulator : System d Label) : Prop where
  glue_eq : simulator.glue = platform.glue
  tileSet_eq : simulator.tileSet = platform.tileSet
  temperature_eq : simulator.temperature = temperature

/-- Specialization of a platform program at numeric temperature one to the
paper-facing noncooperative predicate. -/
theorem ProgramsAt.temperatureOne {platform : TilePlatform d Label}
    {simulator : System d Label}
    (programmed : platform.ProgramsAt 1 simulator) :
    simulator.TemperatureOne :=
  programmed.temperature_eq

end TilePlatform

/-- One target-specific output of the semantic part of an IU compiler:
initialized fixed-platform simulator, positive scale, valid monotone block
representation, and the complete Definition 2.4 simulation proof. -/
structure PointwiseSimulation
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (target : PackedSystem.{u} targetDim) where
  scale : ℕ+
  simulator : System simulatorDim SimulatorLabel
  programmed : platform.ProgramsAt temperature simulator
  representation :
    Blocks.Representation simulatorDim targetDim scale
      (TileType simulatorDim (GluePort SimulatorLabel))
      (TileType targetDim (GluePort target.Label))
  simulates : Simulates representation slice simulator target.system

/-- Fixed-platform pointwise universality for a target class.

This forgets the source compiler's computability and asks only for an output
at each target.  It is therefore weaker than intrinsic universality as printed;
its negation is correspondingly stronger. -/
def PointwiseUniversalAt
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    (platform : TilePlatform simulatorDim SimulatorLabel)
    (temperature : ℕ)
    (slice : Blocks.SliceEmbedding targetDim simulatorDim)
    (targetClass : PackedSystem.{u} targetDim → Prop) : Prop :=
  ∀ target, targetClass target →
    Nonempty (PointwiseSimulation platform temperature slice target)

/-- The class of every packed aTAM system of the fixed target dimension. -/
def AllATAM {d : ℕ} (_target : PackedSystem.{u} d) : Prop := True

/-- The temperature-one target class intended by the positive theorem.

Every `System` already carries a finite stable seed, so this predicate ranges
over arbitrary finite seeds rather than silently imposing the singleton-seed
restriction used inside the paper's Section 4 construction. -/
def TemperatureOneATAM {d : ℕ} (target : PackedSystem.{u} d) : Prop :=
  target.system.TemperatureOne

/-- The strongest repaired target class for the positive theorem, with seed
finiteness written explicitly at the interface.  The second conjunct follows
from `System.seed_finite`; retaining it here records that the theorem covers
the full finite-seed aTAM domain rather than only singleton seeds. -/
def FiniteSeedTemperatureOneATAM {d : ℕ}
    (target : PackedSystem.{u} d) : Prop :=
  target.system.TemperatureOne ∧ target.system.seed.support.Finite

/-- In the standard aTAM model, the explicitly finite-seed class is exactly
the temperature-one class because seed finiteness is a field of every system. -/
theorem finiteSeedTemperatureOneATAM_iff {d : ℕ}
    (target : PackedSystem.{u} d) :
    FiniteSeedTemperatureOneATAM target ↔ TemperatureOneATAM target := by
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, target.system.seed_finite⟩

/-- The source-faithful Section 4 target class: temperature one and exactly
one occupied seed location.  It is deliberately separate from the strongest
finite-seed repair, whose additional seed-lift proof cannot be obtained by
changing this definition. -/
def SingletonSeedTemperatureOneATAM {d : ℕ}
    (target : PackedSystem.{u} d) : Prop :=
  target.system.TemperatureOne ∧
    ∃ p : Geometry.Position d, target.system.seed.support = {p}

/-- A singleton-seed temperature-one target belongs to the full repaired
finite-seed temperature-one class. -/
theorem singletonSeedTemperatureOneATAM_subset_finiteSeed {d : ℕ}
    {target : PackedSystem.{u} d}
    (h : SingletonSeedTemperatureOneATAM target) :
    FiniteSeedTemperatureOneATAM target :=
  ⟨h.1, target.system.seed_finite⟩

/-- Universality is contravariant in its target-class predicate: a simulator
for a larger class is also a simulator for every subclass.  This theorem is a
logical transport only; it does not provide the finite-seed lift required to
extend a singleton-seed construction in the opposite direction. -/
theorem PointwiseUniversalAt.mono
    {simulatorDim targetDim : ℕ} {SimulatorLabel : Type v}
    [DecidableEq SimulatorLabel]
    {platform : TilePlatform simulatorDim SimulatorLabel}
    {temperature : ℕ}
    {slice : Blocks.SliceEmbedding targetDim simulatorDim}
    {larger smaller : PackedSystem.{u} targetDim → Prop}
    (huniversal : PointwiseUniversalAt platform temperature slice larger)
    (hsub : ∀ target, smaller target → larger target) :
    PointwiseUniversalAt platform temperature slice smaller := by
  intro target htarget
  exact huniversal target (hsub target htarget)

/-- The heterogeneous form of the locally consistent target class used in
Theorem 1.5. -/
def LocallyConsistentATAM {d : ℕ} (target : PackedSystem.{u} d) : Prop :=
  target.system.LocallyConsistent

end Simulation
end Tile



-- Prove2me | Definitions.hex_1e.hex_8b.Def_Tile_Blocks_Representation_r3
-- name    : Tile_Blocks_Representation_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:29:16.442469+00:00
-- url     : https://prove2.me/theorems/1e8b0981-53b5-4742-b795-524cbbc7d4bf
-- title:
--   Tile.Blocks.Representation
-- statement:
--   Module `Tile.Blocks.Representation` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/Blocks/Representation.lean

import Definitions.hex_16.hex_50.Def_Tile_Blocks_Content_r3
import Definitions.hex_ec.hex_b7.Def_Tile_Blocks_Embedding
import Definitions.hex_46.hex_36.Def_Tile_Assembly_GridConfiguration_r3

/-!
# Monotone macroblock representations

A paper representation function is a partial function from finite simulator
block contents to target tile types.  We encode partiality with `Option` and
make the paper's validity condition a field: once a content decodes, every
content extension must decode to the same target tile.

The induced global map deliberately returns a raw target configuration.  A
local validity condition does not imply that this configuration is nonempty or
connected; those facts belong to the simulation clauses.
-/

namespace Tile
namespace Blocks

/-- A valid local macroblock decoder.  Validity quantifies over all finite
contents, not merely contents reached by a particular simulator. -/
structure Representation (simulatorDim targetDim : ℕ) (scale : ℕ+)
    (simulatorTile targetTile : Type*) where
  decode : Content simulatorDim scale simulatorTile → Option targetTile
  valid : ∀ {small large target},
    Configuration.IsSubconfiguration small large →
      decode small = some target → decode large = some target

namespace Representation

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTile : Type*}

/-- Optional construction invariant: the empty macroblock represents empty
space.  This is not a consequence of representation validity. -/
def EmptyUndefined
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile) :
    Prop :=
  R.decode Configuration.empty = none

/-- Apply a local decoder to every canonical embedded target macroblock.
Off-slice simulator macroblocks are intentionally not sampled. -/
def represented
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Configuration (Geometry.Position targetDim) targetTile := fun q =>
  R.decode (extract scale simulator (slice.embed q))

@[simp]
theorem represented_apply
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (q : Geometry.Position targetDim) :
    R.represented slice simulator q =
      R.decode (extract scale simulator (slice.embed q)) := rfl

/-- The validity condition specialized to a named pair of contents. -/
theorem decode_mono
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    {small large : Content simulatorDim scale simulatorTile}
    {target : targetTile}
    (hsub : Configuration.IsSubconfiguration small large)
    (hdecode : R.decode small = some target) :
    R.decode large = some target :=
  R.valid hsub hdecode

/-- Two contents with a common extension cannot decode to different target
tiles.  This is the representation-level obstruction to using independent,
nonconflicting receipt cells as competing semantic commitments: their union
would extend both and monotonicity would force both decoded values to persist. -/
theorem decode_eq_of_common_extension
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    {left right joint : Content simulatorDim scale simulatorTile}
    {a b : targetTile}
    (hleft : Configuration.IsSubconfiguration left joint)
    (hright : Configuration.IsSubconfiguration right joint)
    (hdecodeLeft : R.decode left = some a)
    (hdecodeRight : R.decode right = some b) :
    a = b := by
  have hleftJoint : R.decode joint = some a :=
    R.decode_mono hleft hdecodeLeft
  have hrightJoint : R.decode joint = some b :=
    R.decode_mono hright hdecodeRight
  exact Option.some.inj (hleftJoint.symm.trans hrightJoint)

/-- Contrapositive no-go form: genuinely different decoded candidates cannot
have any common raw-content extension. -/
theorem no_common_extension_of_decode_ne
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    {left right : Content simulatorDim scale simulatorTile}
    {a b : targetTile}
    (hdecodeLeft : R.decode left = some a)
    (hdecodeRight : R.decode right = some b)
    (hne : a ≠ b) :
    ¬ ∃ joint : Content simulatorDim scale simulatorTile,
      Configuration.IsSubconfiguration left joint ∧
        Configuration.IsSubconfiguration right joint := by
  rintro ⟨joint, hleft, hright⟩
  exact hne (R.decode_eq_of_common_extension
    hleft hright hdecodeLeft hdecodeRight)

/-- A raw block prefix that admits extensions decoding to two distinct target
tiles cannot itself already decode.  This is the representation-theoretic
obstruction to an early semantic commitment: monotonicity would otherwise
force both extensions to preserve the prefix's single decoded value. -/
theorem decode_none_of_disagreeing_extensions
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    {common left right : Content simulatorDim scale simulatorTile}
    {a b : targetTile}
    (hleft : Configuration.IsSubconfiguration common left)
    (hright : Configuration.IsSubconfiguration common right)
    (hdecodeLeft : R.decode left = some a)
    (hdecodeRight : R.decode right = some b)
    (hne : a ≠ b) :
    R.decode common = none := by
  cases hprefix : R.decode common with
  | none => rfl
  | some target =>
      have hleftTarget : R.decode left = some target :=
        R.decode_mono hleft hprefix
      have hrightTarget : R.decode right = some target :=
        R.decode_mono hright hprefix
      have htargetA : target = a :=
        Option.some.inj (hleftTarget.symm.trans hdecodeLeft)
      have htargetB : target = b :=
        Option.some.inj (hrightTarget.symm.trans hdecodeRight)
      exact (hne (htargetA.symm.trans htargetB)).elim

/-- Extending a simulator configuration can never change an already decoded
target tile. -/
theorem represented_mono
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    {small large : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large) :
    Configuration.IsSubconfiguration (R.represented slice small)
      (R.represented slice large) := by
  intro q target htarget
  exact R.valid (extract_mono scale hsub (slice.embed q)) htarget

/-- A target coordinate is represented exactly when its canonical simulator
block decodes to some tile. -/
theorem mem_represented_support_iff
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (q : Geometry.Position targetDim) :
    q ∈ (R.represented slice simulator).support ↔
      ∃ target, R.decode (extract scale simulator (slice.embed q)) = some target := by
  change R.decode (extract scale simulator (slice.embed q)) ≠ none ↔ _
  constructor
  · intro hoccupied
    cases hdecode : R.decode (extract scale simulator (slice.embed q)) with
    | none => exact (hoccupied hdecode).elim
    | some target => exact ⟨target, rfl⟩
  · rintro ⟨target, hdecode⟩
    rw [hdecode]
    simp

/-- If empty content is undefined, the empty simulator configuration has an
empty represented configuration. -/
theorem represented_empty
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (hempty : R.EmptyUndefined) :
    R.represented slice Configuration.empty = Configuration.empty := by
  funext q
  change R.decode (extract scale Configuration.empty (slice.embed q)) = none
  have hextract :
      extract scale (Configuration.empty :
        Configuration (Geometry.Position simulatorDim) simulatorTile)
        (slice.embed q) = Configuration.empty := rfl
  rw [hextract]
  exact hempty

/-- Exact covariance at a translated target coordinate.  The corresponding
physical simulator displacement is the scale multiple of the embedded target
displacement. -/
theorem represented_translate_apply
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (v q : Geometry.Position targetDim) :
    R.represented slice
        (simulator.translate (scaleVector scale (slice.embed v)))
        (Geometry.Position.translate v q) =
      R.represented slice simulator q := by
  change R.decode
      (extract scale
        (simulator.translate (scaleVector scale (slice.embed v)))
        (slice.embed (Geometry.Position.translate v q))) =
    R.decode (extract scale simulator (slice.embed q))
  rw [slice.embed_translate]
  exact congrArg R.decode
    (extract_translate_scale scale (slice.embed v) (slice.embed q) simulator)

/-- Global representation commutes with scale-aligned translations. -/
theorem represented_translate
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (v : Geometry.Position targetDim) :
    R.represented slice
        (simulator.translate (scaleVector scale (slice.embed v))) =
      (R.represented slice simulator).translate v := by
  funext p
  let q : Geometry.Position targetDim := p - v
  have hp : Geometry.Position.translate v q = p := by
    ext i
    simp [q, Geometry.Position.translate]
  rw [← hp, R.represented_translate_apply]
  exact (Configuration.translate_apply v (R.represented slice simulator) q).symm

/-- Applying a valid representation pointwise to an immutable simulator chain
again gives an immutable target chain. -/
def representedOmega
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile) :
    Configuration.OmegaChain (Geometry.Position targetDim) targetTile where
  state n := R.represented slice (chain.state n)
  mono_succ n := R.represented_mono slice (chain.mono_succ n)

/-- A valid finite-block representation preserves the pointwise omega limit
exactly.  The nontrivial direction uses finite stabilization of each sampled
macroblock; no continuity assumption is added to the decoder. -/
theorem representedOmega_limit
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile) :
    (R.representedOmega slice chain).limit =
      R.represented slice chain.limit := by
  apply Configuration.IsSubconfiguration.antisymm
  · apply (R.representedOmega slice chain).limit_least
    intro n
    exact R.represented_mono slice (chain.stage_le_limit n)
  · intro q target htarget
    rcases chain.extract_eventually_eq_limit scale (slice.embed q) with ⟨N, hN⟩
    have hstage :
        R.represented slice (chain.state N) q = some target := by
      change R.decode (extract scale (chain.state N) (slice.embed q)) = some target
      rw [hN N (Nat.le_refl N)]
      exact htarget
    exact (R.representedOmega slice chain).stage_le_limit N q target hstage

end Representation
end Blocks
end Tile



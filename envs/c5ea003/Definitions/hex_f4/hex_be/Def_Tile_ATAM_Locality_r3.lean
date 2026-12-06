-- Prove2me | Definitions.hex_f4.hex_be.Def_Tile_ATAM_Locality_r3
-- name    : Tile_ATAM_Locality_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:08:35.358732+00:00
-- url     : https://prove2.me/theorems/f4be9c81-0c8c-4555-b4b2-55a4bff07c72
-- title:
--   Tile.ATAM.Locality
-- statement:
--   Module `Tile.ATAM.Locality` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/Locality.lean

import Definitions.hex_d1.hex_b9.Def_Tile_ATAM_Sequence_r3

/-!
# Finite locality of attachment

One aTAM attachment inspects only its target cell and the finitely many
face-neighbor cells.  This module turns that visual locality into an exact
finite observation theorem and pulls any attachment enabled at an omega limit
back to a finite stage.
-/

namespace Tile
namespace ATAM

/-- Target cell together with every face neighbor relevant to one attachment
test. -/
def attachmentRegion {d : ℕ} (p : Geometry.Position d) :
    Finset (Geometry.Position d) :=
  insert p (Finset.univ.image fun direction : Geometry.Direction d =>
    Geometry.Position.translate direction.step p)

@[simp]
theorem mem_attachmentRegion_self {d : ℕ} (p : Geometry.Position d) :
    p ∈ attachmentRegion p :=
  Finset.mem_insert_self _ _

theorem mem_attachmentRegion_neighbor {d : ℕ}
    (p : Geometry.Position d) (direction : Geometry.Direction d) :
    Geometry.Position.translate direction.step p ∈ attachmentRegion p := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨direction, Finset.mem_univ _, rfl⟩

/-- Two raw assemblies expose the same complete finite view for an attachment
at `p`. -/
def SameAttachmentView {d : ℕ} {PortState : Type*}
    (small large : RawAssembly d PortState) (p : Geometry.Position d) : Prop :=
  ∀ q ∈ attachmentRegion p, small q = large q

theorem SameAttachmentView.center {d : ℕ} {PortState : Type*}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p) : small p = large p :=
  h p (mem_attachmentRegion_self p)

theorem SameAttachmentView.neighbor {d : ℕ} {PortState : Type*}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (direction : Geometry.Direction d) :
    small (Geometry.Position.translate direction.step p) =
      large (Geometry.Position.translate direction.step p) :=
  h _ (mem_attachmentRegion_neighbor p direction)

/-- One-face contributions depend only on the corresponding neighbor cell. -/
theorem contribution_eq_of_sameAttachmentView
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (tile : TileType d PortState) (direction : Geometry.Direction d) :
    contribution law small p tile direction =
      contribution law large p tile direction := by
  unfold contribution
  rw [h.neighbor direction]

/-- Total attachment strength is determined by the finite attachment view. -/
theorem attachmentStrength_eq_of_sameAttachmentView
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (tile : TileType d PortState) :
    attachmentStrength law small p tile =
      attachmentStrength law large p tile := by
  unfold attachmentStrength
  apply Finset.sum_congr rfl
  intro direction _
  exact contribution_eq_of_sameAttachmentView h tile direction

/-- Enabledness is exactly invariant under equality of the finite attachment
view. -/
theorem enabledAt_iff_of_sameAttachmentView
    {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (tile : TileType d PortState) :
    EnabledAt temperature law small p tile ↔
      EnabledAt temperature law large p tile := by
  unfold EnabledAt Configuration.Vacant
  rw [h.center, attachmentStrength_eq_of_sameAttachmentView h tile]

namespace System.OmegaSequence

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every attachment view in an omega result agrees with all sufficiently
late finite stages. -/
theorem eventually_sameAttachmentView (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) :
    ∃ N, ∀ n, N ≤ n →
      SameAttachmentView (run.state n).1 (run.limitRaw S) p := by
  rcases run.finite_eventually_eq_limitRaw S (attachmentRegion p) with ⟨N, hN⟩
  exact ⟨N, fun n hn q hq => hN n hn q hq⟩

/-- Any inventory tile enabled at an omega limit was already enabled at all
sufficiently late finite stages.  This is finite locality, not fairness. -/
theorem canAttach_eventually_of_limit (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach (run.limitState S) p tile) :
    ∃ N, ∀ n, N ≤ n → S.CanAttach (run.state n) p tile := by
  rcases run.eventually_sameAttachmentView S p with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  refine ⟨hattach.1, ?_⟩
  apply (enabledAt_iff_of_sameAttachmentView (hN n hn) tile).mpr
  exact hattach.2

end System.OmegaSequence
end ATAM
end Tile



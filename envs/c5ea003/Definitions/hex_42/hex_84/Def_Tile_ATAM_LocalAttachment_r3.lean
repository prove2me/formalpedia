-- Prove2me | Definitions.hex_42.hex_84.Def_Tile_ATAM_LocalAttachment_r3
-- name    : Tile_ATAM_LocalAttachment_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:01:05.48198+00:00
-- url     : https://prove2.me/theorems/4284f19f-1ab5-475d-8e36-57d5e06d65a7
-- title:
--   Tile.ATAM.LocalAttachment
-- statement:
--   Module `Tile.ATAM.LocalAttachment` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/LocalAttachment.lean

import Definitions.hex_b1.hex_e7.Def_Tile_ATAM_TileType_r3
import Definitions.hex_46.hex_36.Def_Tile_Assembly_GridConfiguration_r3
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Local aTAM attachment strength

The paper defines one-step production globally by stable one-tile extension
(Section 2.2, paper p. 10).  This module first defines the finite local sum
used to characterize such a step later. Mismatching or absent neighbors
contribute zero; every direction is inspected, and several sides may
contribute to one atomic placement.
-/

namespace Tile
namespace ATAM

/-- Raw grid placements of fixed-orientation tile types. -/
abbrev RawAssembly (d : ℕ) (PortState : Type*) :=
  Configuration (Geometry.Position d) (TileType d PortState)

/-- Contribution of one candidate direction from the currently occupied
neighbor, or zero when that neighbor is absent. -/
def contribution {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) : ℕ :=
  match assembly (Geometry.Position.translate e.step p) with
  | none => 0
  | some neighbor => bondStrength law tile neighbor e

/-- Total strength initially formed by a candidate placement. -/
def attachmentStrength {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : ℕ :=
  ∑ e, contribution law assembly p tile e

/-- The local threshold test, kept distinct from the paper-facing global
stable-extension definition. -/
def EnabledAt {d : ℕ} {PortState : Type*} (temperature : ℕ)
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
  Configuration.Vacant assembly p ∧
    temperature ≤ attachmentStrength law assembly p tile

/-- One direction contributes positive matching strength. -/
def SupportingSide {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) : Prop :=
  0 < contribution law assembly p tile e

/-- One direction alone reaches the system threshold. -/
def SingleSideSufficient {d : ℕ} {PortState : Type*} (temperature : ℕ)
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
  ∃ e, temperature ≤ contribution law assembly p tile e

/-- Vacancy and one threshold-sufficient side imply the complete finite-sum
attachment test.  This is the path-growth kernel at arbitrary temperature. -/
theorem enabledAt_of_singleSideSufficient {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p : Geometry.Position d}
    {tile : TileType d PortState}
    (hfree : Configuration.Vacant assembly p)
    (hside : SingleSideSufficient temperature law assembly p tile) :
    EnabledAt temperature law assembly p tile := by
  rcases hside with ⟨direction, hdirection⟩
  refine ⟨hfree, hdirection.trans ?_⟩
  unfold attachmentStrength
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ direction)

/-- An enabled event genuinely requires the combined contribution of multiple
sides. This semantic notion is distinct from the numeric paper convention
`temperature = 1`. -/
def CooperativeEvent {d : ℕ} {PortState : Type*} (temperature : ℕ)
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
  EnabledAt temperature law assembly p tile ∧
    ¬SingleSideSufficient temperature law assembly p tile

/-- Translating the whole neighborhood does not change one side's
contribution. -/
theorem contribution_translate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (v p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) :
    contribution law (Configuration.translate v assembly)
        (Geometry.Position.translate v p) tile e =
      contribution law assembly p tile e := by
  unfold contribution
  rw [Geometry.Position.translate_commute e.step v p]
  rw [Configuration.translate_apply]

/-- Immutable extension can only add new nonnegative local contributions. -/
theorem contribution_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) :
    contribution law small p tile e ≤ contribution law large p tile e := by
  unfold contribution
  cases hsmall : small (Geometry.Position.translate e.step p) with
  | none => simp
  | some neighbor =>
      have hlarge : large (Geometry.Position.translate e.step p) = some neighbor :=
        hsub _ neighbor hsmall
      simp [hlarge]

/-- Total attachment strength is monotone under immutable extension. -/
theorem attachmentStrength_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    attachmentStrength law small p tile ≤
      attachmentStrength law large p tile := by
  unfold attachmentStrength
  exact Finset.sum_le_sum fun e _ => contribution_mono hsub p tile e

/-- An enabled placement remains enabled in every extension that leaves its
target cell vacant. -/
theorem EnabledAt.mono {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (henabled : EnabledAt temperature law small p tile)
    (hsub : Configuration.IsSubconfiguration small large)
    (hfree : Configuration.Vacant large p) :
    EnabledAt temperature law large p tile :=
  ⟨hfree, henabled.2.trans (attachmentStrength_mono hsub p tile)⟩

/-- Enabledness transfers when every individual directional contribution is
preserved or increased.  Unlike `EnabledAt.mono`, this lemma does not require
the whole source configuration to survive; it is the local arithmetic kernel
used by window splicing. -/
theorem EnabledAt.of_contribution_le {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {source target : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (henabled : EnabledAt temperature law source p tile)
    (hfree : Configuration.Vacant target p)
    (hcontribution : ∀ direction,
      contribution law source p tile direction ≤
        contribution law target p tile direction) :
    EnabledAt temperature law target p tile := by
  refine ⟨hfree, henabled.2.trans ?_⟩
  unfold attachmentStrength
  exact Finset.sum_le_sum fun direction _ => hcontribution direction

/-- Total local attachment strength is translation invariant. -/
theorem attachmentStrength_translate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (v p : Geometry.Position d) (tile : TileType d PortState) :
    attachmentStrength law (Configuration.translate v assembly)
        (Geometry.Position.translate v p) tile =
      attachmentStrength law assembly p tile := by
  unfold attachmentStrength
  apply Finset.sum_congr rfl
  intro e _
  exact contribution_translate law assembly v p tile e

/-- The complete local threshold test is translation invariant when the
assembly and candidate position move together. -/
theorem enabledAt_translate_iff {d : ℕ} {PortState : Type*}
    (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) (v p : Geometry.Position d)
    (tile : TileType d PortState) :
    EnabledAt temperature law (assembly.translate v)
        (Geometry.Position.translate v p) tile ↔
      EnabledAt temperature law assembly p tile := by
  unfold EnabledAt Configuration.Vacant
  rw [Configuration.translate_apply,
    attachmentStrength_translate law assembly v p tile]

/-- A finite sum of nonnegative side strengths is positive exactly when some
side is positive. -/
theorem attachmentStrength_pos_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    0 < attachmentStrength law assembly p tile ↔
      ∃ e, SupportingSide law assembly p tile e := by
  classical
  unfold attachmentStrength SupportingSide
  simpa using
    (Finset.sum_pos_iff_of_nonneg
      (s := Finset.univ)
      (f := fun e => contribution law assembly p tile e)
      (fun _ _ => Nat.zero_le _))

/-- At temperature one, the local threshold test is equivalent to vacancy plus
one positive supporting side. Multiple sides may still bond simultaneously. -/
theorem enabledAt_one_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    EnabledAt 1 law assembly p tile ↔
      Configuration.Vacant assembly p ∧
        ∃ e, SupportingSide law assembly p tile e := by
  unfold EnabledAt
  rw [show 1 ≤ attachmentStrength law assembly p tile ↔
      0 < attachmentStrength law assembly p tile by omega]
  rw [attachmentStrength_pos_iff]

/-- No temperature-one event is cooperative: a positive summand already
reaches threshold one. -/
theorem not_cooperativeEvent_one {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    ¬CooperativeEvent 1 law assembly p tile := by
  rintro ⟨henabled, hnside⟩
  rcases (enabledAt_one_iff law assembly p tile).mp henabled with
    ⟨_, e, he⟩
  apply hnside
  unfold SupportingSide at he
  exact ⟨e, by omega⟩

end ATAM
end Tile



-- Prove2me | Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
-- name    : GlobalTheory.AmpleSpan.EmbedsBy.pull
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:29:08.285445+00:00
-- url     : https://prove2.me/theorems/efe9b5b7-78d7-4201-ada9-665e20dea5f9
-- title:
--   Embeds By: pull
-- statement:
--   The Embeds By construction uses the pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L422-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PolarizedAbelianEmbeddingBySections.lean#L422-L456

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}

theorem GlobalTheory.AmpleSpan.EmbedsBy.pull {f : X ⟶ Y} {f' : X' ⟶ Y'} {ψ : X' ⟶ X} {g : Y' ⟶ Y} [IsAffine Y]
    [IsAffine Y'] (sq : IsPullback ψ f' f g) {H : LB X} {H' : LB X'} {ι : Type}
    {s : ι → LB.Sec H} (hs : EmbedsBy f s) {s' : ι → LB.Sec H'}
    (hs' : ∀ y : X', ∃ j k, ψ y ∈ H.U j ∧ y ∈ H'.U k ∧ ∃ u : (X'.presheaf.stalk y)ˣ,
      ∀ i, gs ψ y _ ((s i).f j) = u * gs (𝟙 X') y _ ((s' i).f k)) : EmbedsBy f' s' := by sorry

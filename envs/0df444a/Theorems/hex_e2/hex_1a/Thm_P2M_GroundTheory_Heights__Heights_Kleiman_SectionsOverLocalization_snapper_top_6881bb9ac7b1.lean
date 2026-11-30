-- Prove2me | Theorems.hex_e2.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_top_6881bb9ac7b1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_top_6881bb9ac7b1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:34:58.314858+00:00
-- url     : https://prove2.me/theorems/e21ac409-c318-5d10-8a70-125c4e4f0998
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper top 6881bb9ac7b1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper top 6881bb9ac7b1
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper top 6881bb9ac7b1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization snapper top 6881bb9ac7b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SnapperComponentMulX.lean#L59-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SnapperComponentMulX.lean#L59-L71

import Mathlib
import Definitions.hex_a0.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreFurther
import Definitions.hex_0d.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcSubsingletonOfBlock
import Definitions.hex_de.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestBis
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_a2.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperComponentMulX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart CechC)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_top_6881bb9ac7b1 (V : Ideal (MvPolynomial (Σ k, ι k) F)) (m : K → ℤ) (n : ℕ)
    (hn : ∑ k, (Fintype.card (ι k) - 1) < n) : Subsingleton (cechHc ι (quotPart F V) m n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«snapper_top» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_snapper_top_6881bb9ac7b1

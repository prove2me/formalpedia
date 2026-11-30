-- Prove2me | Theorems.hex_f4.hex_23.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_exists_const_iff_dedd20248e23
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_exists_const_iff_dedd20248e23
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T03:29:32.01613+00:00
-- url     : https://prove2.me/theorems/f42315ec-0b6e-4104-b460-3b2ede495e6a
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples exists const iff dedd20248e23: P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples exists const iff dedd20248e23
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples exists const iff dedd20248e23 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples exists const iff dedd20248e23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/ClassListMapDomainPerm.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/ClassListMapDomainPerm.lean#L61-L72

import Mathlib
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_95.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisor
import Definitions.hex_54.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabMultiHomog
import Definitions.hex_61.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabMultiHomogIdeal
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
set_option linter.unusedSectionVars false
universe u
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {N : ℕ} {V : Type*} [AddCommGroup V] [Module Ω V]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_exists_const_iff_dedd20248e23 {ϖ : O} (hϖ : Irreducible ϖ) {x : (Σ k, ι k) → Ω}
    (B : ChartBundle O (IndefiniteRowSideFullHecke.NumbersDVR.Bundles.mseg x) N V) (s : ∀ k, ι k) (v : V) :
    (∃ c : O, c ≠ 0 ∧ algebraMap O Ω c • v ∈ B.lat s) ↔
      ∃ n : ℕ, algebraMap O Ω ϖ ^ n • v ∈ B.lat s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BundleExamples».«exists_const_iff» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_exists_const_iff_dedd20248e23

-- Prove2me | Theorems.hex_e8.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_sub_mem_of_homog_010ed5d27fa1
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_sub_mem_of_homog_010ed5d27fa1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T02:27:12.437668+00:00
-- url     : https://prove2.me/theorems/e8d64421-02ce-5754-8197-35eb00f68c91
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage sub mem of homog 010ed5d27fa1: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage sub mem of homog 010ed5d2
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage sub mem of homog 010ed5d27fa1 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage sub mem of homog 010ed5d27fa1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutPreimage.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutPreimage.lean#L49-L55

import Mathlib
import Definitions.hex_b7.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutPreimage
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutLiesOver
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_8b.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExpress
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor SegreFlagCutChartSection
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutPreimage
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {R : Type} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_sub_mem_of_homog_010ed5d27fa1 {O Φ : Type} [CommRing O] [Field Φ] [Algebra O Φ] {z : (Σ k, ι k) → Φ}
    {f g : MRing ι O} {b : K → ℕ} (hf : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog f b) (hg : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog g b)
    (hv : aeval z f = aeval z g) : f - g ∈ pointIdeal O z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutPreimage».«sub_mem_of_homog» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_sub_mem_of_homog_010ed5d27fa1

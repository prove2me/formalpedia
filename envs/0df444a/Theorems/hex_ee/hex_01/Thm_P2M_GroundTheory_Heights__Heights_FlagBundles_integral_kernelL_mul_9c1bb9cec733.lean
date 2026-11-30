-- Prove2me | Theorems.hex_ee.hex_01.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_integral_kernelL_mul_9c1bb9cec733
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_integral_kernelL_mul_9c1bb9cec733
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:42:16.160988+00:00
-- url     : https://prove2.me/theorems/ee01b9e3-fdda-46f6-a0ce-4c414a90de34
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles integral kernel L mul 9c1bb9cec733: P2 M Ground Theory Heights  Heights Flag Bundles integral kernel L mul 9c1bb9cec733
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles integral kernel L mul 9c1bb9cec733 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles integral kernel L mul 9c1bb9cec733 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L151-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L151-L204

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_integral_kernelL_mul_9c1bb9cec733 (hK : ZonalKernel.Statement) {c₁ : ℝ} (h₁ : c₁ ∈ Ioo (-1 : ℝ) 1)
    (φ₁ : ℝ) {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable (fun q : ℝ × ℝ => kernelL ⟪spherePoint c₁ φ₁, spherePoint q.1 q.2⟫_ℝ * h q.1)
        heightLongitudeMeasure ∧
      ∫ q, kernelL ⟪spherePoint c₁ φ₁, spherePoint q.1 q.2⟫_ℝ * h q.1 ∂heightLongitudeMeasure =
        ∫ c₂ in Icc (-1 : ℝ) 1, 2 * Real.pi * zonalKernel c₁ c₂ * h c₂ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«integral_kernelL_mul» := P2M_GroundTheory_Heights__Heights_FlagBundles_integral_kernelL_mul_9c1bb9cec733

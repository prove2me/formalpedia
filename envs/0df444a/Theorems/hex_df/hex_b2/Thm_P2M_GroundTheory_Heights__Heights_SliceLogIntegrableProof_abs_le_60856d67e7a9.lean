-- Prove2me | Theorems.hex_df.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_SliceLogIntegrableProof_abs_le_60856d67e7a9
-- name    : P2M_GroundTheory_Heights__Heights_SliceLogIntegrableProof_abs_le_60856d67e7a9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:50.022134+00:00
-- url     : https://prove2.me/theorems/dfb278af-bcd8-4d2d-925f-1dd8206598c8
-- title:
--   P2 M Ground Theory Heights  Heights Slice Log Integrable Proof abs le 60856d67e7a9: P2 M Ground Theory Heights  Heights Slice Log Integrable Proof abs le 60856d67e7a9
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Log Integrable Proof abs le 60856d67e7a9 construction uses the P2 M Ground Theory Heights  Heights Slice Log Integrable Proof abs le 60856d67e7a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLogIntegrable.lean#L26-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLogIntegrable.lean#L26-L44

import Mathlib
import Definitions.hex_47.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFsLogIntegrable
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_9a.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLogIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets Filter
noncomputable section
open GroundTheory.Heights₂.Heights.SliceLogIntegrableProof
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_SliceLogIntegrableProof_abs_le_60856d67e7a9 (h : HermNorm n) {J : Ideal (MvPolynomial (Fin n) ℂ)} {u ℓ x : Fin n → ℂ}
    (hx : x ∈ zeroSet (J ⊔ Ideal.span {linForm ℓ - 1})) :
    |Real.log (h.dualNorm x) - Real.log ‖linEval u x‖| ≤ |fsLog h u x| + |fsLog h ℓ x| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceLogIntegrableProof».«abs_le» := P2M_GroundTheory_Heights__Heights_SliceLogIntegrableProof_abs_le_60856d67e7a9

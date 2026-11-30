-- Prove2me | Theorems.hex_f2.hex_3e.Thm_UpperTheory_Esk_HyperbolicBallVolume_rp_le
-- name    : UpperTheory.Esk.HyperbolicBallVolume.rp_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:04:59.097955+00:00
-- url     : https://prove2.me/theorems/f23ecdf7-47ea-4b04-b973-74c988b3f573
-- title:
--   Hyperbolic Ball Volume: rp le
-- statement:
--   The Hyperbolic Ball Volume construction uses the rp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicBallVolumeProof.lean#L166-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HyperbolicBallVolumeProof.lean#L166-L176

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_23.hex_32.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicBallVolumeProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicBallVolume
open UpperTheory.Esk

theorem UpperTheory.Esk.HyperbolicBallVolume.rp_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {k : ℕ} (hk : 4 ≤ k) : t ^ ((k : ℝ) / 2) ≤ t ^ 2 := by sorry

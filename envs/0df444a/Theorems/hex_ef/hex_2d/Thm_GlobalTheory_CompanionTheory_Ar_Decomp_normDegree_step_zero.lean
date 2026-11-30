-- Prove2me | Theorems.hex_ef.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Decomp_normDegree_step_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Decomp.normDegree_step_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:38:52.435752+00:00
-- url     : https://prove2.me/theorems/ef2d967c-6a0f-5b97-a7a4-277f899124a4
-- title:
--   Decomp: norm Degree step zero
-- statement:
--   The Decomp construction uses the norm Degree step zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormDegreeStepZero.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/NormDegreeStepZero.lean#L11-L14

import Mathlib
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_8c.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FibrePowerMapOfTotalSpacesIsPullback
import Definitions.hex_fe.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CentralizerCmFieldInvolution
import Definitions.hex_96.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormDegreeStepZero
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Decomp

theorem GlobalTheory.CompanionTheory.Ar.Decomp.normDegree_step_zero {K : Type} [Field K] [NumberField K] {E : HermitianBundle.{0} K} {r : ℕ}
    (A : SatFlag E r) : E.normDegree (A.F 0) = 0 := by sorry

-- Prove2me | Theorems.hex_e7.hex_91.Thm_GlobalTheory_logWeight_le_prod
-- name    : GlobalTheory.logWeight_le_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:20.178366+00:00
-- url     : https://prove2.me/theorems/e79137bd-ab61-400d-9911-f18533be49b6
-- title:
--   Global Theory: log Weight le prod
-- statement:
--   The Global Theory construction uses the log Weight le prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ContinuousNormMulOneAddAbsLogPow.lean#L53-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ContinuousNormMulOneAddAbsLogPow.lean#L53-L64

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function Asymptotics
open scoped Topology

theorem GlobalTheory.logWeight_le_prod {κ : Type*} (S : Finset κ) (z : κ → ℂ) :
    lwP₂ S z ≤ ∏ j ∈ S, (1 + |Real.log ‖z j‖|) := by sorry

-- Prove2me | Theorems.hex_fc.hex_e5.Thm_GlobalTheory_JSW_RapidCoef_norm_toL_mul_le
-- name    : GlobalTheory.JSW.RapidCoef.norm_toL_mul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:13:12.482685+00:00
-- url     : https://prove2.me/theorems/fce56ad4-19d2-5b4a-9595-5f75e03c1379
-- title:
--   Rapid Coef: norm to L mul le
-- statement:
--   The Rapid Coef construction uses the norm to L mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RapidlyDecreasingKernelMulAdjointConjCoefficient.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RapidlyDecreasingKernelMulAdjointConjCoefficient.lean#L14-L24

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_81.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW
open GlobalTheory.JSW.RapidCoef
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.JSW.RapidCoef.norm_toL_mul_le (A B : Matrix (Fin a) (Fin a) (Cinf E)) :
    ‖toL (A * B)‖ ≤ a * ‖toL A‖ * ‖toL B‖ := by sorry

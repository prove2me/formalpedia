-- Prove2me | Theorems.hex_f4.hex_78.Thm_GlobalTheory_TwoSidedJac_twoSided_apply
-- name    : GlobalTheory.TwoSidedJac.twoSided_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:19:01.166318+00:00
-- url     : https://prove2.me/theorems/f478c5d4-3577-44c9-96d6-533d8f7ca471
-- title:
--   Two Sided Jac: two Sided apply
-- statement:
--   The Two Sided Jac construction uses the two Sided apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LinearIndependentSkew.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LinearIndependentSkew.lean#L15-L16

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentSkew
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.TwoSidedJac
open Kronecker

theorem GlobalTheory.TwoSidedJac.twoSided_apply {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ)
    (T : Matrix (Fin a) (Fin b) ℂ) : twoSided A B T = A * T * B := by sorry

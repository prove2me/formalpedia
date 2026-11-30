-- Prove2me | Theorems.hex_ef.hex_0a.Thm_GlobalTheory_FockAlg_Model_not_isFockIP_zero
-- name    : GlobalTheory.FockAlg.Model.not_isFockIP_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:29:55.565209+00:00
-- url     : https://prove2.me/theorems/ef0a8ad1-25e7-50ac-8d01-84620df808c2
-- title:
--   Model: not is Fock IP zero
-- statement:
--   The Model construction uses the not is Fock IP zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L33-L36

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.Model
open Formalism.BasicNotions.TH MvPolynomial

theorem GlobalTheory.FockAlg.Model.not_isFockIP_zero (σ : Type) [DecidableEq σ] :
    ¬ IsFockIP (0 : MvPolynomial σ ℂ →ₗ[ℂ] ℂ) := by sorry

-- Prove2me | Theorems.hex_ec.hex_49.Thm_GlobalTheory_NormEvalSubBound_norm_eval_sub_le
-- name    : GlobalTheory.NormEvalSubBound.norm_eval_sub_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:54:21.731372+00:00
-- url     : https://prove2.me/theorems/ec491647-d204-4a6e-98be-f89af815e9b5
-- title:
--   Norm Eval Sub Bound: norm eval sub le
-- statement:
--   The Norm Eval Sub Bound construction uses the norm eval sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormPowSubPowLe.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormPowSubPowLe.lean#L27-L34

import Mathlib
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormEvalSubBound
open Polynomial
variable {C : Type} [NormedField C] [IsUltrametricDist C]

theorem GlobalTheory.NormEvalSubBound.norm_eval_sub_le (Q : C[X]) (hc : ∀ i, ‖Q.coeff i‖ ≤ 1) {y a : C} (hy : ‖y‖ ≤ 1)
    (ha : ‖a‖ ≤ 1) : ‖Q.eval y - Q.eval a‖ ≤ ‖y - a‖ := by sorry

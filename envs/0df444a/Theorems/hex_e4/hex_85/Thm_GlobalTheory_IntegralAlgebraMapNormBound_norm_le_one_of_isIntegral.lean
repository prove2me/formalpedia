-- Prove2me | Theorems.hex_e4.hex_85.Thm_GlobalTheory_IntegralAlgebraMapNormBound_norm_le_one_of_isIntegral
-- name    : GlobalTheory.IntegralAlgebraMapNormBound.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:24:16.062878+00:00
-- url     : https://prove2.me/theorems/e4857336-a585-5204-b90a-c1028af3b413
-- title:
--   Integral Algebra Map Norm Bound: norm le one of is Integral
-- statement:
--   The Integral Algebra Map Norm Bound construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAlgebraMapLeOne.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAlgebraMapLeOne.lean#L15-L45

import Mathlib
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralAlgebraMapNormBound
open Polynomial

theorem GlobalTheory.IntegralAlgebraMapNormBound.norm_le_one_of_isIntegral {l : ℕ} [Fact (Nat.Prime l)] (x : PadicAlgCl l)
    (hx : IsIntegral ℤ_[l] x) : ‖x‖ ≤ (1 : ℝ) := by sorry

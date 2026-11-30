-- Prove2me | Theorems.hex_fd.hex_1e.Thm_GlobalTheory_ExpSumUniq_prod_indicator_zero_eq_ite
-- name    : GlobalTheory.ExpSumUniq.prod_indicator_zero_eq_ite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:32:57.989907+00:00
-- url     : https://prove2.me/theorems/fd1eb068-07f2-5ad8-8973-6fd6fd39b8af
-- title:
--   Exp Sum Uniq: prod indicator zero eq ite
-- statement:
--   The Exp Sum Uniq construction uses the prod indicator zero eq ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpSumCoeffEqZeroOfVanishing.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpSumCoeffEqZeroOfVanishing.lean#L103-L107

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq

theorem GlobalTheory.ExpSumUniq.prod_indicator_zero_eq_ite {N : ℕ} (μ : Fin N → ℝ) : ∏ j, lim0 (μ j) = if μ = 0 then 1 else 0 := by sorry

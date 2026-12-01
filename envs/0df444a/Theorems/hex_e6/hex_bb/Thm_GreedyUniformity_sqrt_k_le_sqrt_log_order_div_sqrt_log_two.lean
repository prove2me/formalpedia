-- Prove2me | Theorems.hex_e6.hex_bb.Thm_GreedyUniformity_sqrt_k_le_sqrt_log_order_div_sqrt_log_two
-- name    : GreedyUniformity.sqrt_k_le_sqrt_log_order_div_sqrt_log_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:41:01.332175+00:00
-- url     : https://prove2.me/theorems/e6bb29f0-8e0d-5571-940f-28a2ebf15803
-- title:
--   Greedy Uniformity: sqrt k le sqrt log order div sqrt log two
-- statement:
--   The Greedy Uniformity construction uses the sqrt k le sqrt log order div sqrt log two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L34-L64
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L34-L64

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.sqrt_k_le_sqrt_log_order_div_sqrt_log_two
    {k : ℕ} (hk : 0 < k) :
    Real.sqrt (k : ℝ) ≤
      Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
        Real.sqrt (Real.log 2) := by sorry

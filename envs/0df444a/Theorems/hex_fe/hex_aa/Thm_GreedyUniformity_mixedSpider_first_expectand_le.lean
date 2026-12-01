-- Prove2me | Theorems.hex_fe.hex_aa.Thm_GreedyUniformity_mixedSpider_first_expectand_le
-- name    : GreedyUniformity.mixedSpider_first_expectand_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:40:26.094625+00:00
-- url     : https://prove2.me/theorems/feaa7477-44d5-5dca-94b4-c1bd95683d15
-- title:
--   Greedy Uniformity: mixed Spider first expectand le
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider first expectand le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L39-L81
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L39-L81

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_first_expectand_le
    {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    mixedSpiderW k j ^ 2 /
        (mixedSpiderA k ^ 2 *
          (mixedSpiderA k + mixedSpiderW k j)) ≤
      2 * mixedSpiderW k j ^ 2 / (2 ^ k : ℚ) ^ 3 := by sorry

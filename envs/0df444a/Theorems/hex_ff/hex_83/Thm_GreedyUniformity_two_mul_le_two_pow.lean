-- Prove2me | Theorems.hex_ff.hex_83.Thm_GreedyUniformity_two_mul_le_two_pow
-- name    : GreedyUniformity.two_mul_le_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:40:25.981747+00:00
-- url     : https://prove2.me/theorems/ff83e1f4-c0df-57fd-8b2c-f99fb5ce2910
-- title:
--   Greedy Uniformity: two mul le two pow
-- statement:
--   For k>=1, the tuned parameter satisfies 2k <= 2^k.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L13-L25
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L13-L25

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.two_mul_le_two_pow {k : ℕ} (hk : 0 < k) :
    2 * k ≤ 2 ^ k := by sorry

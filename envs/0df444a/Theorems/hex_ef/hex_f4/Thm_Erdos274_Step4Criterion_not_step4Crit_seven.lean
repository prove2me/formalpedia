-- Prove2me | Theorems.hex_ef.hex_f4.Thm_Erdos274_Step4Criterion_not_step4Crit_seven
-- name    : Erdos274.Step4Criterion.not_step4Crit_seven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:19.534341+00:00
-- url     : https://prove2.me/theorems/eff40c3e-620a-4bbb-ac80-1d7cedab27fe
-- title:
--   Step4 Criterion: not step4 Crit seven
-- statement:
--   **The criterion fails at `7`**: `Π₇ = 15/4` and `S₇ = 1/8 + 1/729 + 1/15625`, so
--   `Π₇·(S₇ + 1/6) ≈ 1.099`.  The term `2^{-ord₇ 2} = 1/8` alone costs `15/32`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L463-L465
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L463-L465

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder

theorem Erdos274.Step4Criterion.not_step4Crit_seven : ¬ step4Crit 7 := by sorry

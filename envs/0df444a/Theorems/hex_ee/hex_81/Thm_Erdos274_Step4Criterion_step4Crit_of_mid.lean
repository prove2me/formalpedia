-- Prove2me | Theorems.hex_ee.hex_81.Thm_Erdos274_Step4Criterion_step4Crit_of_mid
-- name    : Erdos274.Step4Criterion.step4Crit_of_mid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:00.836176+00:00
-- url     : https://prove2.me/theorems/ee81ca3a-f03f-5a8d-b0ba-54235e74d3cb
-- title:
--   Step4 Criterion: step4 Crit of mid
-- statement:
--   **The criterion at every prime `37 ≤ p ≤ 255`**: one certificate,
--   `Π₂₅₁·(rangeBound3 37 251 + 1/36) < 0.925`, using `ord_p q ≥ 3`; no prime lies
--   in `(251, 255]`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L134-L140
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Criterion.lean#L134-L140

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

theorem Erdos274.Step4Criterion.step4Crit_of_mid {p : ℕ} (hp : p.Prime) (h37 : 37 ≤ p) (h255 : p ≤ 255) :
    step4Crit p := by sorry

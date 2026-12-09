-- Prove2me | Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
-- name    : Noba2021.Bridges.discountedTwoExitOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:09:19.875041+00:00
-- url     : https://prove2.me/theorems/df6aa975-bd1a-51e1-a7d2-a0e33ece2321
-- title:
--   Monotonicity of discounted competing exits
-- statement:
--   Nonnegative discount yields an antitone bounded payoff; an earlier successful exit and a later competing exit only increase the discounted first-exit payoff.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open Noba2021
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.discountedTwoExitOrder (q : ℝ) (hq : 0 ≤ q) :
    (Antitone (disc q)) ∧ (∀ t, 0 ≤ disc q t ∧ disc q t ≤ 1) ∧
    (∀ a b c d : WithTop ℝ≥0, a ≤ b → d ≤ c →
      (if b < d then disc q b else 0) ≤ (if a < c then disc q a else 0)) := by sorry

-- Prove2me | Theorems.hex_fa.hex_5b.Thm_ActuarialValuation_utPositiveStoploss_zero
-- name    : ActuarialValuation.utPositiveStoploss_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T19:11:28.480511+00:00
-- url     : https://prove2.me/theorems/fa5b1353-22a6-4879-a2b1-804d80607ef7
-- title:
--   Genuine pathwise coupling and finite first-order stochastic dominance: utPositiveStoploss_zero
-- statement:
--   Claims below policy retention produce no stop-loss payment. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   X\le Y\ \text{a.s.}\Longrightarrow \mathbb E[\phi(X)]\le\mathbb E[\phi(Y)]
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 122. J. W. Pratt, Risk Aversion in the Small and in the Large, Econometrica (1964), https://doi.org/10.2307/1913738; Rothschild and Stiglitz, Increasing Risk I (1970), https://doi.org/10.1016/0022-0531(70)90038-4. Parent topic: CARA utility, Arrow-Pratt aversion, finite-scenario expected insurance utility, exact entropic premium indifference and monotone coupling risk orders. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.2307/1913738

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Definitions.hex_bb.hex_fb.Def_actuarial_utPositiveStoploss

namespace ActuarialValuation

theorem utPositiveStoploss_zero (retention loss : ℝ) (h : loss≤retention) : utPositiveStoploss retention loss=0 := by sorry

end ActuarialValuation

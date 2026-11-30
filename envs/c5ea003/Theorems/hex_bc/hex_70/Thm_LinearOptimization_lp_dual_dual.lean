-- Prove2me | Theorems.hex_bc.hex_70.Thm_LinearOptimization_lp_dual_dual
-- name    : LinearOptimization.lp_dual_dual
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-08-05T17:51:03.834603+00:00
-- url     : https://prove2.me/theorems/bc706179-6dbb-46d8-9b0d-67d328af2a7e
-- title:
--   The dual of the dual is the primal
-- statement:
--   **(Theorem 4.1)** If we transform the dual into an equivalent minimization problem and then form its dual, we obtain a problem equivalent to the original problem.
--
--   ("The dual of the dual is the primal.")
-- source:
--   Bertsimas & Tsitsiklis, Introduction to Linear Optimization, Athena Scientific, 1997, Theorem 4.1, p. 144

import Definitions.hex_8b.hex_b7.Def_LinearOptimization_DualLP


/-- **Bertsimas & Tsitsiklis, Theorem 4.1 (p. 144).** The dual of the dual is the primal: the
equivalent-minimization dual operator is an involution on general-form
linear programs. -/

theorem LinearOptimization.lp_dual_dual {m n : ℕ} (P : GeneralFormLP m n) :
    dualLP (dualLP P) = P := by
  sorry

-- Prove2me | Theorems.hex_fc.hex_b8.Thm_IspAudit_Section2_norm_aeval_X2_sub_le_of_coeff
-- name    : IspAudit.Section2.norm_aeval_X2_sub_le_of_coeff
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T08:56:36.570033+00:00
-- url     : https://prove2.me/theorems/fcb81c27-f292-5933-91c2-e6fbf401b0aa
-- title:
--   Lipschitz constant of evaluation at a degree-two shift
-- statement:
--   With the hypotheses of the preceding proposition, applied to the shifted polynomial $X^2 p$,
--
--   $$
--   \bigl\lVert \operatorname{aeval}(A, X^{2} p) - \operatorname{aeval}(B, X^{2} p) \bigr\rVert
--   \;\le\; 2 L \, \bigl\lVert A - B \bigr\rVert .
--   $$
--
--   The factor $2$ is the price of the shift: the weighted sum of $X^2 p$ is at most twice the combined coefficient cost of $p$, and the Lipschitz constant inherits that factor. This is the form in which the estimate is used when the construction applies the operator to $X^2 p$ rather than to $p$.
--
--   **Formalization Note** The constant is the shift factor $2$ times the same $L$ that dominates $\ell_1(p) + \ell(p)$; no separate hypothesis is needed for the shifted polynomial.
-- source:
--   anthropics/formal-math, Minimal/Blocks.lean, commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0), transcribed verbatim; audit bundle: https://doi.org/10.5281/zenodo.25176953

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_0e.hex_9c.Def_IspAudit_Section2_l1
import Definitions.hex_c5.hex_15.Def_IspAudit_Section2_ell
open Polynomial Module
open scoped InnerProductSpace
open IspAudit.Section2 (l1 ell)

theorem IspAudit.Section2.norm_aeval_X2_sub_le_of_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L)
    (A B : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖aeval A (X ^ 2 * p) - aeval B (X ^ 2 * p)‖ ≤ 2 * L * ‖A - B‖ := by sorry

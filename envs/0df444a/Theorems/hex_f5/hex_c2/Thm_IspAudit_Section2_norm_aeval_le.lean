-- Prove2me | Theorems.hex_f5.hex_c2.Thm_IspAudit_Section2_norm_aeval_le
-- name    : IspAudit.Section2.norm_aeval_le
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T08:56:38.442486+00:00
-- url     : https://prove2.me/theorems/f5c222f3-53eb-5af4-ac69-7ea3320d7056
-- title:
--   Operator norm of a polynomial of a contraction
-- statement:
--   Let $E$ be a normed complex vector space, let $A \in \mathcal{L}(E)$ satisfy $\|A\| \le 1$, and let $p \in \mathbb{C}[X]$. Writing $\operatorname{aeval}(A,p) = \sum_j p_j A^{j}$ for the evaluation of $p$ at $A$, this proposition states
--
--   $$
--   \bigl\lVert \operatorname{aeval}(A,p) \bigr\rVert \;\le\; \ell_1(p) .
--   $$
--
--   The operator norm of a polynomial of a contraction is therefore bounded by the plain sum of the absolute values of the coefficients. This is the basic estimate of the development: the coefficient sum is the crude cost, and the degree weight in $\ell$ is the refinement that pays for the degrees of the monomials.
--
--   **Formalization Note** `aeval` is Mathlib's evaluation of a polynomial at an algebra homomorphism; for an operator $A$ it is the ring homomorphism sending $X$ to $A$. The right-hand side is the coefficient sum defined alongside this card.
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
open Polynomial Module
open scoped InnerProductSpace
open IspAudit.Section2 (l1)

theorem IspAudit.Section2.norm_aeval_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (p : ℂ[X]) : ‖aeval A p‖ ≤ l1 p := by sorry

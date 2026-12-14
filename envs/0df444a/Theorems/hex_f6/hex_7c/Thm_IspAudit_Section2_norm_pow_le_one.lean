-- Prove2me | Theorems.hex_f6.hex_7c.Thm_IspAudit_Section2_norm_pow_le_one
-- name    : IspAudit.Section2.norm_pow_le_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T08:56:30.79136+00:00
-- url     : https://prove2.me/theorems/f67c436b-456f-51cb-bf8f-abe721f34a53
-- title:
--   Powers of a contraction are contractions
-- statement:
--   Let $E$ be a normed complex vector space, let $A \in \mathcal{L}(E)$ be a bounded linear operator with $\|A\| \le 1$, and let $j \in \mathbb{N}$. Then
--
--   $$
--   \bigl\lVert A^{j} \bigr\rVert \;\le\; 1 .
--   $$
--
--   Every power of a contraction is again a contraction. This is the standing hypothesis of the development: the estimates that follow compare the norm of a polynomial of $A$ with the norm of the polynomial itself, and they are not available unless the powers of $A$ do not grow.
--
--   **Formalization Note** The operator norm is taken in the space of continuous linear maps $E \to E$. The statement ranges over an arbitrary normed complex vector space and an arbitrary natural number $j$, and includes $j = 0$.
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
open Polynomial Module
open scoped InnerProductSpace

theorem IspAudit.Section2.norm_pow_le_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (j : ℕ) : ‖A ^ j‖ ≤ 1 := by sorry

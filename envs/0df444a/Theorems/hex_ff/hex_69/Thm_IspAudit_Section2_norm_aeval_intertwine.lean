-- Prove2me | Theorems.hex_ff.hex_69.Thm_IspAudit_Section2_norm_aeval_intertwine
-- name    : IspAudit.Section2.norm_aeval_intertwine
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-14T08:56:34.865782+00:00
-- url     : https://prove2.me/theorems/ff69cf6a-a5b2-5010-b4bc-877e79eae8f3
-- title:
--   Polynomial evaluation of an intertwining defect
-- statement:
--   With the hypotheses of the preceding estimate, and $p \in \mathbb{C}[X]$,
--
--   $$
--   \bigl\lVert \operatorname{aeval}(A,p) \circ W - W \circ \operatorname{aeval}(B,p) \bigr\rVert
--   \;\le\; \ell(p) \, \bigl\lVert A \circ W - W \circ B \bigr\rVert .
--   $$
--
--   The polynomial evaluation of an intertwining defect is bounded by the degree-weighted coefficient sum $\ell(p)$ times the size of the defect. Where the previous proposition counted iterations, this one counts the degree of the polynomial: the weight $j$ in $\ell(p)$ is exactly the number of times the first-order defect is picked up by the monomial $X^{j}$.
--
--   The bound is the one a reach condition needs, because such a condition is stated for a polynomial of an operator rather than for a power of it.
--
--   **Formalization Note** The constant is $\ell(p)$ and not $\ell_1(p)$: the extra weight is what the termwise estimate acquires from the $j$-fold occurrence of the defect.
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
import Definitions.hex_c5.hex_15.Def_IspAudit_Section2_ell
open Polynomial Module
open scoped InnerProductSpace
open IspAudit.Section2 (ell)

theorem IspAudit.Section2.norm_aeval_intertwine {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval A p ∘L W - W ∘L aeval B p‖ ≤ ell p * ‖A ∘L W - W ∘L B‖ := by sorry

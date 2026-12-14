-- Prove2me | Theorems.hex_e1.hex_5d.Thm_SteeringCondExp_lemma_25
-- name    : SteeringCondExp.lemma_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:11.149521+00:00
-- url     : https://prove2.me/theorems/e15d6acd-6b8b-5531-a83f-28d43c1eb197
-- title:
--   Lemma 25 — the identity $c-b^2=\sum_iU_{\lambda_i1-b}(b_i)$
-- statement:
--   Let $b_1,\dots,b_n\in N$ (a JB-algebra) satisfy $\sum_ib_i=1$, let $\lambda_1,\dots,\lambda_n\in\mathbb R$, and set $b=\sum_i\lambda_ib_i$, $c=\sum_i\lambda_i^2b_i$ (52). Then
--   $$c-b^2=\sum_{i=1}^nU_{\lambda_i1-b}(b_i).$$
--
--   Differences from the source: none.
-- source:
--   arXiv:2608.10783v1, Lemma 25, p. 20 (PDF page 20)

import Mathlib
import Definitions.hex_71.hex_b0.Def_SteeringCondExp_JBAlgebra

open SteeringCondExp.JB SteeringCondExp.JB.JBAlgebra

namespace SteeringCondExp

/-- Lemma 25 (arXiv:2608.10783v1, p. 20): if `b_1, …, b_n ∈ N` satisfy `Σ_i b_i = 1`,
`λ_i ∈ ℝ`, `b = Σ_i λ_i b_i` and `c = Σ_i λ_i² b_i` (Eq. (52)), then
`c − b² = Σ_i U_{λ_i 1 − b}(b_i)`. -/
theorem lemma_25 {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [JBAlgebra N] (n : ℕ) (bs : Fin n → N) (hsum : ∑ i, bs i = jbone) (lam : Fin n → ℝ) :
    let b : N := ∑ i, lam i • bs i
    let c : N := ∑ i, (lam i ^ 2) • bs i
    c - jbmul b b = ∑ i, U (lam i • (jbone : N) - b) (bs i) := by sorry

end SteeringCondExp

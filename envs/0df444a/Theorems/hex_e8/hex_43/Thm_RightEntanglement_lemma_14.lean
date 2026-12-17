-- Prove2me | Theorems.hex_e8.hex_43.Thm_RightEntanglement_lemma_14
-- name    : RightEntanglement.lemma_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:09.254905+00:00
-- url     : https://prove2.me/theorems/e8430ca5-9006-5ef5-abd8-a1560fe7a53e
-- title:
--   Lemma 14 — weighted component matching: $\sum_S E=\sum_T F$, a projection commuting with $D$
-- statement:
--   Let $D>0$ be positive definite on a finite-dimensional Hilbert space $\mathbb C^\iota$, let $\{E_\alpha\}_{\alpha\in A}$ and $\{F_\beta\}_{\beta\in B}$ be POVMs (finite outcome sets) on it, and $S\subseteq A$, $T\subseteq B$. Suppose $E_\alpha DF_\beta=0$ whenever ($\alpha\in S$, $\beta\notin T$) or ($\alpha\notin S$, $\beta\in T$). Then $\sum_{\alpha\in S}E_\alpha=\sum_{\beta\in T}F_\beta=:P$, and $P$ is an orthogonal projection commuting with $D$.
--
--   Differences from the source:
--   - encoding: a finite-dimensional Hilbert space and POVMs on it → ℂ^ι for a finite type ι with matrices; POVMs with finite outcome sets; projection as `IsStarProjection`; reason: every finite-dimensional Hilbert space is ℂ^n; the paper's POVMs have finite outcome sets
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Lemma 14, p. 20

import Definitions.hex_b3.hex_c2.Def_RightEntanglement_Games

open scoped ComplexOrder

namespace RightEntanglement

/-- Lemma 14 (weighted component matching), arXiv:2610.06512v1, p. 20. Let `D > 0` (positive
definite) on the finite-dimensional Hilbert space `ℂ^ι`, let `{E_α}_{α ∈ A}`, `{F_β}_{β ∈ B}` be
POVMs on it and `S ⊆ A`, `T ⊆ B`. If `E_α D F_β = 0` whenever `α ∈ S, β ∉ T` or `α ∉ S, β ∈ T`, then
`∑_{α ∈ S} E_α = ∑_{β ∈ T} F_β =: P`, and `P` is a projection commuting with `D`. -/
theorem lemma_14 {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    (D : Matrix ι ι ℂ) (hD : D.PosDef) (E : α → Matrix ι ι ℂ) (F : β → Matrix ι ι ℂ)
    (hE : IsPOVM E) (hF : IsPOVM F) (S : Finset α) (T : Finset β)
    (h : ∀ a b, (a ∈ S ∧ b ∉ T) ∨ (a ∉ S ∧ b ∈ T) → E a * D * F b = 0) :
    ∑ a ∈ S, E a = ∑ b ∈ T, F b ∧ IsStarProjection (∑ a ∈ S, E a) ∧
      Commute (∑ a ∈ S, E a) D := by sorry

end RightEntanglement

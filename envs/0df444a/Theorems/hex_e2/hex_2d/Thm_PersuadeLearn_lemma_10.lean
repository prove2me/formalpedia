-- Prove2me | Theorems.hex_e2.hex_2d.Thm_PersuadeLearn_lemma_10
-- name    : PersuadeLearn.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:35.891514+00:00
-- url     : https://prove2.me/theorems/e22d0d81-b1d4-564b-b3c2-2848b22425df
-- title:
--   Lemma 10 — the random-walk kernel preserves domination
-- statement:
--   Let $\sigma$ represent the random walk on the grid $\Gamma$ and let $\mu,\psi$ be positive finite measures supported on $\Gamma$ with $\psi\preceq_D\mu$. Then $\sigma\circ\psi\preceq_D\sigma\circ\mu$.
--
--   Differences from the source:
--   - encoding: μ, ψ ∈ Δ(Γ) positive measures on Γ → finite measures supported on the grid points; reason: "positive measures" in the lemma
--   - encoding: random-walk kernel σ defined on Γ → any probability kernel on [0,1] with the random-walk values on Γ; reason: the walk never leaves Γ, so nothing depends on the values off Γ
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Lemma 10, p. 25 (PDF 25)

import Mathlib
import Definitions.hex_d8.hex_1f.Def_PersuadeLearn_Domination
import Definitions.hex_e5.hex_d9.Def_PersuadeLearn_Grid

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Lemma 10 (arXiv:2407.13964v1, Lemma 10, p. 25 (PDF 25)). Let `σ` be a random walk kernel on
the grid `Γ` and `μ, ψ` positive (finite) measures on `Γ` with `ψ ⪯_D μ`. Then
`σ ∘ ψ ⪯_D σ ∘ μ`.

**Formalization Note.** "`μ, ψ ∈ Δ(Γ)` positive measures on `Γ`" means finite measures supported
on the grid points, not probability measures. Since `ψ, μ` live on `Γ`, the statement depends on
`σ` only through its values on `Γ`. -/
theorem lemma_10 (Γ : Grid) (hΓ : Γ.WF) (σ : Kernel Belief Belief) (hσ : IsRandomWalkKernel Γ σ)
    (μ ψ : Measure Belief) [IsFiniteMeasure μ] [IsFiniteMeasure ψ] (hμ : μ Γ.ptsᶜ = 0)
    (hψ : ψ Γ.ptsᶜ = 0) (h : DomLE ψ μ) : DomLE (ψ.bind σ) (μ.bind σ) := by sorry

end PersuadeLearn

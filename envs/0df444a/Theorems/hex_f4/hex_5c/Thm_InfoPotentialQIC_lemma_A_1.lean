-- Prove2me | Theorems.hex_f4.hex_5c.Thm_InfoPotentialQIC_lemma_A_1
-- name    : InfoPotentialQIC.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:21.270559+00:00
-- url     : https://prove2.me/theorems/f45c4050-2ad8-5aa0-bae0-89e9878fa18a
-- title:
--   Lemma A.1 — trace-norm continuity of $F_u$
-- statement:
--   Let $\rho,\sigma,\tilde\rho,\tilde\sigma$ be density operators on the same finite-dimensional space with $\rho\preceq6\sigma$ and $\tilde\rho\preceq6\tilde\sigma$. For every $u\in[1,2]$,
--   $$|F_u(\rho,\sigma)-F_u(\tilde\rho,\tilde\sigma)|\le24\|\rho-\tilde\rho\|_1+40\|\sigma-\tilde\sigma\|_1 .$$
--   The two pairs need not have the same support.
--
--   Differences from the source: none.
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma A.1, p. 27

import Mathlib
import Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma A.1, p. 27. Let `ρ, σ, ρ̃, σ̃` be density operators on
the same finite-dimensional space with `ρ ⪯ 6σ` and `ρ̃ ⪯ 6σ̃`. For every `u ∈ [1, 2]`,
`|F_u(ρ, σ) − F_u(ρ̃, σ̃)| ≤ 24‖ρ − ρ̃‖₁ + 40‖σ − σ̃‖₁`. The two pairs need not have the same
support. -/
theorem lemma_A_1 {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ ρ' σ' : Matrix ι ι ℂ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) (hρ' : IsDensity ρ') (hσ' : IsDensity σ')
    (h₁ : LoewnerLE ρ ((6 : ℂ) • σ)) (h₂ : LoewnerLE ρ' ((6 : ℂ) • σ'))
    (u : ℝ) (hu : u ∈ Set.Icc (1 : ℝ) 2) :
    |Fu u ρ σ - Fu u ρ' σ'| ≤ 24 * traceNorm (ρ - ρ') + 40 * traceNorm (σ - σ') := by sorry

end InfoPotentialQIC

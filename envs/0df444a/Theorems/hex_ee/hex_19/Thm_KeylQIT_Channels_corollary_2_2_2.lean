-- Prove2me | Theorems.hex_ee.hex_19.Thm_KeylQIT_Channels_corollary_2_2_2
-- name    : KeylQIT.Channels.corollary_2_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:18:49.937908+00:00
-- url     : https://prove2.me/theorems/ee199866-e633-539a-b854-4927cab03baf
-- title:
--   Corollary 2.2.2 — every density operator is the partial trace of a pure state on $H\otimes H'$
-- statement:
--   Let $H$ be a finite-dimensional Hilbert space and $\rho$ a density operator on $H$ (a state of $B(H)$). Then there are a finite-dimensional Hilbert space $H'$ and a unit vector $\Psi\in H\otimes H'$ such that $\operatorname{tr}_{H'}|\Psi\rangle\langle\Psi|=\rho$.
--
--   Differences from the source:
--   - encoding: state ρ ∈ B*(H); pure state Ψ on H ⊗ H′ → ρ a positive semidefinite matrix of trace 1; Ψ a unit vector of ℂ^(n × n′), the pure state being |Ψ⟩⟨Ψ|; reason: the book identifies states of B(H) with density operators (p. 13) and pure states with unit vectors (it writes tr_{H′}|Ψ⟩⟨Ψ|); same instances
--   - encoding: finite-dimensional Hilbert spaces H, K, … (p. 12: "we can choose H = C^d") → ℂ^n for a finite index type n (Fintype n); H ⊗ K = ℂ^(n × m); operators are matrices, V* is the conjugate transpose; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n; same instances
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Corollary 2.2.2, p. 16

import Mathlib
import Definitions.hex_0e.hex_f1.Def_KeylQIT_Channels_partialTrace
import Definitions.hex_b5.hex_78.Def_KeylQIT_Channels_IsDensityOperator

open scoped Matrix

namespace KeylQIT.Channels

/-- **Corollary 2.2.2 (purification)**, Keyl, arXiv:quant-ph/0202122v1, p. 16. Every density
operator `ρ` on `H = ℂ^n` is the restriction of a pure state: there are a finite-dimensional
Hilbert space `H' = ℂ^{n'}` and a unit vector `Ψ ∈ H ⊗ H'` with `tr_{H'} |Ψ⟩⟨Ψ| = ρ`. -/
theorem corollary_2_2_2 {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : IsDensityOperator ρ) :
    ∃ (n' : Type) (_ : Fintype n') (Ψ : n × n' → ℂ),
      star Ψ ⬝ᵥ Ψ = 1 ∧ partialTrace (ketbra Ψ) = ρ := by sorry

end KeylQIT.Channels

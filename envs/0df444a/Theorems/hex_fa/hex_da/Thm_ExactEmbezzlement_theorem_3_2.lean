-- Prove2me | Theorems.hex_fa.hex_da.Thm_ExactEmbezzlement_theorem_3_2
-- name    : ExactEmbezzlement.theorem_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:57.498439+00:00
-- url     : https://prove2.me/theorems/fada7785-39d6-5e6b-8678-b23e31b4178d
-- title:
--   Theorem 3.2 — the unique quasi-free state on $\mathcal O_d$
-- statement:
--   There is a unique state $s$ on $\mathcal O_d$ such that
--   $$s(v_ixv_j^*)=\delta_{ij}\,\alpha_i^2\,s(x)\qquad(x\in\mathcal O_d,\ 0\le i,j\le d-1).$$
--   Moreover, if $(R,\psi)$ is a monopartite exact embezzlement protocol for $\varphi$ in $(M,H)$ whose marginal $\omega$ is faithful on $M$, then the unital $*$-homomorphism $\pi:\mathcal O_d\to M$ with $\pi(v_j)=V_j=PR_{j0}^*P$ satisfies $s(x)=\langle\pi(x)\psi,\psi\rangle$ for all $x$.
--
--   So every faithful monopartite protocol induces the same state on the Cuntz algebra.
--
--   Differences from the source:
--   - encoding: the Cuntz algebra O_d → every unital C*-algebra A with Cuntz generators v having the universal property for targets in the universe of A and of H (`IsCuntzAlgebra`); reason: all such algebras are isomorphic to O_d; existence is `cuntz_algebra_exists`
--   - encoding: the unital *-homomorphism π : O_d → M given by π(v_j) = V_j → some unital *-homomorphism π : A → B(H) with values in M and π(v_j) = V_j; reason: such π exists by universality and Lemma 2.6(3), and is unique
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Theorem 3.2, p. 19 (PDF page 19)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_1e.hex_2a.Def_ExactEmbezzlement_Cuntz

open scoped InnerProductSpace

namespace ExactEmbezzlement

universe u

/-- Theorem 3.2 (arXiv:2605.22713v2, p. 19), for every presentation `(A, v)` of `O_d` by its
universal property: there is a unique state `s` on `A` with `s(v_i x v_j^*) = δ_ij α_i² s(x)` for
all `x`; and for every monopartite protocol `(R, ψ)` in `(M, H)` with faithful marginal on `M`,
the unital `*`-homomorphism `π : A → M` with `π(v_j) = V_j = P R_{j0}^* P` satisfies
`s(x) = ⟨π(x)ψ, ψ⟩` for all `x`. -/
theorem theorem_3_2 {d : ℕ} (φ : SchmidtState d) (A : Type u) [CStarAlgebra A] (v : Fin d → A)
    (hA : IsCuntzAlgebra A v) :
    ∃ s : A →ₗ[ℂ] ℂ,
      (IsState s ∧ ∀ i j x, s (v i * x * star (v j)) =
        if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * s x else 0) ∧
      (∀ s' : A →ₗ[ℂ] ℂ, (IsState s' ∧ ∀ i j x, s' (v i * x * star (v j)) =
        if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * s' x else 0) → s' = s) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : VonNeumannAlgebra H) (R : BlockMat d H) (ψ : H),
        IsMonopartite M φ R ψ → IsFaithful (M : Set (H →L[ℂ] H)) ψ →
        ∃ π : A →⋆ₐ[ℂ] (H →L[ℂ] H), (∀ x, π x ∈ M) ∧
          (∀ j, π (v j) = supportProj (M : Set (H →L[ℂ] H)) ψ * star (R j φ.zero) *
            supportProj (M : Set (H →L[ℂ] H)) ψ) ∧
          ∀ x, s x = marginal ψ (π x) := by sorry

end ExactEmbezzlement

-- Prove2me | Theorems.hex_f0.hex_8e.Thm_EisertEntQIT_SchmidtMeasure_proposition_2_17
-- name    : EisertEntQIT.SchmidtMeasure.proposition_2_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:06:24.123491+00:00
-- url     : https://prove2.me/theorems/f08e2001-9816-5f74-b387-589b48ee45fc
-- title:
--   Proposition 2.17 — the Schmidt measure $E_S$ is an entanglement monotone
-- statement:
--   Let $\mathcal H=\mathcal H_{A_1}\otimes\cdots\otimes\mathcal H_{A_N}$ with finite-dimensional local spaces, and let $E_S$ be the Schmidt measure: $E_S(|\psi\rangle\langle\psi|)=\log_2 r$ with $r$ the minimal number of product terms of $\psi$ (Eqs. (2.129)-(2.130)), extended to all states by the convex roof (Eq. (2.131)). Then $E_S$ is an entanglement monotone:
--   (i) $E_S(\sigma)\ge0$ for every state $\sigma$, and $E_S(\sigma)=0$ if $\sigma$ is fully separable;
--   (ii) $E_S(\sum_ip_i\sigma_i)\le\sum_ip_iE_S(\sigma_i)$ for states $\sigma_i$ and probability weights $p_i$;
--   (iii) if one of the parties $A_k$ performs a (partly selective) local generalized measurement on a state $\sigma$, with Kraus operators $A_{ij}$ on $\mathcal H_{A_k}$, $\sum_{i,j}A_{ij}^\dagger A_{ij}=\mathbb 1$, leading to final states $\sigma_i=\sum_j(A_{ij}\otimes\mathbb 1)\sigma(A_{ij}\otimes\mathbb 1)^\dagger/p_i$ with probabilities $p_i$, then $E_S(\sigma)\ge\sum_ip_iE_S(\sigma_i)$.
--
--   Differences from the source:
--   - encoding: H_{A_k} = ℂ^{d_k} → local computational basis an arbitrary finite type ι k; reason: ℂ^{d} is the functions on a d-element type; the same instances
--   - reading: E_S(σ) = min Σ_i λ_i E_S(|ψ_i⟩⟨ψ_i|) over decompositions (2.132) (Eq. (2.131)) → E_S(σ) = sInf of the same value set over finite pure-state decompositions; reason: the book writes min; the definition takes the infimum without asserting attainment, which equals the minimum whenever it exists
--   - encoding: a partly selective measurement leading to σ_1, …, σ_K → outcomes Fin K, Kraus operators Fin J per outcome (one J for all outcomes); reason: an outcome with fewer Kraus operators is padded with zero operators, which change neither p_i nor σ_i
--   - encoding: final states σ_i for the outcomes that occur → postState is the zero matrix when p_i = 0, and the sum runs over all outcomes; reason: an outcome with p_i = 0 enters with weight 0, so the sum is the book's
--   - generalization: the N-partite system of §2.3 with N ≥ 2 parties (multi-partite; k-splits with k = 2, …, N, pp. 43-44) → every N ∈ ℕ, including N = 0 and N = 1; reason: the N ≥ 2 instances are the book's statement; for N ≤ 1 every vector is a product vector, so every Schmidt measure involved is 0
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 2.17, p. 45

import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic

open Matrix
open scoped ComplexOrder

namespace EisertEntQIT.SchmidtMeasure

/-- **Proposition 2.17** (p. 45). On `H = H_{A_1} ⊗ … ⊗ H_{A_N}` (finite local bases `ι k`), the
Schmidt measure `E_S` (the convex roof of `log₂` of the minimal number of product terms) is an
entanglement monotone: (i) `E_S ≥ 0` on states and `E_S(σ) = 0` for fully separable `σ`;
(ii) `E_S` is convex on states; (iii) for every party `A_k`, every state `σ` and every (partly
selective) local generalized measurement of `A_k` with outcome probabilities `p_i` and final
states `σ_i`, `E_S(σ) ≥ Σ_i p_i E_S(σ_i)`. -/
theorem proposition_2_17 {N : ℕ} (ι : Fin N → Type*) [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] :
    IsEntanglementMonotone (schmidtMeasure (ι := ι)) := by sorry

end EisertEntQIT.SchmidtMeasure

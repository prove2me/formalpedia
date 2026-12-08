-- Prove2me | Theorems.hex_fa.hex_7e.Thm_FurrerMinMax_lemma_10
-- name    : FurrerMinMax.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:22.186267+00:00
-- url     : https://prove2.me/theorems/fa7e94ac-7219-535e-badf-8e35547c582c
-- title:
--   Lemma 10: $\Lambda(\rho|\sigma)=\lim_k\Lambda(\rho^k|\sigma^k)$ and attainment of (5) (corrected: $k\to\infty$)
-- statement:
--   For $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$ and $\sigma_B\in\mathcal S(H_B)$ (separable spaces), projected states $\rho^k_{AB}$ relative to a generator $(P^A_k,P^B_k)$ and $\sigma^k_B=P^B_k\sigma_BP^B_k$:
--   $$\Lambda(\rho_{AB}|\sigma_B)=\lim_{k\to\infty}\Lambda(\rho^k_{AB}|\sigma^k_B)\qquad\text{(B3) in }[0,\infty],$$
--   and the infimum in Eq. (5) is attained if $\Lambda(\rho_{AB}|\sigma_B)$ is finite: there is a real $\lambda$ with $\lambda\,\mathrm{id}_A\otimes\sigma_B\ge\rho_{AB}$ and $\Lambda(\rho_{AB}|\sigma_B)=\lambda$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - correction: convergence in the weak/strong operator topology defined with lim_{k→0} (p. 3) → limits as k → ∞ (WOTTendsto, SOTTendsto use Filter.atTop); reason: typo: the sequences are indexed by k ∈ ℕ, p. 4 says "as k → ∞" and Proposition 1 writes lim_{k→∞}; a limit k → 0 of a sequence is meaningless
--   - encoding: Λ(ρ|σ) = inf{λ ∈ ℝ | λ id_A ⊗ σ ≥ ρ} → infimum of max(λ, 0) in [0, ∞]; reason: identical unless ρ = σ = 0, where the real infimum is −∞ and −log Λ is undefined in the source; then Λ = 0 and H_min = +∞
-- source:
--   arXiv:1004.1386v2, Lemma 10, p. 14

import Mathlib
import Definitions.hex_79.hex_04.Def_FurrerMinMax_Entropies

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 10 (arXiv:1004.1386v2, p. 14). For `ρ_AB ∈ S(H_A ⊗ H_B)`, `σ_B ∈ S(H_B)`, projected states
`ρ^k_AB` relative to a generator `(P_k^A, P_k^B)` and `σ^k_B = P_k^B σ_B P_k^B`:
`Λ(ρ_AB|σ_B) = lim_{k→∞} Λ(ρ^k_AB|σ^k_B)` in `[0, ∞]` (B3), and the infimum in Eq. (5) is attained
if `Λ(ρ_AB|σ_B)` is finite. -/
theorem lemma_10 {α β : Type*} [Countable α] [Countable β] (ρ : Op (α × β)) (hρ : IsState ρ)
    (σ : Op β) (hσ : IsState σ) (PA : ℕ → Op α) (PB : ℕ → Op β) (hG : IsGenerator PA PB) :
    Tendsto (fun k => Lam (projState PA PB ρ k) (PB k * σ * PB k)) atTop (𝓝 (Lam ρ σ)) ∧
    (Lam ρ σ ≠ ⊤ →
      ∃ l : ℝ, ρ ≤ (l : ℂ) • kron (1 : Op α) σ ∧ Lam ρ σ = ENNReal.ofReal l) := by sorry

end FurrerMinMax

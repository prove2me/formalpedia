-- Prove2me | Theorems.hex_f8.hex_97.Thm_FurrerMinMax_proposition_1
-- name    : FurrerMinMax.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:39.535018+00:00
-- url     : https://prove2.me/theorems/f897894f-5763-5d5d-b7fb-16682884f01d
-- title:
--   Proposition 1: $H_{\min}$ and $H_{\max}$ are limits of the entropies of (normalized) projected states, with attainment (corrected: attainment of (2) via (6); $k\to\infty$)
-- statement:
--   Let $H_A,H_B$ be separable, $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$, $(P^A_k,P^B_k)$ a generator of projected states, $\rho^k_{AB}=(P^A_k\otimes P^B_k)\rho_{AB}(P^A_k\otimes P^B_k)$ the projected states and $\hat\rho^k_{AB}=\rho^k_{AB}/\operatorname{tr}\rho^k_{AB}$ the normalized projected states. Let $\sigma_B\in\mathcal S(H_B)$, $\sigma^k_B=P^B_k\sigma_BP^B_k$, $\hat\sigma^k_B=\sigma^k_B/\operatorname{tr}\sigma^k_B$, and let $B_k$ denote the restriction of system $B$ to the range $U^B_k$ of $P^B_k$. All limits are $k\to\infty$ in $[-\infty,+\infty]$; log is binary.
--
--   (9) $H_{\min}(\rho_{AB}|\sigma_B)=\lim_kH_{\min}(\rho^k_{AB}|\sigma^k_B)=\lim_kH_{\min}(\hat\rho^k_{AB}|\hat\sigma^k_B)$, and the infimum in (1) is attained if $H_{\min}(\rho_{AB}|\sigma_B)$ is finite: there is a real $\lambda'$ with $\lambda'\,\mathrm{id}_A\otimes\sigma_B\ge\rho_{AB}$ and $H_{\min}(\rho_{AB}|\sigma_B)=-\log\lambda'$.
--
--   (10) $H_{\min}(\rho_{AB}|B)=\lim_kH_{\min}(\rho^k_{AB}|B_k)=\lim_kH_{\min}(\hat\rho^k_{AB}|B_k)$, and if $H_{\min}(\rho_{AB}|B)$ is finite the optimum is attained: some $\tilde\sigma_B\in\tau_1^+(H_B)$ has $\mathrm{id}_A\otimes\tilde\sigma_B\ge\rho_{AB}$ and $\operatorname{tr}\tilde\sigma_B=2^{-H_{\min}(\rho_{AB}|B)}$, and the supremum (2) is attained at some state $\sigma_B$, $H_{\min}(\rho_{AB}|B)=H_{\min}(\rho_{AB}|\sigma_B)$.
--
--   (11) $H_{\max}(\rho_{AB}|B)=\lim_kH_{\max}(\rho^k_{AB}|B_k)=\lim_kH_{\max}(\hat\rho^k_{AB}|B_k)$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - encoding: H_max(ρ_AB|B) = −H_min(ρ_AC|C) for a purification ρ_ABC of ρ_AB (Eq. (3)) → supremum of −H_min(ρ_AC|C) over all purifications into the fixed ancilla H_C = ℓ²(α × β); reason: the value does not depend on the purification (p. 3), and this ancilla holds a purification of every operator in τ₁⁺(H_A ⊗ H_B), so the supremum is the paper's value
--   - correction: convergence in the weak/strong operator topology defined with lim_{k→0} (p. 3) → limits as k → ∞ (WOTTendsto, SOTTendsto use Filter.atTop); reason: typo: the sequences are indexed by k ∈ ℕ, p. 4 says "as k → ∞" and Proposition 1 writes lim_{k→∞}; a limit k → 0 of a sequence is meaningless
--   - encoding: Λ(ρ|σ) = inf{λ ∈ ℝ | λ id_A ⊗ σ ≥ ρ} → infimum of max(λ, 0) in [0, ∞]; reason: identical unless ρ = σ = 0, where the real infimum is −∞ and −log Λ is undefined in the source; then Λ = 0 and H_min = +∞
--   - encoding: H_min(·|B_k), B restricted to U_k^B = ran P_k^B → HminSub (P_k^B): supremum (2) over states σ of H_B with P_k^B σ P_k^B = σ; reason: states on U_k^B are exactly the states of H_B supported in U_k^B, and λ id_A ⊗ σ − ρ^k is supported in H_A ⊗ U_k^B, so its positivity there and on H_A ⊗ H_B coincide
--   - encoding: H_max(·|B_k) → H_max(·|B) of the same operator; reason: H_max (3) involves only A and the purifying system; a purification of ρ^k (supported in H_A ⊗ U_k^B) is a purification of its restriction to H_A ⊗ U_k^B, and the value is purification-independent
--   - encoding: ρ̂^k = ρ^k / tr ρ^k and σ̂^k = σ^k / tr σ^k (defined once the traces are nonzero, i.e. for all large k) → (tr T)⁻¹ • T with 0⁻¹ = 0 for small k; reason: only limits k → ∞ are asserted, which depend on eventual values only
--   - correction: "the supremum in (2) is attained means that there exists σ′_B ∈ τ₁⁺(H_B) satisfying id ⊗ σ′_B ≥ ρ_AB such that H_min(ρ_AB|B) = H_min(ρ_AB|σ′_B)" (p. 4) → ∃ σ̃_B ∈ τ₁⁺(H_B) with id_A ⊗ σ̃_B ≥ ρ_AB and tr σ̃_B = 2^{−H_min(ρ_AB|B)} (the infimum (4)/(6) attained), and ∃ σ_B ∈ S(H_B) with H_min(ρ_AB|B) = H_min(ρ_AB|σ_B) (the supremum (2) attained); reason: the printed explanation is false as written: id ⊗ σ′ ≥ ρ gives Λ(ρ|σ′) ≤ 1, i.e. H_min(ρ|σ′) ≥ 0, so it fails whenever H_min(ρ|B) < 0, e.g. for the two-qubit maximally entangled state (H_min = −1); the proof (Lemma 11, p. 15) establishes the (6) form, and σ̃/tr σ̃ attains (2); no case is excluded
--   - encoding: "the infimum in Eq. (1) is attained" → ∃ λ′ ∈ ℝ with λ′ id_A ⊗ σ_B ≥ ρ_AB and H_min(ρ_AB|σ_B) = −log λ′; reason: the paper's own explanation of this phrase on p. 4
-- source:
--   arXiv:1004.1386v2, Proposition 1, p. 4

import Mathlib
import Definitions.hex_79.hex_04.Def_FurrerMinMax_Entropies

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Proposition 1 (arXiv:1004.1386v2, p. 4), finite-dimensional approximation. Let `ρ_AB ∈ S(H_A ⊗ H_B)`
(separable spaces), `ρ^k_AB` its projected states and `ρ̂^k_AB = ρ^k_AB / tr ρ^k_AB` its normalized
projected states relative to a generator `(P_k^A, P_k^B)`, `σ_B ∈ S(H_B)`, `σ^k_B = P_k^B σ_B P_k^B`,
`σ̂^k_B = σ^k_B / tr σ^k_B`, and `B_k` the system `B` restricted to the range `U_k^B` of `P_k^B`.
All limits are `k → ∞` in `[−∞, +∞]`.
(9) `H_min(ρ_AB|σ_B) = lim H_min(ρ^k|σ^k) = lim H_min(ρ̂^k|σ̂^k)`, and the infimum in (1) is attained
if `H_min(ρ_AB|σ_B)` is finite: some real `λ'` has `λ' id_A ⊗ σ_B ≥ ρ_AB` and
`H_min(ρ_AB|σ_B) = −log λ'`.
(10) `H_min(ρ_AB|B) = lim H_min(ρ^k|B_k) = lim H_min(ρ̂^k|B_k)`, and if `H_min(ρ_AB|B)` is finite the
optimum is attained: some `σ̃_B ∈ τ₁⁺(H_B)` has `id_A ⊗ σ̃_B ≥ ρ_AB` and
`tr σ̃_B = 2^{−H_min(ρ_AB|B)}`, and the supremum (2) is attained at a state `σ_B`.
(11) `H_max(ρ_AB|B) = lim H_max(ρ^k|B_k) = lim H_max(ρ̂^k|B_k)`. -/
theorem proposition_1 {α β : Type*} [Countable α] [Countable β] (ρ : Op (α × β))
    (hρ : IsState ρ) (PA : ℕ → Op α) (PB : ℕ → Op β) (hG : IsGenerator PA PB) (σ : Op β)
    (hσ : IsState σ) :
    (Tendsto (fun k => HminCond (projState PA PB ρ k) (PB k * σ * PB k)) atTop
        (𝓝 (HminCond ρ σ)) ∧
      Tendsto (fun k => HminCond (normalize (projState PA PB ρ k))
        (normalize (PB k * σ * PB k))) atTop (𝓝 (HminCond ρ σ)) ∧
      (HminCond ρ σ ≠ ⊥ → HminCond ρ σ ≠ ⊤ →
        ∃ l : ℝ, ρ ≤ (l : ℂ) • kron (1 : Op α) σ ∧
          HminCond ρ σ = -log2 (ENNReal.ofReal l))) ∧
    (Tendsto (fun k => HminSub (PB k) (projState PA PB ρ k)) atTop (𝓝 (HminB ρ)) ∧
      Tendsto (fun k => HminSub (PB k) (normalize (projState PA PB ρ k))) atTop
        (𝓝 (HminB ρ)) ∧
      (HminB ρ ≠ ⊥ → HminB ρ ≠ ⊤ →
        (∃ σ' : Op β, IsPosTC σ' ∧ ρ ≤ kron (1 : Op α) σ' ∧ trPos σ' = exp2 (-HminB ρ)) ∧
        ∃ σ₀ : Op β, IsState σ₀ ∧ HminB ρ = HminCond ρ σ₀)) ∧
    (Tendsto (fun k => Hmax (projState PA PB ρ k)) atTop (𝓝 (Hmax ρ)) ∧
      Tendsto (fun k => Hmax (normalize (projState PA PB ρ k))) atTop (𝓝 (Hmax ρ))) := by sorry

end FurrerMinMax

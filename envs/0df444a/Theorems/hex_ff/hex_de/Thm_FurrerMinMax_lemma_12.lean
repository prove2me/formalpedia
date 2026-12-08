-- Prove2me | Theorems.hex_ff.hex_de.Thm_FurrerMinMax_lemma_12
-- name    : FurrerMinMax.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:39.402542+00:00
-- url     : https://prove2.me/theorems/ffde896b-8022-5795-a29a-e80b1e04b847
-- title:
--   Lemma 12: $\Lambda(\rho_{AC}|C)=\lim_k\Lambda(\rho^k_{AC}|C)$ (corrected: $k\to\infty$)
-- statement:
--   For $\rho_{AB}\in\mathcal S(H_A\otimes H_B)$, a purification $\rho_{ABC}=|\psi\rangle\langle\psi|$ of $\rho_{AB}$ with separable purifying system $H_C$, and a generator $(P^A_k,P^B_k)$ of projected states:
--   $$\Lambda(\rho_{AC}|C)=\lim_{k\to\infty}\Lambda(\rho^k_{AC}|C)\qquad\text{(B5) in }[0,\infty],$$
--   where $\rho_{AC}=\operatorname{tr}_B\rho_{ABC}$ and $\rho^k_{AC}=\operatorname{tr}_B[(P^A_k\otimes P^B_k\otimes\mathrm{id}_C)\rho_{ABC}(P^A_k\otimes P^B_k\otimes\mathrm{id}_C)]$.
--
--   Differences from the source:
--   - encoding: separable Hilbert spaces H_A, H_B, … and their tensor products → ℓ²(α), ℓ²(β), … over countable (finite or countably infinite) index types; H_A ⊗ H_B = ℓ²(α × β), regroupings of factors = regroupings of index types; reason: every separable Hilbert space is unitarily equivalent to ℓ²(ι) for a countable ι, and all quantities involved are unitarily invariant; finite dimensions are included
--   - encoding: entropies in [−∞, +∞], Λ in [0, ∞], limits in the extended reals → EReal-valued entropies, ℝ≥0∞-valued Λ, trace and trace norm, limits as Filter.Tendsto; reason: Lean convention; same values, ±∞ represented by ⊥/⊤
--   - correction: convergence in the weak/strong operator topology defined with lim_{k→0} (p. 3) → limits as k → ∞ (WOTTendsto, SOTTendsto use Filter.atTop); reason: typo: the sequences are indexed by k ∈ ℕ, p. 4 says "as k → ∞" and Proposition 1 writes lim_{k→∞}; a limit k → 0 of a sequence is meaningless
-- source:
--   arXiv:1004.1386v2, Lemma 12, p. 15

import Mathlib
import Definitions.hex_79.hex_04.Def_FurrerMinMax_Entropies

set_option autoImplicit false

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace FurrerMinMax

/-- Lemma 12 (arXiv:1004.1386v2, p. 15). For `ρ_AB ∈ S(H_A ⊗ H_B)`, a purification `ρ_ABC = |ψ⟩⟨ψ|`
with separable purifying system `H_C` and a generator `(P_k^A, P_k^B)`:
`Λ(ρ_AC|C) = lim_{k→∞} Λ(ρ^k_AC|C)` in `[0, ∞]` (B5), where
`ρ^k_AC = tr_B[(P_k^A ⊗ P_k^B ⊗ id_C) ρ_ABC (P_k^A ⊗ P_k^B ⊗ id_C)]`. -/
theorem lemma_12 {α β γ : Type*} [Countable α] [Countable β] [Countable γ] (ρ : Op (α × β))
    (hρ : IsState ρ) (ψ : Hil ((α × β) × γ)) (hψ : IsPurification ψ ρ) (PA : ℕ → Op α)
    (PB : ℕ → Op β) (hG : IsGenerator PA PB) :
    Tendsto (fun k => LamB (margAC (kron (kron (PA k) (PB k)) (1 : Op γ) * ketbra ψ *
        kron (kron (PA k) (PB k)) (1 : Op γ)))) atTop
      (𝓝 (LamB (margAC (ketbra ψ)))) := by sorry

end FurrerMinMax

-- Prove2me | Theorems.hex_fb.hex_7f.Thm_TakeokaWildeNoise_eq_12
-- name    : TakeokaWildeNoise.eq_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:42.446051+00:00
-- url     : https://prove2.me/theorems/fb7f8d28-e25e-5e89-ab33-dfddcb1e5ae3
-- title:
--   Eq. (12) — the adaptive bound for additive generalized divergences
-- statement:
--   Let $D$ be a generalized divergence that is additive on tensor products of states. For the environment-parametrized channels with environments $\theta_1,\theta_2$ (common unitary $U$), and for every adaptive strategy with $M\ge1$ calls,
--   $$D\big(p_{\hat X|X}(\cdot|x_1)\big\|p_{\hat X|X}(\cdot|x_2)\big)\le M\,D(\theta_1\|\theta_2)$$
--   in $[0,\infty]$.
--
--   Differences from the source:
--   - encoding: Hilbert spaces H_A, H_B, H_E, H_E′, H_{R_i} (arbitrary, possibly infinite-dimensional), density operators, quantum channels → ℓ²(I) for an arbitrary index type I : Type, operators as coefficient arrays Matrix I I ℂ; states, trace class and channels (complex linear on trace class, every finite amplification maps states to states) from the published Dependency50.P33 and Frontier18.P01; unitaries as isometric isomorphisms Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E′) acting by the published boundedConjugation; tensor products as product index types; reason: every Hilbert space has an orthonormal basis and is unitarily equivalent to ℓ²(I); no dimension restriction; the same instances
--   - encoding: generalized divergence: a function of two states satisfying (8) for every quantum channel → GeneralizedDivergence: one function div on every ℓ²(I) (I : Type), with div(N(ρ)‖N(σ)) ≤ div(ρ‖σ) for every Channel I J and all states; nothing else assumed; reason: the data-processing requirement of (8) quantifies over channels between any two systems, so D is a family over all systems
--   - generalization: a generalized divergence produces a non-negative real number → values in [0, ∞] (ℝ≥0∞); reason: every real-valued generalized divergence is one; relative entropy and D^ε_H take the value +∞; the statement specializes to real-valued D
--   - encoding: M ≥ 1 calls to the channel → M = n + 1 for n : ℕ (AdaptiveStrategy A B n has n interleaved channels); reason: the same set of M
--   - reading: final measurement {Λ^x̂_{R_M B_M}}_x̂ (outcome set not specified) → a POVM indexed by a countable outcome type: Λ^x̂ ≥ 0, every finite partial sum ≤ I, ∑ Λ^x̂ = I entrywise; reason: the paper writes the measurement as a family {Λ^x̂}_x̂ and sums over x̂; continuous outcome sets are not considered (declared outcome-space convention of the mission)
--   - encoding: D(p_{X̂|X}(x̂|x₁)‖p_{X̂|X}(x̂|x₂)) for two probability distributions → D applied to the classical states ∑_x̂ p(x̂)|x̂⟩⟨x̂| on ℓ²(X̂) (diagState); reason: the standard identification used by the first inequality of (14): the measurement is the channel ρ ↦ ∑ Tr(Λ^x̂ρ)|x̂⟩⟨x̂|
--   - encoding: additive with respect to tensor-product states → D(ρ₁ ⊗ ρ₂‖σ₁ ⊗ σ₂) = D(ρ₁‖σ₁) + D(ρ₂‖σ₂) in [0, ∞] for all states on any two systems; reason: the paper's hypothesis, with +∞ allowed
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eq. (12), p. 3

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_61.Def_TakeokaWildeNoise_Operators
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_dc.hex_93.Def_TakeokaWildeNoise_Adaptive

open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

namespace TakeokaWildeNoise

/-- Eq. (12) (arXiv:1611.09165v1, p. 3): if the generalized divergence `D` is additive on tensor
products of states, then for every adaptive strategy with `M = n + 1` calls to the
environment-parametrized channels with environments `θ₁`, `θ₂`,
`D(p_{X̂|X}(·|x₁)‖p_{X̂|X}(·|x₂)) ≤ M · D(θ₁‖θ₂)` (in `[0, ∞]`). -/
theorem eq_12 (D : GeneralizedDivergence) (hD : D.IsAdditive) {A B E E' : Type}
    (U : Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E')) (θ₁ θ₂ : State E) (n : ℕ)
    (S : AdaptiveStrategy A B n) :
    D.div (diagState (S.law (envChannel U θ₁.coefficients)))
        (diagState (S.law (envChannel U θ₂.coefficients))) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * D.div θ₁.coefficients θ₂.coefficients := by sorry

end TakeokaWildeNoise

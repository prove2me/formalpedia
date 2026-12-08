-- Prove2me | Theorems.hex_fd.hex_95.Thm_CovariantLearning_theorem_7
-- name    : CovariantLearning.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:59.803898+00:00
-- url     : https://prove2.me/theorems/fd95efb5-265b-5507-802d-3ed0b21aa9c9
-- title:
--   Theorem 7 — optimal copy complexity Θ((D_st − 1 + log(1/η))/ε²) for learning G-invariant states, with the explicit protocol bounds (112)-(113)
-- statement:
--   **Theorem 7** (optimal learning of covariant states), arXiv:2609.39280v1, pp. 21-22. (112)-(113): for every compact `G`, continuous unitary representation `U` on `H` and `n ≥ 1` there is one collective protocol on `n` copies with estimates in `S_G(H)` such that `sup_ρ E[d_tr(ρ, ρ̂)²] ≤ sup_ρ E[1 - F(ρ, ρ̂)] ≤ (D_st - 1)/(n + D_st)` and, when `D_st ≥ 2`, for all `0 < ε, η < 1` with `n ≥ ⌈(2(D_st - 1) + 8 log(1/η))/ε²⌉`, `Prob_ρ[d_tr(ρ, ρ̂) > ε] ≤ η` for every `ρ ∈ S_G(H)`. (114): there are universal `ε₀, c, C > 0` with `c (D_st - 1 + log(1/η))/ε² ≤ N_{S_G(H)}(ε, η) ≤ C (D_st - 1 + log(1/η))/ε²` for every such `G, U` with `D_st ≥ 2`, `0 < ε ≤ ε₀`, `0 < η ≤ 1/3` (`N` allows arbitrary collective measurements and density-operator estimates outside `S_G(H)`). If `D_st = 1`, `S_G(H)` is a single state and needs no copies.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
--   - encoding: POVMs on the collective input with (continuous) outcomes → a measurement is encoded by its outcome law: an affine map from density operators to probability measures on a Borel outcome space; reason: affine maps from states to probability measures are exactly the POVMs A ↦ Tr[ρE(A)]
--   - encoding: D_st = Σ_{λ: m_λ>0} m_λ² → D_st = dimension of the commutant of U(G); reason: equal by Schur's lemma (paper, Sec. 4.1 and Prop. 6)
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - encoding: N_F(ε,η) = least number of copies → sInf over ℕ of the copy numbers admitting a protocol; the upper clause shows the set is nonempty; reason: standard definition
--   - encoding: sup_ρ E_ρ[d_tr²] ≤ sup_ρ E_ρ[1−F] ≤ (D_st−1)/(n+D_st) → suprema and expectations of nonnegative quantities in [0,∞] (lower Lebesgue integrals); reason: the integrands are in [0,1]; same values
-- source:
--   arXiv:2609.39280v1, Theorem 7, p. 21

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_a5.hex_56.Def_CovariantLearning_Protocols

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Theorem 7** (optimal learning of covariant states), arXiv:2609.39280v1, pp. 21-22.
(112)-(113): for every compact `G`, continuous unitary representation `U` on `H` and `n ≥ 1` there is
one collective protocol on `n` copies with estimates in `S_G(H)` such that
`sup_ρ E[d_tr(ρ, ρ̂)²] ≤ sup_ρ E[1 - F(ρ, ρ̂)] ≤ (D_st - 1)/(n + D_st)` and, when `D_st ≥ 2`, for
all `0 < ε, η < 1` with `n ≥ ⌈(2(D_st - 1) + 8 log(1/η))/ε²⌉`, `Prob_ρ[d_tr(ρ, ρ̂) > ε] ≤ η` for
every `ρ ∈ S_G(H)`. (114): there are universal `ε₀, c, C > 0` with
`c (D_st - 1 + log(1/η))/ε² ≤ N_{S_G(H)}(ε, η) ≤ C (D_st - 1 + log(1/η))/ε²` for every such `G, U`
with `D_st ≥ 2`, `0 < ε ≤ ε₀`, `0 < η ≤ 1/3` (`N` allows arbitrary collective measurements and
density-operator estimates outside `S_G(H)`). If `D_st = 1`, `S_G(H)` is a single state and needs no
copies. -/
theorem theorem_7 :
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        {ι : Type} [Fintype ι] [DecidableEq ι] (U : G →* UMat ι), Continuous (fun g => rm U g) →
        ∀ n : ℕ, 1 ≤ n → ∃ M : StateProtocol ι n,
          (∀ ρ ∈ invStates (rm U), M.law (tpow n ρ) (invStates (rm U))ᶜ = 0) ∧
          (⨆ ρ ∈ invStates (rm U), ∫⁻ σ, ENNReal.ofReal (trDist ρ σ ^ 2) ∂(M.law (tpow n ρ))) ≤
            (⨆ ρ ∈ invStates (rm U), ∫⁻ σ, ENNReal.ofReal (1 - fid ρ σ) ∂(M.law (tpow n ρ))) ∧
          (⨆ ρ ∈ invStates (rm U), ∫⁻ σ, ENNReal.ofReal (1 - fid ρ σ) ∂(M.law (tpow n ρ))) ≤
            ENNReal.ofReal (((Dst (rm U) : ℝ) - 1) / (n + Dst (rm U))) ∧
          (2 ≤ Dst (rm U) → ∀ ε η : ℝ, 0 < ε → ε < 1 → 0 < η → η < 1 →
            ⌈(2 * ((Dst (rm U) : ℝ) - 1) + 8 * Real.log (1 / η)) / ε ^ 2⌉ ≤ (n : ℤ) →
            LearnsStates M (invStates (rm U)) ε η)) ∧
    (∃ ε₀ c C : ℝ, 0 < ε₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        {ι : Type} [Fintype ι] [DecidableEq ι] (U : G →* UMat ι), Continuous (fun g => rm U g) →
        2 ≤ Dst (rm U) → ∀ ε η : ℝ, 0 < ε → ε ≤ ε₀ → 0 < η → η ≤ 1 / 3 →
          c * (((Dst (rm U) : ℝ) - 1 + Real.log (1 / η)) / ε ^ 2) ≤
              (copyComplexity (invStates (rm U)) ε η : ℝ) ∧
            (copyComplexity (invStates (rm U)) ε η : ℝ) ≤
              C * (((Dst (rm U) : ℝ) - 1 + Real.log (1 / η)) / ε ^ 2)) ∧
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
        {ι : Type} [Fintype ι] [DecidableEq ι] (U : G →* UMat ι), Continuous (fun g => rm U g) →
        Dst (rm U) = 1 → (∃ ρ₀, invStates (rm U) = {ρ₀}) ∧
          ∀ ε η : ℝ, 0 ≤ ε → 0 ≤ η → copyComplexity (invStates (rm U)) ε η = 0) := by sorry

end CovariantLearning

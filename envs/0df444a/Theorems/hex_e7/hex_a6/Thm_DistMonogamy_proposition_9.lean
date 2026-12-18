-- Prove2me | Theorems.hex_e7.hex_a6.Thm_DistMonogamy_proposition_9
-- name    : DistMonogamy.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:27.465498+00:00
-- url     : https://prove2.me/theorems/e7a65417-3ec4-5211-a5b4-693a00ef5cfc
-- title:
--   Proposition 9 (distributed monogamy of entanglement): $\binom nk^{-1}\sum_S\lambda_S\le k/n+\Delta_\epsilon$ with $\Delta_\epsilon\to0$
-- statement:
--   Let $A=\mathbb C^d$ with $d\ge2$ and let $1\le k\le n/2$. There is a function $\epsilon\mapsto\Delta_\epsilon$ with $\lim_{\epsilon\to0}\Delta_\epsilon=0$ (depending only on $n,k,d$) such that the following holds. Fix a state $\sigma_{AB_1B_2\dots B_n}$ (arbitrary finite-dimensional $B_i$) and a collection $\{\lambda_S\in[0,1]\}_{S\subseteq_k[n]}$. If, for some $\epsilon\ge0$, there are channels $R_S:B_S\to D_S\cong C\oplus F$ ($C\cong A$, $F$ the one-dimensional flag) such that for every $k$-subset $S\subseteq[n]$
--   $$\tfrac12\big\|(\mathrm{id}_A\otimes R_S)(\sigma_{AB_S})-\rho^{\lambda_S}_{AD_S}\big\|_1\le\epsilon,$$
--   then
--   $$\binom nk^{-1}\sum_{S\subseteq_k[n]}\lambda_S\le\frac kn+\Delta_\epsilon.$$
--
--   Differences from the source:
--   - generalization: Δ_ϵ for the fixed σ and {λ_S} ('Fix a state σ …, and a collection {λ_S} … then … ≤ k/n + Δ_ϵ, where lim_{ϵ→0} Δ_ϵ = 0') → one Δ : ℝ → ℝ with Δ_ϵ → 0, chosen before the dimensions m, σ, λ, ϵ and the channels (depending only on n, k, d); reason: the threshold argument of Section S3 (Eq. (S3.9)) produces such a Δ; fixing σ and λ gives the paper's statement
--   - reading: an integer k ≤ n/2 and k-subsets S ⊆_k [n] → 1 ≤ k and 2 * k ≤ n; reason: k-subsets and C(n−1, k−1) (Eq. (3), Kneser graph) presuppose k ≥ 1; k ≤ n/2 is 2k ≤ n
--   - reading: d = dim A (no lower bound printed) → 2 ≤ d; reason: the statement is about extracting an EPR pair with A and the paper's bounds divide by d − 1; at d = 1, ρ^λ is a classical state that a channel can prepare outright, so the statement fails; d ≥ 2 is the implicit standing assumption
--   - encoding: λ_S for S ⊆_k [n]; channels R_S for S ⊆_k [n]; lim_{ϵ→0} Δ_ϵ = 0 → lam and R defined on every Finset (Fin n), constrained and used only on k-subsets; Tendsto Δ (𝓝[≥] 0) (𝓝 0); the average as (∑ over powersetCard k univ)/C(n,k); reason: values on other subsets are never used; ϵ ≥ 0 in the statement, so the limit is one-sided
--   - encoding: arbitrary finite-dimensional systems B_i; B_S = ⊗_{i∈S} B_i; D_S ≅ C ⊕ F → B_i = ℂ^{m_i} with arbitrary m_i (index type Fin (m i)); B_S the pi type over {i // i ∈ S}; D_S the index type Fin d ⊕ Unit; reason: every finite-dimensional system is ℂ^m for some m; the pi type needs no ordering of S
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Proposition 9, p. 3

import Mathlib
import Definitions.hex_60.hex_f6.Def_DistMonogamy_Quantum
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure

set_option autoImplicit false

open MatrixMap Filter Topology

namespace DistMonogamy

/-- Proposition 9 (Distributed monogamy of entanglement), arXiv:2607.08591v2, p. 3.
Let `A = ℂ^d` (`d ≥ 2`) and `1 ≤ k ≤ n/2`. There is a function `Δ` with `Δ_ϵ → 0` as
`ϵ → 0` such that the following holds. Fix a state `σ_{A B_1 … B_n}` (arbitrary
finite-dimensional `B_i = ℂ^{m_i}`) and numbers `λ_S ∈ [0,1]` for the `k`-subsets `S ⊆ [n]`.
If, for some `ϵ ≥ 0`, there are channels `R_S : B_S → D_S ≅ C ⊕ F` (`C ≅ ℂ^d`, `F` the
one-dimensional flag) with `½ ‖(id_A ⊗ R_S)(σ_{A B_S}) − ρ^{λ_S}_{A D_S}‖₁ ≤ ϵ` for every
`k`-subset `S`, then `C(n,k)^{-1} ∑_S λ_S ≤ k/n + Δ_ϵ`.
`Δ` depends only on `n`, `k`, `d`. -/
theorem proposition_9 (n k d : ℕ) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (hd : 2 ≤ d) :
    ∃ Δ : ℝ → ℝ, Tendsto Δ (𝓝[≥] 0) (𝓝 0) ∧
      ∀ (m : Fin n → ℕ)
        (σ : Matrix (Fin d × ((i : Fin n) → Fin (m i))) (Fin d × ((i : Fin n) → Fin (m i))) ℂ),
        IsState σ →
        ∀ (lam : Finset (Fin n) → ℝ), (∀ S : Finset (Fin n), S.card = k → 0 ≤ lam S ∧ lam S ≤ 1) →
        ∀ (ε : ℝ), 0 ≤ ε →
        ∀ (R : ∀ S : Finset (Fin n),
            MatrixMap ((i : {i // i ∈ S}) → Fin (m i)) (Fin d ⊕ Unit) ℂ),
          (∀ S : Finset (Fin n), S.card = k → IsChannel (R S)) →
          (∀ S : Finset (Fin n), S.card = k →
            traceDist ((MatrixMap.id (Fin d) ℂ ⊗ₖₘ R S) (marginal S σ)) (rhoLam d (lam S)) ≤ ε) →
          (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), lam S) / (n.choose k : ℝ) ≤
            (k : ℝ) / n + Δ ε := by sorry

end DistMonogamy

-- Prove2me | Theorems.hex_f0.hex_72.Thm_AuctionDualityCert_section_3_1_flow_construction
-- name    : AuctionDualityCert.section_3_1_flow_construction
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:46.267487+00:00
-- url     : https://prove2.me/theorems/f072195a-6558-549d-a107-6c26e45e7083
-- title:
--   Section 3.1 — the absorbing-chain dual is unique, nonnegative and flow-conserving by construction
-- statement:
--   **Flow conservation by construction (Section 3.1, Eq. (7)).** Fix bidder $i$ and $v_{-i}$. Let $\Pi\ge0$ be a matrix on bidder $i$'s types with row sums $\sum_w\Pi(u,w)=1-\alpha(u)$, $\alpha(u)\ge\varepsilon$ for all $u$, $0<\varepsilon<1$, and $\nu(u)=f^{\mathcal G}(u,v_{-i})$. Then $I-\Pi^\top$ is invertible; $\mu=(I-\Pi^\top)^{-1}\nu$ is the unique solution of $\mu=\nu+\Pi^\top\mu$ and is entrywise nonnegative; and $\lambda(u,w)=\mu(u)\Pi(u,w)$, $\lambda(u,\varnothing)=\mu(u)\alpha(u)$ is nonnegative. Hence a dual built this way for every $(i,v_{-i})$ satisfies flow conservation (3).
--
--   Differences from the source:
--   - generalization: $(\Pi,\alpha)$ the softmax outputs of the network $g_\theta$ → arbitrary nonnegative $\Pi$ with row sums $1-\alpha(u)$ and $\alpha(u)\ge\varepsilon$; reason: the argument uses only these properties; the network outputs satisfy them
--   - generalization: the discrete distribution $D^{\mathcal G}$ on $\mathrm{supp}(D^{\mathcal G})$ of a grid → every finite-support setting (positive PMF on finite type sets $S_i\subseteq\mathbb R^m$, independent bidders; the published `FiniteSetting`); reason: the result does not use the grid structure; the discretization $D^{\mathcal G}$ is one such setting
--   - encoding: $\Pi_i^{v_{-i}}$, $\alpha_i^{v_{-i}}$ indexed by $v_{-i}$ → indexed by a full profile and required (`hdep`) not to depend on its $i$-th entry; reason: same data
--   - encoding: dual variables $\lambda_i^{v_{-i}}(v_i,v_i')$ indexed by $v_{-i}$ → indexed by a full type profile $v$ (carrying $v_{-i}$ and $v_i$), as in the published `FlowConservation`; reason: Lean convention; same objects
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Section 3.1, Eq. (7), p. 7

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_68.hex_f5.Def_AuctionDualityCert_Chain

open Matrix

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- **Flow conservation by construction** (arXiv:2606.10112v1, Section 3.1, Eq. (7), p. 7): fix bidder
`i` and `v_{-i}`; let `Π = Π_i^{v_{-i}} ≥ 0` be a matrix on bidder `i`'s types with row sums
`∑_w Π(u, w) = 1 − α(u)` and `α(u) ≥ ε` for all `u`, `0 < ε < 1`, and `ν(u) = f^G(u, v_{-i})`. Then
`I − Πᵀ` is invertible; `μ = (I − Πᵀ)⁻¹ ν` is the unique solution of `μ = ν + Πᵀ μ` and is entrywise
nonnegative; and the dual variables `λ(u, w) = μ(u) Π(u, w)`, `λ(u, ∅) = μ(u) α(u)` are nonnegative.
Hence, built this way for every `(i, v_{-i})`, `λ` satisfies flow conservation (3).

**Formalization Note** `(Π, α)` are arbitrary data with these properties (the neural network and
softmax only produce them). They are indexed by a full profile `v` and required (`hdep`) not to depend on
its `i`-th entry, i.e. to depend on `v_{-i}` only. Stated for every finite-support setting `E`; the
discrete distribution `D^G` on `supp(D^G)` is one. -/
theorem section_3_1_flow_construction {n m : ℕ} (E : FiniteSetting n m)
    (P : (i : Fin n) → ((k : Fin n) → E.S k) → Matrix (E.S i) (E.S i) ℝ)
    (al : (i : Fin n) → ((k : Fin n) → E.S k) → E.S i → ℝ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hP : ∀ i v u w, 0 ≤ P i v u w) (hrow : ∀ i v u, ∑ w, P i v u w = 1 - al i v u)
    (hal : ∀ i v u, ε ≤ al i v u)
    (hdep : ∀ i v u, P i (Function.update v i u) = P i v ∧ al i (Function.update v i u) = al i v) :
    (∀ i v, IsUnit (1 - (P i v)ᵀ)) ∧
      (∀ i v, chainOutflow E P i v = chainInflow E i v + (P i v)ᵀ *ᵥ chainOutflow E P i v) ∧
      (∀ i v (μ : E.S i → ℝ), μ = chainInflow E i v + (P i v)ᵀ *ᵥ μ → μ = chainOutflow E P i v) ∧
      (∀ i v u, 0 ≤ chainOutflow E P i v u) ∧
      (∀ i v w, 0 ≤ chainDual E P al i v w) ∧
      FlowConservation E (chainDual E P al) := by sorry

end AuctionDualityCert

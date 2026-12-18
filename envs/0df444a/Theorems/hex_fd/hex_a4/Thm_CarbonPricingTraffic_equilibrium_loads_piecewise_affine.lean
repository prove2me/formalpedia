-- Prove2me | Theorems.hex_fd.hex_a4.Thm_CarbonPricingTraffic_equilibrium_loads_piecewise_affine
-- name    : CarbonPricingTraffic.equilibrium_loads_piecewise_affine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:12.478468+00:00
-- url     : https://prove2.me/theorems/fda44bce-aa18-5ca4-b4fe-e2ff345c4ed5
-- title:
--   Equilibrium edge loads are piecewise affine with $\le 2^{|I||E|}(K+1)^{|E|}$ pieces
-- statement:
--   Let $G=(V,E)$ be a Section 5 network: commodities $i\in I$ with demands $d_i>0$, separable, continuous, strictly increasing travel times $\tau_e$ that are piecewise affine with at most $K+1$ parts, and edge charges $g_e\ge0$. Let $WE(\lambda)$ be the set of Wardrop equilibria for the priced costs $c^\lambda_e(x_e)=\tau_e(x_e)+\lambda g_e$. All equilibria at a fixed price have the same edge loads.
--
--   **Claim.** Let $\ell:[0,\infty)\to\mathbb R^E$ be such that, for every $\lambda\ge0$, $\ell(\lambda)$ is the edge-load vector of some $x\in WE(\lambda)$. Then there are $m\le 2^{|I||E|}(K+1)^{|E|}$ sets $I_1,\dots,I_m\subseteq[0,\infty)$ with the following properties.
--
--   1. Each $I_k$ is a closed interval (closed and convex).
--   2. They cover the prices: $[0,\infty)\subseteq I_1\cup\dots\cup I_m$.
--   3. On each $I_k$ the loads are affine: for all $a,b\in I_k$ and $\theta\in[0,1]$,
--   $$
--   \ell\big(\theta a+(1-\theta)b\big)=\theta\,\ell(a)+(1-\theta)\,\ell(b).
--   $$
--
--   This is the piecewise-affinity statement of Theorem 5.1 together with its breakpoint bound, at the level of edge loads. The intervals are the state intervals $\Lambda(\mathcal S)$ of the edge states realised by equilibria. Together with the continuity of $\lambda\mapsto\ell(\lambda)$, it shows that the edge loads form a continuous, piecewise affine curve with $O\big(2^{|I||E|}(K+1)^{|E|}\big)$ pieces.
--
--   **Formalization Note.** Flows are path flows (`PFlow`), and `load y e` is the load of edge $e$. Affinity is stated as preservation of convex combinations on each $I_k$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1, p. 27; Lemma 5.3, Lemma 5.4 and eq. (14), pp. 29-30; proof of Theorem 5.1, pp. 30-31

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- Piecewise affinity of the equilibrium edge loads with the bound of Theorem 5.1 (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.1,
p. 27, and its proof, pp. 30-31: the equilibrium curve is affine on every state interval `Λ(S)` by
(14), the state intervals of the realised edge states cover `[0, ∞)`, and "there are at most as
many function parts as there are possible edge states", i.e. `2^{|I||E|}(K+1)^{|E|}`). If `ℓ(λ)`
is the edge-load vector of some equilibrium in `WE(λ)` for every `λ ≥ 0`, then `[0, ∞)` is covered
by at most `2^{|I||E|}(K+1)^{|E|}` closed intervals in `[0, ∞)` on each of which `ℓ` is affine. -/
theorem equilibrium_loads_piecewise_affine (N : PANetwork) (hN : N.WellFormed)
    (ℓ : ℝ → Fin N.nE → ℝ) (hℓ : ∀ s, 0 ≤ s → ∃ y ∈ N.WEq hN s, ∀ e, N.load y e = ℓ s e) :
    ∃ (m : ℕ) (I : Fin m → Set ℝ), m ≤ 2 ^ (N.nI * N.nE) * (N.K + 1) ^ N.nE ∧
      (∀ k, Convex ℝ (I k) ∧ IsClosed (I k) ∧ I k ⊆ Set.Ici 0) ∧
      Set.Ici 0 ⊆ ⋃ k, I k ∧
      ∀ k, ∀ a ∈ I k, ∀ b ∈ I k, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        ℓ (θ * a + (1 - θ) * b) = θ • ℓ a + (1 - θ) • ℓ b := by sorry

end CarbonPricingTraffic

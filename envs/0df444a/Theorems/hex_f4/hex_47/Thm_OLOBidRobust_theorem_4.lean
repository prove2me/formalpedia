-- Prove2me | Theorems.hex_f4.hex_47.Thm_OLOBidRobust_theorem_4
-- name    : OLOBidRobust.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:11.942707+00:00
-- url     : https://prove2.me/theorems/f447601c-bd84-5a1a-966a-5751e47fc3b5
-- title:
--   Theorem 4 — Algorithm 1 with an OLO algorithm of regret g(T, K) has Regret ≤ g(T, K) and revenue ≤ Myer(F)·T + g(T, K)
-- statement:
--   Theorem 4 (Strategically-Robust No-Regret Bidding from OLO). Let $K\ge1$, $0<\varepsilon\le1/K$, $F$ an absolutely continuous CDF on $[0,1]$, $T\in\mathbb N$, and ALG a deterministic OLO algorithm over $\Delta_{K+1}$ with regret at most $g(T,K)$ against utilities of $\ell_\infty$-norm at most 1. Then Algorithm 1 integrated with ALG satisfies, for every distribution of the competing bids $(h_1,\dots,h_T)$: $\mathrm{Regret}(A\mid F)\le g(T,K)$ and $\sum_t\mathbb E[\mathrm{Rev}(A_t,h_t)]\le\mathrm{Myer}(F)\,T+g(T,K)$.
--
--   Differences from the source:
--   - reading: ∑_t Rev(A_t | F) → ∑_t E[Rev(A_t, h_t)] under F (totalRev); reason: the revenue of the strategic-robustness definition (p. 6)
--   - reading: the expectation 'over the randomness in h_t' (pp. 6, 9) → a probability vector mu ∈ Δ on the finite set {b_0, …, b_K}^T of competing-bid sequences, E[X] = ∑_hs mu(hs) X(hs), with the strategy of round t a function A t hs of the realised sequence; reason: nature's (possibly adaptive) choice of h_t induces some law of the sequence; supremum over strategies is kept outside the expectation as in (2) and (4)
--   - encoding: an OLO algorithm ALG over Δ_{K+1} that has regret g(T, K) against bounded utilities (ℓ∞-norm ≤ 1) → ALG : OLOAlg K, a deterministic map from the list of past gain vectors to Δ_{K+1}, with HasRegretBound ALG T (g T K): for every g_1..g_T with |g_t j| ≤ 1, ∑_t ⟨g_t, q − q_t⟩ ≤ g(T, K) for every q ∈ Δ_{K+1}; reason: a deterministic learner's guarantee against every fixed sequence covers adaptive sequences; utility maximization as in Section 2.2
--   - encoding: Regret (2): max over all strategies s(·) → supremum over all measurable s : ℝ → Fin (K+1); reason: the expected utility of a strategy is only defined for measurable ones; utilities are bounded, so the supremum is finite
--   - encoding: s_q: b_0 on [0, F⁻(q_1)], b_i on (F⁻(∑_{ℓ≤i} q_ℓ), F⁻(∑_{ℓ≤i+1} q_ℓ)] for i ∈ [K] → sQ F q v = the largest i with F⁻(∑_{ℓ≤i} q_ℓ) < v (0 if none), which also bids b_K on (F⁻(∑_{ℓ≤K} q_ℓ), 1]; reason: the printed intervals stop at F⁻(1), which may be < 1, so s_q must be extended; the extension is Algorithm 2's convention (p. 14) and changes s_q only on an F-null set
--   - generalization: T a positive integer → T : ℕ (T = 0 allowed); reason: at T = 0 every sum is 0 and the claim is trivial; T ≥ 1 is a special case
--   - encoding: Myer(F) = max_{r ∈ [0,1]} r(1 − F(r)) (p. 6) → Myer F = sSup {r(1 − F r) | r ∈ [0,1]}; reason: the set is nonempty and bounded; the supremum is the maximum whenever F is continuous (the source's standing assumption), and it is what the proof of Theorem 2 needs for distributions with atoms
--   - encoding: a value distribution with CDF F : [0,1] → [0,1] → a probability measure μ on ℝ with μ([0,1]) = 1 and F = ProbabilityTheory.cdf μ; expectations E_{v∼F} are Bochner integrals against μ; reason: every distribution on [0,1] is such a measure and its CDF determines it
--   - encoding: ∇_q u(q | F, b_i) as printed in Lemma 2 item 2 (0 for j ≤ i, F⁻(∑_{ℓ≤i} q_ℓ) − b_{j−1} for j ≥ i+1) → gradQ F ε q i, defined by that formula (Lean coordinate m: 0 if m < i, else genInv F (psum q i) − b_m); reason: the printed vector is the pullback of ∇_p u through M_{Q→P} and is used as such in Algorithms 1-2 and Appendix D; it is not the Euclidean gradient of (5), so it is defined by its formula
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Theorem 4, p. 12 (PDF 14)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model
import Definitions.hex_b9.hex_bd.Def_OLOBidRobust_Known

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-- Theorem 4 (Strategically-Robust No-Regret Bidding from OLO), arXiv:2602.12253v2, p. 12
(PDF 14). Bids `b_i = i ε` with `K ≥ 1`, `0 < ε ≤ 1/K`; `μ` an absolutely continuous value
distribution on `[0, 1]` with CDF `F`. If the OLO algorithm `ALG` over `Δ_{K+1}` has regret at most
`g(T, K)` against utilities of `ℓ_∞`-norm at most `1`, then Algorithm 1 run with `ALG` satisfies,
for every distribution `mu` of the competing-bid sequence,
`Regret(A | F) ≤ g(T, K)` and `∑_t E[Rev(A_t, h_t)] ≤ Myer(F) T + g(T, K)`. -/
theorem theorem_4 (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hεK : ε ≤ 1 / K)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1) (hac : μ ≪ volume)
    (T : ℕ) (ALG : OLOAlg K) (g : ℕ → ℕ → ℝ) (hg : HasRegretBound ALG T (g T K))
    (mu : (Fin T → Fin (K + 1)) → ℝ) (hmu : mu ∈ stdSimplex ℝ (Fin T → Fin (K + 1))) :
    Regret μ ε mu (alg1Strat (cdf μ) ε ALG) ≤ g T K ∧
      totalRev μ ε mu (alg1Strat (cdf μ) ε ALG) ≤ Myer (cdf μ) * T + g T K := by sorry

end OLOBidRobust

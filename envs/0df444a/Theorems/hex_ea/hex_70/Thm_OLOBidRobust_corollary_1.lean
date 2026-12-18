-- Prove2me | Theorems.hex_ea.hex_70.Thm_OLOBidRobust_corollary_1
-- name    : OLOBidRobust.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:43.18912+00:00
-- url     : https://prove2.me/theorems/ea709118-a507-5906-9cb5-0ac001861e2a
-- title:
--   Corollary 1 — revenue ≤ Myer(F)·T + linearized regret against q⁰ = (1, 0, …, 0) over Q, and the identity with −⟨∇u, q_t⟩
-- statement:
--   Corollary 1. Let $K\ge1$, $0<\varepsilon\le1/K$, $F$ the CDF of a distribution on $[0,1]$, $T\in\mathbb N$, and let the competing bids $(h_1,\dots,h_T)$ have any distribution. For non-decreasing left-continuous strategies $A_t$ (possibly depending on the competing bids) with bidding probabilities $q_t=q_{A_t}\in Q$ and $q^0=M_{P\to Q}(0)=(1,0,\dots,0)$:
--   $\sum_t\mathbb E[\mathrm{Rev}(A_t,h_t)]\le\mathrm{Myer}(F)\,T+\sum_t\mathbb E[\langle\nabla u(q_t\mid F,h_t),q^0-q_t\rangle]=\mathrm{Myer}(F)\,T-\sum_t\mathbb E[\langle\nabla u(q_t\mid F,h_t),q_t\rangle]$.
--
--   Differences from the source:
--   - generalization: the standing absolutely continuous F (p. 5, footnote 2) → any distribution μ on [0,1]; reason: Theorem 5's proof applies Corollary 1 to F̂_t, which has an atom at 0; absolutely continuous distributions are a special case
--   - encoding: Myer(F) = max_{r ∈ [0,1]} r(1 − F(r)) (p. 6) → Myer F = sSup {r(1 − F r) | r ∈ [0,1]}; reason: the set is nonempty and bounded; the supremum is the maximum whenever F is continuous (the source's standing assumption), and it is what the proof of Theorem 2 needs for distributions with atoms
--   - reading: the expectation 'over the randomness in h_t' (pp. 6, 9) → a probability vector mu ∈ Δ on the finite set {b_0, …, b_K}^T of competing-bid sequences, E[X] = ∑_hs mu(hs) X(hs), with the strategy of round t a function A t hs of the realised sequence; reason: nature's (possibly adaptive) choice of h_t induces some law of the sequence; supremum over strategies is kept outside the expectation as in (2) and (4)
--   - generalization: A_t is chosen from the information before round t → A t hs may depend on the whole realised sequence hs; reason: the bound is proved round by round for every (A_t, h_t); non-anticipating algorithms are a special case
--   - generalization: T a positive integer → T : ℕ (T = 0 allowed); reason: at T = 0 every sum is 0 and the claim is trivial; T ≥ 1 is a special case
--   - encoding: a value distribution with CDF F : [0,1] → [0,1] → a probability measure μ on ℝ with μ([0,1]) = 1 and F = ProbabilityTheory.cdf μ; expectations E_{v∼F} are Bochner integrals against μ; reason: every distribution on [0,1] is such a measure and its CDF determines it
--   - encoding: a bidding strategy s : [0,1] → {b_0, …, b_K}, non-decreasing and left-continuous → s : ℝ → Fin (K+1) (the bid index) with IsMonoLC: measurable on ℝ, MonotoneOn on [0,1], v ↦ b_{s v} left-continuous at every v ∈ (0,1]; reason: values outside [0,1] are irrelevant (the value distribution lives on [0,1]); measurability only fixes them, and b_i = iε is strictly increasing so the index order is the bid order
--   - encoding: Q = Δ_{K+1} with coordinates q_1, …, q_{K+1}, q_j the probability of bid b_{j−1}; d ∈ Δ_{K+1} indexed 0..K → q : Fin (K+1) → ℝ in stdSimplex, Lean coordinate m is the source's q_{m+1} (the probability of b_m); d : Fin (K+1) → ℝ in stdSimplex; reason: Lean convention; same objects
--   - encoding: ∇_q u(q | F, b_i) as printed in Lemma 2 item 2 (0 for j ≤ i, F⁻(∑_{ℓ≤i} q_ℓ) − b_{j−1} for j ≥ i+1) → gradQ F ε q i, defined by that formula (Lean coordinate m: 0 if m < i, else genInv F (psum q i) − b_m); reason: the printed vector is the pullback of ∇_p u through M_{Q→P} and is used as such in Algorithms 1-2 and Appendix D; it is not the Euclidean gradient of (5), so it is defined by its formula
--   - encoding: q⁰ = M_{P→Q}(0) = (1, 0, …, 0) → Pi.single 0 1; reason: the same vector
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Corollary 1, p. 12 (PDF 14)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-- Corollary 1, arXiv:2602.12253v2, p. 12 (PDF 14). Bids `b_i = i ε` with `K ≥ 1`, `0 < ε ≤ 1/K`;
`μ` a value distribution on `[0, 1]` with CDF `F`; `mu` a probability distribution of the
competing-bid sequence `(h_1, …, h_T)`; strategies `A t hs` that are non-decreasing and
left-continuous (and may depend on the realised sequence), with bidding probabilities
`q_t = q_{A_t}`. Then, with `q⁰ = M_{P→Q}(0) = (1, 0, …, 0)`,
`∑_t E[Rev(A_t, h_t)] ≤ Myer(F) T + ∑_t E[⟨∇u(q_t | F, h_t), q⁰ − q_t⟩]`
`= Myer(F) T − ∑_t E[⟨∇u(q_t | F, h_t), q_t⟩]`. -/
theorem corollary_1 (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hεK : ε ≤ 1 / K)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (T : ℕ) (mu : (Fin T → Fin (K + 1)) → ℝ) (hmu : mu ∈ stdSimplex ℝ (Fin T → Fin (K + 1)))
    (A : Fin T → (Fin T → Fin (K + 1)) → Strategy K) (hA : ∀ t hs, IsMonoLC ε (A t hs)) :
    totalRev μ ε mu A ≤ Myer (cdf μ) * T + ∑ t, Eseq mu (fun hs =>
        ∑ j, gradQ (cdf μ) ε (qS μ (A t hs)) (hs t) j *
          ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - qS μ (A t hs) j)) ∧
    Myer (cdf μ) * T + ∑ t, Eseq mu (fun hs =>
        ∑ j, gradQ (cdf μ) ε (qS μ (A t hs)) (hs t) j *
          ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - qS μ (A t hs) j)) =
      Myer (cdf μ) * T - ∑ t, Eseq mu (fun hs =>
        ∑ j, gradQ (cdf μ) ε (qS μ (A t hs)) (hs t) j * qS μ (A t hs) j) := by sorry

end OLOBidRobust

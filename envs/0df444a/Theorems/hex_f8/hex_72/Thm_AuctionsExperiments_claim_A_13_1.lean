-- Prove2me | Theorems.hex_f8.hex_72.Thm_AuctionsExperiments_claim_A_13_1
-- name    : AuctionsExperiments.claim_A_13_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:11.832955+00:00
-- url     : https://prove2.me/theorems/f872932e-3c03-5f06-9846-ea93c81a9d0d
-- title:
--   Appendix A.13.1 claim — power distributions: MLRP of kth-price (k ≤ 2) and all-pay bids; kth-price (k ≥ 3) under (i) or (ii)
-- statement:
--   Let $F_\theta(v)=(v/\alpha_\theta)^{\beta_\theta}$ on $[0,\alpha_\theta]$ with $\alpha_\theta,\beta_\theta>0$ increasing in $\theta$, and $n\ge2$. Then the bid distributions of every symmetric monotone equilibrium of the $k$-th-price auction with $k\le2$, and of the all-pay auction, satisfy the MLRP. Moreover, for every $3\le k\le n$, $(G^{kth}_\theta)$ satisfies the MLRP if (i) $\beta_\theta$ is independent of $\theta$, or (ii) for each pair of states $\theta'>\theta$, $\alpha_{\theta'}/\alpha_\theta$ is at least a threshold $c(\beta_\theta,\beta_{\theta'})$ depending only on $\beta_\theta,\beta_{\theta'}$ (and on $n,k$).
--
--   Differences from the source:
--   - reading: “α_θ′/α_θ is sufficiently large given β_θ, β_θ′” → ∃ c : ℝ → ℝ → ℝ (depending on n, k) such that α_θ′/α_θ ≥ c(β_θ, β_θ′) for all θ′ > θ implies the MLRP; reason: the threshold may depend on the shape parameters only; ∃ c is placed before the environment
--   - reading: “(G^kth_θ)”, the kth-price equilibrium (closed form from Mihelich and Shu 2020) → every symmetric monotone equilibrium of the kth-price (all-pay) auction; existence is not asserted; reason: the claim is about the equilibrium bid distributions; existence is cited, not claimed
--   - encoding: support [0, α_θ] → I_θ = [0, α_θ) with the power density on (0, α_θ); reason: the endpoint is a null set
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
-- source:
--   arXiv:2609.21168v1, Appendix A.13.1, p. 40

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_29.hex_80.Def_AuctionsExperiments_Power

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- The power-distribution MLRP claim (arXiv:2609.21168v1, Appendix A.13.1, p. 40). Let
`F_θ(v) = (v/α_θ)^{β_θ}` with `α_θ, β_θ > 0` increasing in `θ`. Then the bid distributions of
(every symmetric monotone equilibrium of) the `k`-th-price auction with `k ≤ 2` and of the
all-pay auction satisfy the MLRP; for `k ≥ 3`, `(G^kth_θ)` satisfies the MLRP if (i) `β_θ` is
independent of `θ`, or (ii) `α_θ'/α_θ` is at least a threshold depending only on
`(β_θ, β_θ')` (and on `n, k`) for every pair `θ' > θ`. -/
theorem claim_A_13_1 (n : ℕ) (hn : 2 ≤ n) :
    (∀ (E : ValueFamily) (α βp : ℝ → ℝ), IsPowerFamily E α βp →
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ (tb : TieBreak n) (β : ℝ → ℝ → ℝ),
        IsSymMonoEq E n (kthPrice n k) tb β → FamilyMLRP E.Θ (bidLaw E β)) ∧
    (∀ (E : ValueFamily) (α βp : ℝ → ℝ), IsPowerFamily E α βp →
      ∀ (tb : TieBreak n) (β : ℝ → ℝ → ℝ),
        IsSymMonoEq E n (allPay n) tb β → FamilyMLRP E.Θ (bidLaw E β)) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ n → ∀ (E : ValueFamily) (α βp : ℝ → ℝ), IsPowerFamily E α βp →
      (∀ θ ∈ E.Θ, ∀ θ' ∈ E.Θ, βp θ = βp θ') → ∀ (tb : TieBreak n) (β : ℝ → ℝ → ℝ),
        IsSymMonoEq E n (kthPrice n k) tb β → FamilyMLRP E.Θ (bidLaw E β)) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ n → ∃ c : ℝ → ℝ → ℝ, ∀ (E : ValueFamily) (α βp : ℝ → ℝ),
      IsPowerFamily E α βp →
      (∀ θ ∈ E.Θ, ∀ θ' ∈ E.Θ, θ < θ' → c (βp θ) (βp θ') ≤ α θ' / α θ) →
      ∀ (tb : TieBreak n) (β : ℝ → ℝ → ℝ),
        IsSymMonoEq E n (kthPrice n k) tb β → FamilyMLRP E.Θ (bidLaw E β)) := by sorry

end AuctionsExperiments

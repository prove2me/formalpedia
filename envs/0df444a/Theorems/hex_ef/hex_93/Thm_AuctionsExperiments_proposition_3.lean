-- Prove2me | Theorems.hex_ef.hex_93.Thm_AuctionsExperiments_proposition_3
-- name    : AuctionsExperiments.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:39.575142+00:00
-- url     : https://prove2.me/theorems/ef93463a-c803-5042-b2ea-a18faf3bb4b9
-- title:
--   Proposition 3 — own-pay auctions: G^α ≻ G^α′ under α′_j α_i ≥ α′_i α_j for i < j
-- statement:
--   In the baseline model ($n\ge2$, MLRP of $(F_\theta)$), let $\alpha,\alpha'\in\mathbb R^n_+$ be nonzero with $\alpha'_j\alpha_i\ge\alpha'_i\alpha_j$ for all ranks $i<j$. Then the bid distributions $G^\alpha$ of every symmetric monotone equilibrium of the own-pay auction $\psi_\ell=\alpha_\ell b_{(\ell)}$ are more accurate than the bid distributions $G^{\alpha'}$ of every symmetric monotone equilibrium of the own-pay auction with weights $\alpha'$. No MLRP of $G^{\alpha'}$ is assumed.
--
--   Differences from the source:
--   - encoding: ranks i = 1, …, n → ranks are Fin n, counted from 0 (Lean rank i = paper rank i + 1); reason: indexing convention only
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Proposition 3, p. 19

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Proposition 3 (arXiv:2609.21168v1, p. 19). For nonzero `α, α' ∈ ℝ^n_+` with
`α'_j α_i ≥ α'_i α_j` for all ranks `i < j`, the bid distributions `G^α` of (every symmetric
monotone equilibrium of) the own-pay auction `α` are more accurate than `G^α'`. No MLRP of
`G^α'` is assumed. -/
theorem proposition_3 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n) (α α' : Fin n → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, 0 ≤ α' i) (hα0 : α ≠ 0) (hα'0 : α' ≠ 0)
    (hcross : ∀ i j : Fin n, i < j → α' i * α j ≤ α' j * α i)
    (tb tb' : TieBreak n) (β β' : ℝ → ℝ → ℝ)
    (h : IsSymMonoEq E n (ownPay n α) tb β) (h' : IsSymMonoEq E n (ownPay n α') tb' β') :
    MoreAccurate E.Θ (bidLaw E β) (bidLaw E β') := by sorry

end AuctionsExperiments

-- Prove2me | Theorems.hex_f0.hex_fd.Thm_AuctionsExperiments_proposition_4
-- name    : AuctionsExperiments.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:18.683487+00:00
-- url     : https://prove2.me/theorems/f0fd6ef3-f205-53a8-b0f8-74add72b193b
-- title:
--   Proposition 4 — G^2nd and G^all are both more accurate than G^woa
-- statement:
--   In the baseline model ($n\ge2$, MLRP of $(F_\theta)$), for all symmetric monotone equilibria: $G^{2nd}$ is more accurate than $G^{woa}$, and $G^{all}$ is more accurate than $G^{woa}$, where $G^{woa}$ are the bid distributions of the war-of-attrition auction ($\psi_1=b_{(2)}$, $\psi_\ell=b_{(\ell)}$ for $\ell\ge2$).
--
--   Differences from the source:
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Proposition 4, p. 19

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Proposition 4 (arXiv:2609.21168v1, p. 19). Both `G^2nd` and `G^all` are more accurate than
`G^woa` (for all symmetric monotone equilibria, under any tie-breaking rules). -/
theorem proposition_4 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n) :
    (∀ (tb₂ tbw : TieBreak n) (β₂ βw : ℝ → ℝ → ℝ),
      IsSymMonoEq E n (kthPrice n 2) tb₂ β₂ → IsSymMonoEq E n (warOfAttrition n) tbw βw →
      MoreAccurate E.Θ (bidLaw E β₂) (bidLaw E βw)) ∧
    (∀ (tba tbw : TieBreak n) (βa βw : ℝ → ℝ → ℝ),
      IsSymMonoEq E n (allPay n) tba βa → IsSymMonoEq E n (warOfAttrition n) tbw βw →
      MoreAccurate E.Θ (bidLaw E βa) (bidLaw E βw)) := by sorry

end AuctionsExperiments

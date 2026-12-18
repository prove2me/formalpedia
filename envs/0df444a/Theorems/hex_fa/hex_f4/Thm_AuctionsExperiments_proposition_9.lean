-- Prove2me | Theorems.hex_fa.hex_f4.Thm_AuctionsExperiments_proposition_9
-- name    : AuctionsExperiments.proposition_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:11.518826+00:00
-- url     : https://prove2.me/theorems/faf4a4f3-f17a-568b-9bef-f9818d592798
-- title:
--   Proposition 9 — multi-unit: discriminatory bids are more accurate than uniform-price (VCG) bids
-- statement:
--   With $m>1$ identical units and $n>m$ unit-demand buyers whose values are i.i.d. $F_\theta$ (Section 2 assumptions, MLRP), the bid distributions $G^{disc}$ of every symmetric monotone equilibrium of the discriminatory auction are more accurate than the bid distributions $G^{vcg}$ of every symmetric monotone equilibrium of the VCG (uniform-price) auction.
--
--   Differences from the source:
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - encoding: symmetric monotone equilibrium: continuous strictly increasing b_θ : I_θ → ℝ_+, best response at each θ → IsSymMonoEq: β θ continuous, strictly increasing, nonnegative on I_θ and, for every bidder i and type v ∈ I_θ, gain(x) + cost(β v) ≤ gain(β v) + cost(x) for all bids x ≥ 0 (ℝ≥0∞ lintegrals); reason: the inequality without subtraction is equivalent to v·P(win) − E[pay] maximal (taking x = 0 shows the equilibrium payment is finite)
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Proposition 9, p. 27

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_9f.hex_8a.Def_AuctionsExperiments_MultiUnit

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Proposition 9 (arXiv:2609.21168v1, p. 27). With `m > 1` units and `n > m` unit-demand buyers
with values i.i.d. `F_θ` (Section 2 assumptions), the bid distributions `G^disc` of the
discriminatory auction are more accurate than the bid distributions `G^vcg` of the VCG
(uniform-price) auction (for all symmetric monotone equilibria, any tie-breaking rules). -/
theorem proposition_9 (E : ValueFamily) (hE : E.MLRP) (n m : ℕ) (hm : 1 < m) (hmn : m < n)
    (tbd tbv : TieBreak n) (βd βv : ℝ → ℝ → ℝ)
    (hd : IsSymMonoEqUnits E n m (discriminatory n m) tbd βd)
    (hv : IsSymMonoEqUnits E n m (uniformPrice n m) tbv βv) :
    MoreAccurate E.Θ (bidLaw E βd) (bidLaw E βv) := by sorry

end AuctionsExperiments

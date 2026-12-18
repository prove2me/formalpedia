-- Prove2me | Theorems.hex_ee.hex_b1.Thm_AuctionsExperiments_proposition_5
-- name    : AuctionsExperiments.proposition_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:51.385771+00:00
-- url     : https://prove2.me/theorems/eeb11f4a-6552-5c2b-874d-bbd0a95433ae
-- title:
--   Proposition 5 — with a reserve price, first-price is most accurate, and a lower reserve is more accurate
-- statement:
--   In the baseline model ($n\ge2$, MLRP of $(F_\theta)$) with a reserve price: (1) for every $r\ge0$, every standard auction $\psi$ and all symmetric monotone reserve-price equilibria of the first-price auction and of $\psi$ with reserve $r$, $G^{1st,r}$ is more accurate than $G^{\psi,r}$ provided $(G^{\psi,r}_\theta)$ satisfies the MLRP; (2) $G^{1st,r'}$ is more accurate than $G^{1st,r}$ whenever $0\le r'<r$.
--
--   Differences from the source:
--   - reading: “the winner pays max{r, ψ_1}; all other bidders pay ψ_ℓ” → a highest-ranked bidder with b_(1) < r does not win and pays ψ_1(b), like every non-winner; reason: literal reading; on the equilibrium path all bids below r are 0, where ψ_ℓ = 0
--   - encoding: b_θ : I_θ → [r, ∞) ∪ {0}, strictly increasing and continuous for v ≥ r, b_θ(r) = r, b_θ(v) = 0 for v < r → IsReserveEq: the same conditions on I_θ, with b_θ(r) = r required when r ∈ I_θ, and best responses among all bids in ℝ_+; reason: b_θ(r) is only defined for r ∈ I_θ
--   - encoding: standard auction: payments increasing, symmetric, ψ_ℓ = 0 when b_(ℓ) = 0 → IsStandardAuction also requires each ψ_ℓ measurable (monotone symmetric functions on ℝ^n need not be Borel); reason: expected payments must be defined; every payment rule used in the paper is measurable
--   - reading: ties broken by an arbitrary tie-breaking rule → a deterministic TieBreak (any strict ranking consistent with the bids), quantified universally and separately for each auction; reason: ties occur with probability zero in a symmetric monotone equilibrium (atomless bids), so the rule never matters; every rule is covered
--   - reading: one equilibrium is fixed per auction; results do not depend on which (p. 9) → every symmetric monotone equilibrium of each auction involved (including the first-price auction) is quantified universally; reason: p. 9: the results hold for any equilibrium; for auctions with a unique equilibrium this is the same statement
--   - reading: (G^ψ_θ) satisfies the MLRP (the MLRP is defined on p. 8 through densities) → FamilyMLRP: G_θ′ ≤_lr G_θ for all θ > θ′ in Θ, with densities w.r.t. a common dominating measure (Shaked–Shanthikumar 1.C); reason: bid distributions need not have Lebesgue densities; requiring one would exclude equilibria
--   - reading: density f_θ continuous and strictly positive on (v̲_θ, v̄_θ); MLRP pointwise → the density version is fixed to vanish off (v̲_θ, v̄_θ); the MLRP inequality is required for this version at all v > v′; reason: the MLRP is a pointwise condition on a version of the densities; this is the version the paper uses
--   - reading: a group of n buyers → 2 ≤ n; reason: the model is an auction among competing buyers; the paper’s formulas (F_θ^{n−1}, (n−2) in b^3rd) presuppose n ≥ 2, and with n = 1 no symmetric monotone first-price equilibrium exists
--   - encoding: right inverse G^{-1}(x) = sup{b ∈ supp G : G(b) ≤ x}, sup ∅ = 0 (footnote 9) → rightInv in EReal (sup = +∞ for an unbounded set), Measure.support for supp; reason: bid supports can be unbounded; a real sSup would be 0 there
--   - encoding: G_θ(b) = F_θ((b_θ)^{-1}(b)) (p. 9) → bidLaw = push-forward of F_θ by β θ; cdf G_θ(b) = G_θ((−∞, b]); reason: the same distribution (Appendix A.1); β θ is continuous on I_θ, which carries F_θ, so the push-forward is not degenerate
-- source:
--   arXiv:2609.21168v1, Proposition 5, p. 23

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_4f.hex_c0.Def_AuctionsExperiments_Reserve

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AuctionsExperiments

/-- Proposition 5 (arXiv:2609.21168v1, p. 23). (1) For any reserve price `r ≥ 0`, any standard
auction `ψ` and any symmetric monotone reserve-price equilibria of the first-price auction and of
`ψ` (reserve `r`), `G^{1st,r}` is more accurate than `G^{ψ,r}` provided `(G^{ψ,r}_θ)` satisfies
the MLRP. (2) `G^{1st,r'}` is more accurate than `G^{1st,r}` whenever `0 ≤ r' < r`. -/
theorem proposition_5 (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n) :
    (∀ r : ℝ, 0 ≤ r → ∀ ψ : Fin n → (Fin n → ℝ) → ℝ, IsStandardAuction ψ →
      ∀ (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ),
        IsReserveEq E n (kthPrice n 1) tb₁ r β₁ → IsReserveEq E n ψ tb r β →
        FamilyMLRP E.Θ (bidLaw E β) → MoreAccurate E.Θ (bidLaw E β₁) (bidLaw E β)) ∧
    (∀ r' r : ℝ, 0 ≤ r' → r' < r → ∀ (tb' tb : TieBreak n) (β' β : ℝ → ℝ → ℝ),
      IsReserveEq E n (kthPrice n 1) tb' r' β' → IsReserveEq E n (kthPrice n 1) tb r β →
      MoreAccurate E.Θ (bidLaw E β') (bidLaw E β)) := by sorry

end AuctionsExperiments

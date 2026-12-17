-- Prove2me | Theorems.hex_e1.hex_84.Thm_PrivPrivSPA_surplus_add_revenue
-- name    : PrivPrivSPA.surplus_add_revenue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:18:08.643555+00:00
-- url     : https://prove2.me/theorems/e184747d-2f15-5769-a969-3d28cccd8f67
-- title:
--   Bidder surplus and revenue sum to auction welfare
-- statement:
--   Consider a second-price auction with at least two bidders and an arbitrary information structure. For every mixed strategy profile supported on the bid interval, $$\mathrm{BS}(I,\sigma)+\mathrm{Rev}(I,\sigma)=\mathrm{WEL}(I,\sigma).$$ The identity also applies away from equilibrium.
-- source:
--   Liu, Tang, Wang and Zhang, https://arxiv.org/pdf/2604.24530v2, Section 2, payoff definitions pp. 8–9, and Appendix B, proof of Theorem 4.1, p. 30.

import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game
open PrivPrivSPA MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem PrivPrivSPA.surplus_add_revenue {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N)
    (S : Fin N → Type) [∀ i, MeasurableSpace (S i)] (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) (hσ : ∀ i, InBidSpace P.vbar (σ i)) :
    I.surplus σ + I.revenue σ = I.welfare σ := by sorry

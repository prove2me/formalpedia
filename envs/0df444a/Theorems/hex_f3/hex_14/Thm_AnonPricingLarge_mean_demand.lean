-- Prove2me | Theorems.hex_f3.hex_14.Thm_AnonPricingLarge_mean_demand
-- name    : AnonPricingLarge.mean_demand
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:08.927593+00:00
-- url     : https://prove2.me/theorems/f31470a3-2865-5e50-b397-fb7ab69c4b54
-- title:
--   Truncated Poisson demand bounds finite-market price revenue
-- statement:
--   Let independent buyers accept a common price $p\ge0$ with probabilities $q_i$, let $k$ be the supply, and write $H_k(s)=\mathbb E[\min(k,\operatorname{Poisson}(s))]$. For any finite family of buyers,
--   $$pH_k\left(\sum_i q_i\right)\le \mathrm{AP}_k(F).$$
--   This gives a finite-market constraint on total demand at each price in the Poisson comparison.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Sections 3.2–3.3, Proposition 3 and equation (7). Finite-market one-sided comparison with the Poisson mean of total demand.

import Definitions.hex_1c.hex_ba.Def_AnonPricingLarge_AP
import Definitions.hex_4e.hex_fb.Def_AnonPricingLarge_earStar
import Definitions.hex_58.hex_a0.Def_AnonPricingLarge_betaStar

open AnonPricingLarge MeasureTheory Set Filter Topology
open scoped BigOperators

theorem AnonPricingLarge.mean_demand {n : ℕ} (k : ℕ) (p : ℝ) (hp : 0 ≤ p) (F : Fin n → ProbabilityMeasure ℝ) :
    ENNReal.ofReal (p*poissonMinMean k (∑ i, (F i : Measure ℝ).real (Ici p))) ≤ AP k F := by sorry

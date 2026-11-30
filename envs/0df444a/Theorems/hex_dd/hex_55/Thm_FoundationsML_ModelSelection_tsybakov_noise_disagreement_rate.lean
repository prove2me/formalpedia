-- Prove2me | Theorems.hex_dd.hex_55.Thm_FoundationsML_ModelSelection_tsybakov_noise_disagreement_rate
-- name    : FoundationsML.ModelSelection.tsybakov_noise_disagreement_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:44:23.888624+00:00
-- url     : https://prove2.me/theorems/dd5505e3-fabc-568d-8b31-98ceb971929d
-- title:
--   Tsybakov noise: $\mathbb P(\operatorname{sgn}h\ne\operatorname{sgn}h^*)\le(1+B)(R(h)-R^*)^{\kappa/(\kappa+1)}$
-- statement:
--   Under Tsybakov's low-noise condition, the probability of disagreeing with the Bayes classifier is bounded by a power of the excess error.
--
--   Let $D_{\mathcal X}$ be a probability distribution on $\mathcal X$ and $\eta:\mathcal X\to[0,1]$ a measurable conditional probability, with Bayes score $h^*=\eta-\frac12$. Assume **Tsybakov's noise condition** with constants $B\ge0$ and $\kappa\ge0$:
--   $$\mathbb P_{x\sim D_{\mathcal X}}\big(|2\eta(x)-1|\le t\big)\le B\,t^\kappa\qquad\text{for all }t>0 .$$
--   Then for every measurable scoring function $h$,
--   $$D_{\mathcal X}\big(\operatorname{sgn}h\ne\operatorname{sgn}h^*\big)\le(1+B)\,\big(R(h)-R^*\big)^{\frac{\kappa}{\kappa+1}} .$$
--   Here the disagreement set is $\{h<0\le h^*\}\cup\{h^*<0\le h\}$, i.e. $\operatorname{sgn}0=+1$.
--
--   This is the classical equivalence between Tsybakov's noise exponent and a "variance–excess-risk" relation: the variance of the excess loss $1_{\operatorname{sgn}h(x)\ne y}-1_{\operatorname{sgn}h^*(x)\ne y}$ is at most $D_{\mathcal X}(\operatorname{sgn}h\ne\operatorname{sgn}h^*)$. With $\kappa=0$ the bound is trivial. As $\kappa\to\infty$ the disagreement probability becomes linear in the excess error, which is the source of fast $O(1/m)$ rates for empirical risk minimization under low noise.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Lemma 4.5 (p. 75); A. B. Tsybakov, Optimal aggregation of classifiers in statistical learning, Ann. Statist. 32 (2004), Proposition 1

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Rate form of Tsybakov's margin condition (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Lemma 4.5, p. 75; Tsybakov 2004, Proposition 1): if
`P(|2η − 1| ≤ t) ≤ B t^κ` for all `t > 0` (with `B, κ ≥ 0`), then
`P(sgn h ≠ sgn h*) ≤ (1 + B) (R(h) − R*)^{κ/(κ+1)}`. -/
theorem tsybakov_noise_disagreement_rate {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (B κ : ℝ) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (htsy : ∀ t > 0, DX.real {x | |2 * η x - 1| ≤ t} ≤ B * t ^ κ)
    (h : X → ℝ) (hh_meas : Measurable h) :
    DX.real {x | (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)} ≤
      (1 + B) * (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)) ^ (κ / (κ + 1)) := by sorry

end FoundationsML.ModelSelection

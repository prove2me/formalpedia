-- Prove2me | Theorems.hex_e9.hex_3d.Thm_FoundationsML_ModelSelection_hinge_loss_excess_error_bound
-- name    : FoundationsML.ModelSelection.hinge_loss_excess_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:15:10.275538+00:00
-- url     : https://prove2.me/theorems/e93dc629-48ee-429f-9d69-60b17f9adc57
-- title:
--   Hinge loss: $R(h)-R^*\le L_\Phi(h)-L^*_\Phi$
-- statement:
--   Excess-error bound for the hinge loss (Theorem 4.7 with $s=1$, $c=\tfrac12$).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, let $\eta(x)=\mathbb P[y=+1\mid x]\in[0,1]$ be measurable, let $h^*=\eta-\tfrac12$ be the Bayes scoring function with error $R^*$, and let $\Phi(u)=\max(0,1+u)$ be the hinge loss. Let $h^*_\Phi:X\to\mathbb R$ be a measurable pointwise minimizer of $L_\Phi(x,v)=\eta(x)\max(0,1-v)+(1-\eta(x))\max(0,1+v)$ with finite expected loss $L^*_\Phi$. Then for every measurable $h:X\to\mathbb R$ with finite expected hinge loss $L_\Phi(h)$,
--   $$R(h)-R^*\le L_\Phi(h)-L^*_\Phi.$$
--
--   The excess classification error is bounded linearly by the excess hinge loss, the loss minimized by support vector machines. It is the hinge-loss instance of the list after Theorem 4.7.
--
--   **Formalization Note.** Hypotheses are those of `convex_surrogate_bound_v2` with $\Phi(u)=\max(0,1+u)$; convexity and monotonicity of $\Phi$ are proved.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, Theorem 4.7 (p. 76) with the hinge-loss constants s = 1, c = 1/2 listed on p. 77

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Theorem 4.7 instantiated for the hinge loss `Φ(u) = max(0, 1 + u)` (`s = 1`, `c = 1/2`;
Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 77):
`R(h) − R* ≤ L_Φ(h) − L*_Φ`. -/
theorem hinge_loss_excess_error_bound {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η (fun t => max 0 (1 + t)) x (hΦstar x) ≤
      PhiLossPointwise η (fun t => max 0 (1 + t)) x u)
    (hΦstar_int : Integrable
      (fun x => PhiLossPointwise η (fun t => max 0 (1 + t)) x (hΦstar x)) DX)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => max 0 (1 + t)) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      ExpectedPhiLoss DX η (fun t => max 0 (1 + t)) h -
        ExpectedPhiLoss DX η (fun t => max 0 (1 + t)) hΦstar := by sorry

end FoundationsML.ModelSelection

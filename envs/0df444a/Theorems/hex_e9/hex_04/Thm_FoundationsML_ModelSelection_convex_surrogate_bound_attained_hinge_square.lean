-- Prove2me | Theorems.hex_e9.hex_04.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_attained_hinge_square
-- name    : FoundationsML.ModelSelection.convex_surrogate_bound_attained_hinge_square
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:52:08.66928+00:00
-- url     : https://prove2.me/theorems/e904ddde-7b3e-5c74-ba97-c24eb7897ec9
-- title:
--   Theorem 4.7 is attained for the hinge ($s=1$) and the square / squared hinge ($s=2$) losses
-- statement:
--   The bound $R(h)-R^*\le2c\,(\mathcal L_\Phi(h)-\mathcal L_\Phi^*)^{1/s}$ of Theorem 4.7 holds with equality for the hinge, square and squared hinge losses.
--
--   Theorem 4.7 gives $R(h)-R^*\le2c\,(\mathcal L_\Phi(h)-\mathcal L_\Phi^*)^{1/s}$. The book applies it to the hinge loss $\Phi(u)=\max(0,1+u)$ with $s=1$, $c=\frac12$, giving $R(h)-R^*\le\mathcal L_\Phi(h)-\mathcal L_\Phi^*$. Exercises 4.2–4.3 apply it to the square loss $(1+u)^2$ and the squared hinge loss $\max(0,1+u)^2$ with $s=2$, $c=\frac12$, giving $R(h)-R^*\le(\mathcal L_\Phi(h)-\mathcal L_\Phi^*)^{1/2}$.
--
--   Fix $\theta\in[0,1]$, a one-point space $\mathcal X=\{\ast\}$ with the Dirac distribution, $\eta\equiv\frac{1-\theta}{2}$, and $h\equiv0$. The minimal pointwise risks are $\mathcal L^*=2\min(\eta,1-\eta)$ for the hinge loss and $\mathcal L^*=4\eta(1-\eta)$ for the two square losses. Then $R(h)-R^*=\theta$, and
--
--   1. **hinge loss:** $\theta=2\cdot\frac12\,(\mathcal L_\Phi(h)-\mathcal L_\Phi^*)^{1/1}$;
--   2. **square loss:** $\theta=2\cdot\frac12\,(\mathcal L_\Phi(h)-\mathcal L_\Phi^*)^{1/2}$;
--   3. **squared hinge loss:** $\theta=2\cdot\frac12\,(\mathcal L_\Phi(h)-\mathcal L_\Phi^*)^{1/2}$.
--
--   Hence for these losses the bound of Theorem 4.7 cannot be improved, at any level $\theta$ of the excess error.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Theorem 4.7 (p. 76), hinge loss s = 1, c = 1/2 (p. 77), Exercises 4.2-4.3 (p. 78)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The excess-error bound of Theorem 4.7 is attained for the hinge loss (`s = 1`, `c = 1/2`) and
for the square and squared hinge losses (`s = 2`, `c = 1/2`) (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Theorem 4.7, p. 76, p. 77 and Exercises 4.2–4.3):
on a one-point space with `η ≡ (1 − θ)/2` and `h ≡ 0`, `R(h) − R* = θ = 2c (L_Φ(h) − L*_Φ)^{1/s}`. -/
theorem convex_surrogate_bound_attained_hinge_square (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2) (fun _ => 0) -
        ScoringRisk (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
          (BayesScore (fun _ : Unit => (1 - θ) / 2)) = θ ∧
    θ = 2 * (1 / 2) * (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
        (fun t => max 0 (1 + t)) (fun _ => 0) -
      ∫ x, 2 * min ((fun _ : Unit => (1 - θ) / 2) x) (1 - (fun _ : Unit => (1 - θ) / 2) x)
        ∂(Measure.dirac ())) ^ (1 / 1 : ℝ) ∧
    θ = 2 * (1 / 2) * (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
        (fun t => (1 + t) ^ 2) (fun _ => 0) -
      ∫ x, 4 * (fun _ : Unit => (1 - θ) / 2) x * (1 - (fun _ : Unit => (1 - θ) / 2) x)
        ∂(Measure.dirac ())) ^ (1 / 2 : ℝ) ∧
    θ = 2 * (1 / 2) * (ExpectedPhiLoss (Measure.dirac ()) (fun _ : Unit => (1 - θ) / 2)
        (fun t => (max 0 (1 + t)) ^ 2) (fun _ => 0) -
      ∫ x, 4 * (fun _ : Unit => (1 - θ) / 2) x * (1 - (fun _ : Unit => (1 - θ) / 2) x)
        ∂(Measure.dirac ())) ^ (1 / 2 : ℝ) := by sorry

end FoundationsML.ModelSelection

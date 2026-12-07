-- Prove2me | Theorems.hex_f1.hex_7c.Thm_DbarRegularity_norm_superposition_remainder_and_fderiv_le
-- name    : DbarRegularity.norm_superposition_remainder_and_fderiv_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T10:47:03.978483+00:00
-- url     : https://prove2.me/theorems/f17cc90c-6b3e-5637-abd4-647e5236ff16
-- title:
--   Pointwise bound for the second-order remainder of a superposition operator and its derivative
-- statement:
--   Let $X,Y$ be real normed spaces, $U\subseteq\mathbb{C}$ open, $\rho,M,\varepsilon\in\mathbb{R}$ and $\Omega=U\times B_X(0,\rho)$. Let $f:\mathbb{C}\times X\to Y$ be $C^3$ on $\Omega$ with $\|D^mf\|\le M$ on $\Omega$ for $m\le3$, and let $f_0$ be $C^2$ on $\Omega$ with $\|D^m(f-f_0)\|\le\varepsilon$ on $\Omega$ for $m\le2$. Let $a,b:\mathbb{C}\to X$ be differentiable at $z\in U$ with $\|a(z)\|+\|b(z)\|<\rho$, and put
--   $$N(w)=f(w,a(w)+b(w))-f(w,a(w))-D_xf_0(w,0)\,b(w),$$
--   where $D_xf_0(w,0)$ is the derivative of $x\mapsto f_0(w,x)$ at $0$. Then, with $s=\|a(z)\|+\|b(z)\|$,
--   $$\|N(z)\|\le(Ms+\varepsilon)\|b(z)\|,\qquad \|DN(z)\|\le(Ms+\varepsilon)\big(\|b(z)\|+\|Db(z)\|\big)+M\|b(z)\|\,\|Da(z)\|.$$
--
--   Role: one of the inputs of `DbarRegularity.sobolevNorm_one_superposition_remainder_le` (the $W^{1,p}$ bound for the second-order remainder of a superposition operator on the unit disk); it is the pointwise form of that estimate.
--
--   **Formalization Note**: $\Omega$ is `U ×ˢ ball (0 : X) ρ`, $D^m$ is `iteratedFDeriv ℝ m` (the bounds are required at the points of $\Omega$), $D_xf_0(w,0)$ is `fderiv ℝ (fun x => f₀ (w, x)) 0`, $DN(z)$ is `fderiv ℝ N z` for the displayed $N$, and $Da(z)$, $Db(z)$ are `fderiv ℝ a z`, `fderiv ℝ b z`. The two bounds are stated as a conjunction.
-- source:
--   Standard; cf. D. McDuff, D. Salamon, J-holomorphic Curves and Symplectic Topology, 2nd ed., AMS 2012, Section 3.1 and Appendix B

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

namespace DbarRegularity

open Metric

/-- Pointwise bound for the second-order remainder of a superposition operator and its derivative.
Let `U ⊆ ℂ` be open and `Ω = U × B_X(0, ρ)`; let `f` be `C³` on `Ω` with derivatives of order `≤ 3`
bounded by `M`, `f₀` be `C²` on `Ω` with the derivatives of `f - f₀` of order `≤ 2` bounded by `ε`.
If `a, b : ℂ → X` are differentiable at `z ∈ U` and `‖a z‖ + ‖b z‖ < ρ`, then
`N w = f (w, a w + b w) - f (w, a w) - D_x f₀ (w, 0) (b w)` satisfies, with `s = ‖a z‖ + ‖b z‖`,
`‖N z‖ ≤ (M s + ε) ‖b z‖` and
`‖DN z‖ ≤ (M s + ε) (‖b z‖ + ‖Db z‖) + M ‖b z‖ ‖Da z‖`. -/
theorem norm_superposition_remainder_and_fderiv_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set ℂ) (hU : IsOpen U) (ρ M ε : ℝ) (f f₀ : ℂ × X → Y)
    (hf : ContDiffOn ℝ 3 f (U ×ˢ ball (0 : X) ρ)) (hf₀ : ContDiffOn ℝ 2 f₀ (U ×ˢ ball (0 : X) ρ))
    (hM : ∀ x ∈ U ×ˢ ball (0 : X) ρ, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m f x‖ ≤ M)
    (hε : ∀ x ∈ U ×ˢ ball (0 : X) ρ, ∀ m ≤ 2,
      ‖iteratedFDeriv ℝ m (fun y => f y - f₀ y) x‖ ≤ ε)
    (a b : ℂ → X) (z : ℂ) (hz : z ∈ U) (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (hab : ‖a z‖ + ‖b z‖ < ρ) :
    ‖f (z, a z + b z) - f (z, a z) - fderiv ℝ (fun x => f₀ (z, x)) 0 (b z)‖ ≤
        (M * (‖a z‖ + ‖b z‖) + ε) * ‖b z‖ ∧
      ‖fderiv ℝ (fun w => f (w, a w + b w) - f (w, a w) - fderiv ℝ (fun x => f₀ (w, x)) 0 (b w))
          z‖ ≤
        (M * (‖a z‖ + ‖b z‖) + ε) * (‖b z‖ + ‖fderiv ℝ b z‖) + M * ‖b z‖ * ‖fderiv ℝ a z‖ := by
  sorry

end DbarRegularity

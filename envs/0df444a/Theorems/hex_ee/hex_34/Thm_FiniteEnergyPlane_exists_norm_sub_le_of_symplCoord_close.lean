-- Prove2me | Theorems.hex_ee.hex_34.Thm_FiniteEnergyPlane_exists_norm_sub_le_of_symplCoord_close
-- name    : FiniteEnergyPlane.exists_norm_sub_le_of_symplCoord_close
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T16:06:41.549+00:00
-- url     : https://prove2.me/theorems/ee34a9fa-103f-5389-bf7c-73a9d1cbb300
-- title:
--   Closeness in symplectization coordinates gives relative closeness in ℝ⁴ to first order
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped, and write $[y]=(a(y),x(y))\in\mathbb R\times S$ for the symplectization coordinates of $y=e^{2a}x\ne0$.
--
--   There is $C>0$ such that the following holds for all $f,f_0:\mathbb C\to\mathbb R^4$, $x\in\mathbb C$ and $\eta,\eta',B$. Suppose that $f(x),f_0(x)\ne0$, that $[f]$ and $[f_0]$ are differentiable at $x$, and that
--   $$\eta\le\tfrac12,\qquad|[f(x)]-[f_0(x)]|\le\eta,\qquad\|D[f](x)-D[f_0](x)\|\le\eta',\qquad\|D[f_0](x)\|\le B.$$
--   Then
--   $$|f(x)-f_0(x)|\le C\eta|f_0(x)|,\qquad\|Df(x)-Df_0(x)\|\le C(\eta'+B\eta)|f_0(x)|.$$
--
--   Role: converts $\mathbb R$-invariant estimates in $\mathbb R\times S$ into weighted estimates in $\mathbb R^4$. Used for `FiniteEnergyPlane.exists_diffeo_close_of_isExpC1Close_puncturedDisk`.
--
--   **Formalization Note** $[y]$ is `symplCoord H y`, with the maximum norm on $\mathbb R\times\mathbb R^4$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- Closeness in the symplectization coordinates gives relative closeness in `V 1 = ℝ⁴`, to first order. Let `S = H⁻¹(1)` be
strictly star-shaped. There is `C > 0` such that for all `f, f₀ : ℂ → V 1` and `x` with `f x, f₀ x ≠ 0` whose symplectization coordinates
are differentiable at `x`: if these coordinates differ at `x` by at most `η ≤ 1/2`, their derivatives at `x` by at most `η'`, and the
derivative of those of `f₀` is at most `B`, then `‖f x - f₀ x‖ ≤ C η ‖f₀ x‖` and `‖Df(x) - Df₀(x)‖ ≤ C (η' + B η) ‖f₀ x‖`. -/
theorem exists_norm_sub_le_of_symplCoord_close (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₀ : ℂ → V 1) (x : ℂ) (η η' B : ℝ), f x ≠ 0 → f₀ x ≠ 0 →
      DifferentiableAt ℝ (fun y => symplCoord H (f y)) x →
      DifferentiableAt ℝ (fun y => symplCoord H (f₀ y)) x → η ≤ 1 / 2 →
      dist (symplCoord H (f x)) (symplCoord H (f₀ x)) ≤ η →
      ‖fderiv ℝ (fun y => symplCoord H (f y)) x - fderiv ℝ (fun y => symplCoord H (f₀ y)) x‖ ≤ η' →
      ‖fderiv ℝ (fun y => symplCoord H (f₀ y)) x‖ ≤ B →
      ‖f x - f₀ x‖ ≤ C * η * ‖f₀ x‖ ∧
        ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ ≤ C * (η' + B * η) * ‖f₀ x‖ := by
  sorry

end FiniteEnergyPlane

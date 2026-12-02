-- Prove2me | Theorems.hex_fb.hex_9e.Thm_GPhNGIDiffusion_OccupationCLT_uniform_second_moment
-- name    : GPhNGIDiffusion.OccupationCLT.uniform_second_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:31:08.14543+00:00
-- url     : https://prove2.me/theorems/fb9ed148-df83-58db-93ad-346d485d0799
-- title:
--   Uniform-in-time second moment $\mathbb E|X^x_t|^2\le C(1+|x|^2)$
-- statement:
--   Let $X^x$ be the limiting diffusion (1.1) started at $x\in\mathbb R^d$. There is a constant $C>0$ such that for all $x\in\mathbb R^d$ and all $t\ge0$
--   $$\mathbb E|X^x_t|^2\le C\,(1+|x|^2).$$
--
--   The bound is uniform in time, unlike the growing bound $e^{Ct}(|x|^2+1)$ of Lemma 3.4. It is the case $\ell=1$ of the Lyapunov estimate (e:Vm) of Lemma A.1, $\mathbb E V(X^x_t)\le e^{-c_1t}V(x)+\breve c_1/c_1$, combined with $\hat c_1|y|^2\le V(y)\le\hat C_1|y|^2+\hat C_2+\hat c_2$. In the proof of Theorem 1.3 it gives $\mathbb E|f(X^x_t)-f(x)|/\sqrt t\to0$ for the Stein solution $f$, which grows at most quadratically.
--
--   **Formalization Note** The second moment is a lower Lebesgue integral of $\|X^x_t\|_e^2$ in $[0,\infty]$.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1, Appendix A, Lemma A.1 (Lyapunov function V of Dieker-Gao): estimate E V^l(X_t^x) <= e^{-c_1 t} V^l(x) + c_l(1-e^{-c_1 t})/c_1, bounds c|y|^2 <= V(y) <= C|y|^2 + C', and mu(|.|^{2l}) <= C

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

/-- Uniform-in-time second moments (Lemma A.1, estimate `E V(X^x_t) ≤ e^{−c₁t}V(x) + c̆₁/c₁`
together with `ĉ₁|y|² ≤ V(y) ≤ Ĉ|y|² + Ĉ'`): there is `C > 0` with
`E|X^x_t|² ≤ C(1 + |x|²)` for all `x` and all `t ≥ 0`. -/
theorem uniform_second_moment {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E d) (t : ℝ≥0),
      ∫⁻ ω, ‖X x t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C * (1 + ‖x‖ ^ 2)) := by sorry

end GPhNGIDiffusion.OccupationCLT

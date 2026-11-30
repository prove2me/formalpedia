-- Prove2me | Theorems.hex_f7.hex_fb.Thm_IncoherentPurity_Adaptive_np_conformal_reduction
-- name    : IncoherentPurity.Adaptive.np_conformal_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:05:45.165031+00:00
-- url     : https://prove2.me/theorems/f7fbb89c-530b-476b-ac3b-f44e3ea805d2
-- title:
--   Conformal change of variables for real-analytic functions
-- statement:
--   **Conformal change of variables for real-analytic functions (Nacu–Peres, proof of Theorem 19).**
--
--   Let $0<a\le b<1$, and let $f$ be real analytic at every point of $[a,b]$. Then there are parameters $t,c>0$ and an integer $n\ge1$, real coefficients $(d_k)$, and a radius $r$ with the following properties. Set
--   $$u(x)=\frac{(x-a+t)(b-a+2t)}{c\,(b+t-x)},\qquad \varphi(x)=\frac{1-u(x)^n}{1+u(x)^n}.$$
--   Then:
--
--   1. $u(x)<1$ and $\varphi(x)<r$ for every $x\in[a,b]$;
--   2. $\sum_k|d_k|\,r^k<\infty$;
--   3. for every $x\in[a,b]$,
--   $$f(x)=\sum_kd_k\,\varphi(x)^k .$$
--
--   Geometrically, a lens domain $E\supset[a,b]$, bounded by two circular arcs through $a-t$ and $b+t$ that meet at angle $\pi/n$, is mapped onto the unit disk by $\varphi=g_2\circ g_1^n$. Here $g_1(z)=\frac c{z-(a-t)}-\frac c{(b+t)-(a-t)}$ is the Möbius map of equation (16), so that $u=1/g_1$, and $g_2(z)=1-\frac2{1+z}$. The holomorphic extension of $f$ composed with $\varphi^{-1}$ is holomorphic on the disk, and its Taylor series converges past $\varphi([a,b])$. This reduces the general real-analytic case to power series in a function that itself has a fast simulation.
-- source:
--   Nacu, Peres, Fast simulation of new coins from old, Ann. Appl. Probab. 15(1A) 2005, arXiv:math/0309222, Theorem 19 proof, Eq. (16) (pp.16-17)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Nacu–Peres 2005, **Theorem 19** (p. 16–17), the complex-analytic (conformal) step of the proof:
if `f` is real analytic on `[a,b] ⊂ (0,1)`, choose a lens `E ⊃ [a,b]` bounded by two circles
through `a - t` and `b + t` meeting at angle `π/n`, inside the domain of the holomorphic extension
of `f`. With `g₁(z) = c/(z-(a-t)) - c/((b+t)-(a-t))` (eq. (16)) and `g₂(z) = 1 - 2/(1+z)`, the map
`φ = g₂ ∘ g₁ⁿ` sends `E` onto the unit disk, `c` large gives `g₁ > 1` on `[a,b]`, and
`F = f ∘ φ⁻¹` is holomorphic on the unit disk, hence equal to its Taylor series `∑ d_k y^k` there.

In coordinates: `u(x) = 1/g₁(x) = (x-a+t)(b-a+2t)/(c(b+t-x))`, `φ(x) = (1-u(x)ⁿ)/(1+u(x)ⁿ)`.
Natural language: there are `t, c > 0`, `n ≥ 1`, real coefficients `d_k` and a radius `r` with
`u < 1` and `φ < r` on `[a,b]`, `∑ |d_k| r^k < ∞`, and `f(x) = ∑ d_k φ(x)^k` for `x ∈ [a,b]`. -/
theorem np_conformal_reduction (a b : ℝ) (f : ℝ → ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hf : ∀ x ∈ Set.Icc a b, AnalyticAt ℝ f x) :
    ∃ (t c : ℝ) (n : ℕ) (d : ℕ → ℝ) (r : ℝ), 0 < t ∧ 0 < c ∧
      (∀ x ∈ Set.Icc a b, ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) < 1) ∧
      (∀ x ∈ Set.Icc a b, ((1 - ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) / (1 + ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n)) < r) ∧
      0 < n ∧ Summable (fun k => |d k| * r ^ k) ∧
      ∀ x ∈ Set.Icc a b, HasSum (fun k => d k * ((1 - ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n) / (1 + ((x - a + t) * (b - a + 2*t) / (c * (b + t - x))) ^ n)) ^ k) (f x) := by
  sorry

end IncoherentPurity.Adaptive

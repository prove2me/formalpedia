-- Prove2me | Theorems.hex_f8.hex_c5.Thm_RoughSurfaceScattering_Gimp_offdiag_decay
-- name    : RoughSurfaceScattering.Gimp_offdiag_decay
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T04:50:47.762513+00:00
-- url     : https://prove2.me/theorems/f8c54cf2-5256-5b86-a10b-ef82b0780237
-- title:
--   Uniform off-diagonal decay of the impedance Green's function and its derivatives up to second order
-- statement:
--   Let $k>0$, $a,B\in\mathbb R$ and $\varepsilon>0$, and let $G(x,y)=G_k^{+(I)}(x,y;a)$ be the impedance Green's function of $\{x_2>a\}$. Then there is $C$ such that the following holds for all $x,y$ with $a<x_2\le B$, $a<y_2\le B$ and $|x-y|\ge\varepsilon$, and for every $v\in\mathbb R^2$ with $|v|\le1$. Each of
--   $$G(x,y),\quad D_xG(x,y),\quad D_x^2G(x,y),\quad \nabla_yG(x,y)\cdot v,\quad D_x(\nabla_yG\cdot v)(x,y),\quad D_x^2(\nabla_yG\cdot v)(x,y)$$
--   has norm at most $C(1+|x_1-y_1|)^{-3/2}$.
--
--   This is the single kernel estimate behind the $C^2$ decay of the layer-potential kernels near a point (`Gimp_kernel_decay_c2_upper`) and the uniform line-to-curve decay (`Gimp_line_curve_decay`).
--
--   *Proof sketch.*
--   1. Write $G=\Phi_k(x,y)-\Phi_k(x,y')+P_k(x-y')$ with $y'=(y_1,2a-y_2)$.
--   2. On $\{|x-y|\ge\varepsilon\}$ with $x_2,y_2\in(a,B]$, all terms are smooth. For $|x_1-y_1|$ bounded, the bound is just a uniform bound on a set with compact closure in $x_1-y_1$.
--   3. For $|x_1-y_1|\to\infty$:
--      - the image difference $\Phi_k(x,y)-\Phi_k(x,y')$ decays like $|x-y|^{-3/2}$ with all derivatives (Hankel asymptotics; the leading $|x-y|^{-1/2}$ terms cancel to first order);
--      - $P_k(z)$ decays like $|z|^{-3/2}$ with derivatives, uniformly for $z_2$ in compact sets (Chandler-Wilde 1997, Lemma 2.2).
-- source:
--   S. N. Chandler-Wilde, Impedance problem for scattering by an infinite rough surface, Math. Methods Appl. Sci. 20 (1997), Lemma 2.2 / Thm. 2.1 (bounds $|G(x,y)|\le C(1+x_2-a)(1+y_2-a)|x-y|^{-3/2}$ and the same for derivatives, for $|x-y|\ge\epsilon$); S. N. Chandler-Wilde and B. Zhang, Proc. R. Soc. Lond. A 454 (1998), Lemma 2.1; C. Wu and J. Yang, arXiv:2406.06129v2, Lemma 2.1.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem Gimp_offdiag_decay (k : ℝ) (hk : 0 < k) (a B ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x y : R2, a < x 1 → x 1 ≤ B → a < y 1 → y 1 ≤ B → ε ≤ ‖x - y‖ →
      ∀ v : R2, ‖v‖ ≤ 1 →
      ‖Gimp k a 1 x y‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => Gimp k a 1 x' y) x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => Gimp k a 1 x' y) x'') x‖ ≤
        C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun y' => Gimp k a 1 x y') y v‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x‖ ≤
        C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => fderiv ℝ (fun y' => Gimp k a 1 x' y') y v) x'')
          x‖ ≤ C * (1 + |x 0 - y 0|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering

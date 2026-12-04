-- Prove2me | Theorems.hex_e5.hex_0f.Thm_RoughSurfaceScattering_dPhi_line_decay
-- name    : RoughSurfaceScattering.dPhi_line_decay
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T04:46:20.699805+00:00
-- url     : https://prove2.me/theorems/e50f70af-0e91-50b2-86f8-e0207c8d2deb
-- title:
--   Continuity and |t|^{-3/2} decay of the half-plane Dirichlet kernel along a line below the observation point
-- statement:
--   Let $k>0$, let $h\in\mathbb R$, and let $x\in\mathbb R^2$ with $x_2>h$. Write $\Phi_k(x,y)=\tfrac i4H_0^{(1)}(k|x-y|)$. Then:
--   - $t\mapsto\partial_{y_2}\Phi_k(x,(t,h))$ is continuous on $\mathbb R$;
--   - there is $C$ with
--   $$\big|\partial_{y_2}\Phi_k(x,(t,h))\big|\le C(1+|t|)^{-3/2}\qquad(t\in\mathbb R).$$
--
--   This is the decay of the kernel of the half-plane Dirichlet representation $2\partial_{y_2}\Phi_k$ along the line $\{y_2=h\}$.
--
--   *Proof sketch.*
--   1. We have
--   $$\partial_{y_2}\Phi_k(x,y)=\tfrac{ik}{4}H_1^{(1)}(k|x-y|)\frac{x_2-y_2}{|x-y|}.$$
--   2. On the line $y=(t,h)$, $|x-y|\ge x_2-h>0$, so there is no singularity. The expression is continuous in $t$, since $H_1^{(1)}$ is smooth on $(0,\infty)$.
--   3. For large $|t|$, $|H_1^{(1)}(r)|\le Cr^{-1/2}$ and $|x-y|\sim|t|$, so the modulus is $O\big((x_2-h)\,|t|^{-3/2}\big)$. For bounded $|t|$ it is bounded.
-- source:
--   D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, eqs. (3.105)-(3.106) and Sect. 3.4 (Hankel function asymptotics); S. N. Chandler-Wilde and B. Zhang, SIAM J. Appl. Math. 58 (1998), Lemma 2.1 (bound on the half-plane Dirichlet Green's function kernel); C. Wu and J. Yang, arXiv:2406.06129v2, Sect. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem dPhi_line_decay (k : ℝ) (hk : 0 < k) (h : ℝ) (x : R2) (hx : h < x 1) :
    Continuous (fun t : ℝ => dPhi_dy2 k x (pt t h)) ∧
    ∃ C : ℝ, ∀ t : ℝ, ‖dPhi_dy2 k x (pt t h)‖ ≤ C * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
  sorry

end RoughSurfaceScattering

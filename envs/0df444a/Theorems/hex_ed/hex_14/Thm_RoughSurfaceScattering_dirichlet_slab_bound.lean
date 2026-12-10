-- Prove2me | Theorems.hex_ed.hex_14.Thm_RoughSurfaceScattering_dirichlet_slab_bound
-- name    : RoughSurfaceScattering.dirichlet_slab_bound
-- status  : Open
-- author  : @もち
-- created : 2026-12-10T14:54:28.98602+00:00
-- url     : https://prove2.me/theorems/ed146402-6771-58fd-82c4-5704ebb7f5fd
-- title:
--   A priori sup bound in the slab between the strip and the polynomial-growth region
-- statement:
--   Let $k>0$ and let $\Gamma=\{(s,f(s))\}$ be the graph of a $BC^{1,1}$ function $f$, with $D^+=\{x_2>f(x_1)\}$ the domain above it. Fix $h>\sup f$. Let $w\in C^2(D^+)$ solve $\Delta w+k^2w=0$ in $D^+$ and vanish on $\Gamma$. Assume the following.
--   - $w$ is $BC^1$ on the closed strip $\{x\in\overline{D^+}: x_2\le h\}$, that is, $w$ and $\nabla w$ extend continuously there and are bounded.
--   - $w$ has polynomial growth uniformly in $x_1$: there are $\beta,C$ with $|x_2|^{\beta}|w(x)|\le C$ for $x_2\ge 1$.
--   - $w$ satisfies the upward propagating radiation condition: for some $h_0$ and some $\varphi\in L^\infty(\mathbb R)$ we have $w(x)=2\int_{\mathbb R}\partial_{y_2}\Phi_k(x,(t,h_0))\,\varphi(t)\,dt$ for $x_2>h_0$.
--
--   Then $w$ is bounded on the slab $\{x\in D^+: h\le x_2<1\}$:
--   $$\sup_{x\in D^+,\ h\le x_2<1}|w(x)|<\infty .$$
--
--   The slab is the only region not already covered by the hypotheses. It lies above the strip where $BC^1$ regularity is assumed and below the height $x_2=1$ where the growth bound starts. The statement is a consequence of the uniqueness theorem $w\equiv0$. It is needed on its own as the a priori boundedness that lets the Rellich-type energy argument for uniqueness run: the line integrals at $x_1=\pm A$ must stay bounded as $A\to\infty$. If $h\ge 1$ the slab is empty and there is nothing to prove.
-- source:
--   S. N. Chandler-Wilde and B. Zhang, A uniqueness result for scattering by infinite rough surfaces, SIAM J. Appl. Math. 58 (1998) 1774-1790 (a priori boundedness used in the uniqueness argument); C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem dirichlet_slab_bound (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ))
    (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
    (hH : IsHelmholtzOn (Dplus f) k w)
    (hgr : ∃ β C : ℝ, ∀ x ∈ Dplus f, 1 ≤ |x 1| → |x 1| ^ β * ‖w x‖ ≤ C)
    (hrc : IsUPRC (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0) :
    ∃ C : ℝ, ∀ y ∈ Dplus f, h ≤ y 1 → y 1 < 1 → ‖w y‖ ≤ C := by
  sorry

end RoughSurfaceScattering

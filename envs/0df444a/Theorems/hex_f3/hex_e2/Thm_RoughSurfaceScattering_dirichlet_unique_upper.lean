-- Prove2me | Theorems.hex_f3.hex_e2.Thm_RoughSurfaceScattering_dirichlet_unique_upper
-- name    : RoughSurfaceScattering.dirichlet_unique_upper
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T12:19:48.032156+00:00
-- url     : https://prove2.me/theorems/f3e23a19-cb87-5fa9-bf02-3bd23941a6c9
-- title:
--   Uniqueness of the Dirichlet problem above a rough surface (Lemma 2.6)
-- statement:
--   Let $f\in BC^{1,1}(\mathbb R)$, $k>0$, $\Gamma=\{(s,f(s))\}$, $D^+=\{x_2>f(x_1)\}$. If $w\in C^2(D^+)$ solves $\Delta w+k^2w=0$ in $D^+$, is $BC^1$ on the strip $\overline{D^+}\setminus U^+_h$ ($h>\sup f$), grows at most polynomially in $|x_2|$, satisfies the upward propagating radiation condition (UPRC, Definition 2.2) and $w=0$ on $\Gamma$, then $w\equiv0$ in $D^+$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 2.6 (uniqueness of the Dirichlet problem), from S. N. Chandler-Wilde and B. Zhang, A uniqueness result for scattering by infinite rough surfaces, SIAM J. Appl. Math. 58 (1998) 1774-1790.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Uniqueness for the Dirichlet problem in the domain above the rough surface Γ = graph f
(Chandler-Wilde–Zhang 1998): a Helmholtz solution with k > 0 that is C² in the domain, BC¹ in the
strip next to Γ, of at most polynomial growth in x₂, satisfies the radiation condition and
vanishes on Γ, is identically zero. -/
theorem dirichlet_unique_upper (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ))
    (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
    (hH : IsHelmholtzOn (Dplus f) k w)
    (hgr : ∃ β C : ℝ, ∀ x ∈ Dplus f, 1 ≤ |x 1| → |x 1| ^ β * ‖w x‖ ≤ C)
    (hrc : IsUPRC (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0) :
    ∀ x ∈ Dplus f, w x = 0 := by
  sorry

end RoughSurfaceScattering

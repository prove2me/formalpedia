-- Prove2me | Theorems.hex_fa.hex_ae.Thm_RoughSurfaceScattering_Gimp_source_uprc_rep
-- name    : RoughSurfaceScattering.Gimp_source_uprc_rep
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T04:58:37.59148+00:00
-- url     : https://prove2.me/theorems/faae744a-602a-5e91-9a85-85278b40e20f
-- title:
--   Upward half-plane representation (UPRC) of the impedance Green's function and its source derivatives above the source
-- statement:
--   Let $k>0$ and $a\in\mathbb R$, and let $G(x,y)=G_k^{+(I)}(x,y;a)$ be the impedance Green's function of $\{x_2>a\}$. Fix $y$ with $y_2>a$, and fix $H>y_2$. Then there are a height $h_0\ge H$ and a density $\phi\in L^\infty(\mathbb R)$ such that
--   $$G(x,y)=2\int_{\mathbb R}\partial_{y_2}\Phi_k\big(x,(t,h_0)\big)\,\phi(t)\,dt\qquad(x_2>h_0).$$
--   Moreover, for every $v\in\mathbb R^2$ the same kind of representation holds for $x\mapsto\nabla_yG(x,y)\cdot v$, with its own $h_0\ge H$ and $\phi\in L^\infty$.
--
--   This is the representation part of the statement that $G(\cdot,y)\in\mathrm{UPRC}$ above the source, in the sense of Definition 2.2. Together with the decay estimate `Gimp_offdiag_decay`, the smoothness of $G$ and the Helmholtz property `Gimp_helmholtz_x`, it gives the full radiation property `Gimp_source_uprc`.
--
--   *Proof sketch.*
--   1. Choose $h_0\in(y_2,\infty)$ with $h_0\ge H$, and set $\phi(t)=G((t,h_0),y)$. Then $\phi$ is bounded, by continuity and the decay of $G$.
--   2. By the Fourier representation of the impedance Green's function (Chandler-Wilde 1997, eq. (2.3)), $G(\cdot,y)$ restricted to $x_2>h_0$ is a superposition of outgoing plane and evanescent waves. Hence it coincides with the upward-propagating continuation of its trace on $x_2=h_0$. The Dirichlet half-plane formula
--   $$2\int\partial_{y_2}\Phi_k(x,(t,h_0))\,\phi(t)\,dt$$
--   produces exactly that continuation.
--   3. For $\nabla_yG(\cdot,y)\cdot v$, differentiate the spectral representation in $y$. This is justified uniformly for $x_2\ge h_0>y_2$ by the exponential decay of the evanescent part.
-- source:
--   S. N. Chandler-Wilde, Impedance problem for scattering by an infinite rough surface, Math. Methods Appl. Sci. 20 (1997), Thm. 2.1 and eq. (2.3) (Fourier representation of G; G(.,y) satisfies the UPRC); C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Definition 2.2 and Sect. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem Gimp_source_uprc_rep (k : ℝ) (hk : 0 < k) (a : ℝ) (y : R2) (hay : a < y 1)
    (H : ℝ) (hyH : y 1 < H) :
    (∃ (h0 : ℝ) (φ : ℝ → ℂ), MemLp φ ⊤ volume ∧ Uplus h0 ⊆ Uplus H ∧
      ∀ x ∈ Uplus h0, Gimp k a 1 x y = 2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) ∧
    ∀ v : R2, ∃ (h0 : ℝ) (φ : ℝ → ℂ), MemLp φ ⊤ volume ∧ Uplus h0 ⊆ Uplus H ∧
      ∀ x ∈ Uplus h0, fderiv ℝ (fun y' => Gimp k a 1 x y') y v =
        2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t := by
  sorry

end RoughSurfaceScattering

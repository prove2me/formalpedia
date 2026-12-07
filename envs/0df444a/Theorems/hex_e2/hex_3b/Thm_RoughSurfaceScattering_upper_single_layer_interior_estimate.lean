-- Prove2me | Theorems.hex_e2.hex_3b.Thm_RoughSurfaceScattering_upper_single_layer_interior_estimate
-- name    : RoughSurfaceScattering.upper_single_layer_interior_estimate
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T08:28:00.58065+00:00
-- url     : https://prove2.me/theorems/e23b9bc8-03d3-56e5-b935-57219e318dd8
-- title:
--   Linear bound for the upper single-layer potential on bounded subdomains
-- statement:
--   Let $\Gamma=\{(s,f(s))\}$ with $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<\inf f$, and $G=G^{+(I)}_k(\cdot,\cdot;a)$. Let $D_0\subseteq D^+$ be open and bounded. Then there is $C$ such that for all $\psi\in BC^{0,\alpha}(\Gamma)$ and $x\in D_0$,
--   $$|\mathcal S\psi(x)|,\ |\nabla\mathcal S\psi(x)|\le C\|\psi\|_{0,\alpha,\Gamma}.$$
--
--   *Proof sketch.*
--   - Localise in the same way.
--   - The near part follows from Colton–Kress Thms 2.12 and 2.17, which give boundedness of $\mathcal S_0:C^{0,\alpha}\to C^{1,\alpha}(\overline{D^+})$ for kernel $\Phi_k$.
--   - The far and smooth parts follow from the kernel decay, contributing at most $C\|\psi\|_\infty$.
-- source:
--   D. Colton and R. Kress, Integral Equation Methods in Scattering Theory (Wiley 1983), Thms 2.12, 2.17, 2.23 (boundedness of layer potentials from Hölder spaces up to the boundary); S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Proc. R. Soc. Lond. A 455 (1999), Sec. 3; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_single_layer_interior_estimate (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f →
    ∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ C : ℝ, ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
        ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ ∧
        ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm0 f α ψ := by
  sorry

end RoughSurfaceScattering

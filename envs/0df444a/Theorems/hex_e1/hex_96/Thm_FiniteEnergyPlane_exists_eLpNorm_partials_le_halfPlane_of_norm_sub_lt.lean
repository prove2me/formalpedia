-- Prove2me | Theorems.hex_e1.hex_96.Thm_FiniteEnergyPlane_exists_eLpNorm_partials_le_halfPlane_of_norm_sub_lt
-- name    : FiniteEnergyPlane.exists_eLpNorm_partials_le_halfPlane_of_norm_sub_lt
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T11:28:06.91837+00:00
-- url     : https://prove2.me/theorems/e1964a5e-1b60-556d-880d-bb38dfcfb9da
-- title:
--   Perturbation stability of the half-plane L^p estimate for d_s + A d_t with totally real boundary
-- statement:
--   Let $1<p$, let $E$ be a finite-dimensional real vector space, $A:E\to E$ linear with $A^2=-1$, and $L\subseteq E$ a linear subspace with $E=L\oplus AL$. Write $H=\{z\in\mathbb C:\operatorname{Im}z>0\}$. Then there are $\delta>0$ and $C$ such that for every linear $B:E\to E$ with $\|B-A\|<\delta$ and every compactly supported $\xi:\mathbb C\to E$ which is continuous on $\{\operatorname{Im}z\ge0\}$, of class $C^1$ on $H$, satisfies $\xi(x)\in L$ for real $x$, and has partial derivatives $\xi_s,\xi_t\in L^p(H)$,
--   $$\|\xi_s\|_{L^p(H)}+\|\xi_t\|_{L^p(H)}\le C\,\|\xi_s+B\xi_t\|_{L^p(H)}.$$
--
--   Role: the a priori half-plane estimate for the frozen operator $\partial_s+A\partial_t$ with totally real boundary condition stays valid, with one constant, for all nearby $B$ (which need not be complex structures). It is the boundary counterpart of `JHolomorphic.exists_eLpNorm_fderiv_le_of_norm_sub_lt`.
--
--   **Formalization Note** $H$ is `{z : ℂ | 0 < z.im}`; $\xi_s$ is `fderiv ℝ ξ z 1` and $\xi_t$ is `fderiv ℝ ξ z Complex.I`; $L^p(H)$ norms are `eLpNorm … (ENNReal.ofReal p) (volume.restrict H)`. $A^2=-1$ is `A.comp A = -ContinuousLinearMap.id ℝ E` and $E=L\oplus AL$ is `IsCompl L (L.map (A : E →ₗ[ℝ] E))`; $\|B-A\|$ is the operator norm.
-- source:
--   Standard; cf. D. McDuff and D. Salamon, J-holomorphic Curves and Symplectic Topology, Appendix B.4

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Stability of the half-plane `L^p` estimate for `∂ₛ + A ∂ₜ` under perturbation of `A`. Let
`A` be a complex structure on a finite-dimensional real vector space `E` and `L ⊆ E` a subspace with
`E = L ⊕ A L`. Then there are `δ > 0` and `C` such that for every linear `B` with `‖B - A‖ < δ` and
every compactly supported `ξ`, continuous on the closed upper half-plane, `C¹` in the open upper
half-plane `H`, with `ξ(x) ∈ L` on the real axis and with partial derivatives in `L^p(H)`, `1 < p`,
`‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)} ≤ C ‖ξₛ + B ξₜ‖_{L^p(H)}`. -/
theorem exists_eLpNorm_partials_le_halfPlane_of_norm_sub_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 1 < p)
    (L : Submodule ℝ E) (A : E →L[ℝ] E) (hA : A.comp A = -ContinuousLinearMap.id ℝ E)
    (hL : IsCompl L (L.map (A : E →ₗ[ℝ] E))) :
    ∃ δ > 0, ∃ C : ℝ, ∀ B : E →L[ℝ] E, ‖B - A‖ < δ →
      ∀ ξ : ℂ → E, HasCompactSupport ξ → ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → (∀ x : ℝ, ξ x ∈ L) →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) ≤
        ENNReal.ofReal C * eLpNorm (fun z => fderiv ℝ ξ z 1 + B (fderiv ℝ ξ z Complex.I))
          (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) := by
  sorry

end FiniteEnergyPlane

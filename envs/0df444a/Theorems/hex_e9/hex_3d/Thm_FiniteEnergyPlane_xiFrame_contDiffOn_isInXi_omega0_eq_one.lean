-- Prove2me | Theorems.hex_e9.hex_3d.Thm_FiniteEnergyPlane_xiFrame_contDiffOn_isInXi_omega0_eq_one
-- name    : FiniteEnergyPlane.xiFrame_contDiffOn_isInXi_omega0_eq_one
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T23:25:26.727782+00:00
-- url     : https://prove2.me/theorems/e93de83a-e548-5f93-b805-d53a7fc3c0c8
-- title:
--   Hryniewicz's global frame of ξ is smooth, lies in ξ and is symplectic
-- statement:
--   Let $H:\mathbb{R}^4\to\mathbb{R}$ be smooth and let $Z_1,Z_2$ be Hryniewicz's global frame vectors (`HryniewiczCriterion.xiFrame1/2` of $H$), read on $V\,1=\mathbb{R}^4$. On the open set $\{y : dH(y)\,y>0\}$ both $y\mapsto Z_1(y)$ and $y\mapsto Z_2(y)$ are smooth, and at each such $y$ the vectors $Z_1(y),Z_2(y)$ lie in $\xi_y=\ker\lambda_0(y)\cap\ker dH(y)$ and satisfy $\omega_0(Z_1(y),Z_2(y))=1$.
--
--   When $S=H^{-1}(1)$ is strictly star-shaped, $S$ lies in this open set, so $Z_1,Z_2$ is a smooth symplectic trivialization of $\xi$ over a neighbourhood of $S$.
--
--   **Formalization Note** The frame is `ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 y))` (and `xiFrame2`); `ofR4`, `toR4` are the identity on coordinates.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3 (Lemma 3.5)

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Hryniewicz's global frame `Z₁, Z₂` of `ξ` (`HryniewiczCriterion.xiFrame1/2` of `H ∘ ofR4`),
read on `V 1`. On the open set `{y | dH(y) y > 0}`, which contains `S` when `S` is strictly
star-shaped, both vectors depend smoothly on `y`, lie in `ξ_y = ker λ₀(y) ∩ ker dH(y)`, and satisfy
`ω₀(Z₁, Z₂) = 1`. -/
theorem xiFrame_contDiffOn_isInXi_omega0_eq_one (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiffOn ℝ ∞
      (fun y => ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 y)))
      {y | 0 < fderiv ℝ H y y} ∧
    ContDiffOn ℝ ∞
      (fun y => ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 y)))
      {y | 0 < fderiv ℝ H y y} ∧
    ∀ y : V 1, 0 < fderiv ℝ H y y →
      IsInXi H y (ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 y))) ∧
      IsInXi H y (ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 y))) ∧
      omega0 (ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 y)))
        (ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 y))) = 1 := by
  sorry

end FiniteEnergyPlane

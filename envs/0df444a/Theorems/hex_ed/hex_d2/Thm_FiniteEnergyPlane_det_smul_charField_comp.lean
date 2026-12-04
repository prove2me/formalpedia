-- Prove2me | Theorems.hex_ed.hex_d2.Thm_FiniteEnergyPlane_det_smul_charField_comp
-- name    : FiniteEnergyPlane.det_smul_charField_comp
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T21:31:49.701908+00:00
-- url     : https://prove2.me/theorems/edd29fb2-c298-5c66-95a3-d6472c627deb
-- title:
--   Change of parameters for the characteristic field of a disk
-- statement:
--   For a map $e:\mathbb{C}\to\mathbb{R}^4$ let $V_e$ be its characteristic field on the parameter plane, the vector field with $(ds\wedge dt)(V_e,\cdot)=e^*\lambda_0$, where $\lambda_0$ is the standard Liouville form. If $\varphi:\mathbb{C}\to\mathbb{C}$ is differentiable at $\zeta$ and $e$ is differentiable at $\varphi(\zeta)$, then
--   $$D\varphi(\zeta)\,V_{e\circ\varphi}(\zeta)=\det D\varphi(\zeta)\;V_e(\varphi(\zeta)).$$
--
--   This is the transformation rule of the characteristic field under a change of parameters, used to read off characteristic fields in a chart.
--
--   **Formalization Note** The characteristic field is `charField`; the Jacobian is `LinearMap.det` of `fderiv ℝ φ ζ`, acting by real scalar multiplication on `ℂ`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Change of parameters for the characteristic field: for a reparametrization `φ` of the
parameter plane, `Dφ(ζ) V_{e∘φ}(ζ) = det Dφ(ζ) · V_e(φ ζ)`. -/
theorem det_smul_charField_comp (e : ℂ → V 1) (φ : ℂ → ℂ) (ζ : ℂ)
    (he : DifferentiableAt ℝ e (φ ζ)) (hφ : DifferentiableAt ℝ φ ζ) :
    LinearMap.det (fderiv ℝ φ ζ : ℂ →ₗ[ℝ] ℂ) • charField e (φ ζ) =
      fderiv ℝ φ ζ (charField (fun ζ => e (φ ζ)) ζ) := by
  sorry

end FiniteEnergyPlane

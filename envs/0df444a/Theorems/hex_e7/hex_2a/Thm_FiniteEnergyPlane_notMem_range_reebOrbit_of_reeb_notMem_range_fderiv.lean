-- Prove2me | Theorems.hex_e7.hex_2a.Thm_FiniteEnergyPlane_notMem_range_reebOrbit_of_reeb_notMem_range_fderiv
-- name    : FiniteEnergyPlane.notMem_range_reebOrbit_of_reeb_notMem_range_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T21:31:49.472338+00:00
-- url     : https://prove2.me/theorems/e72ae128-8c2e-5102-83f3-b822c9b83aa9
-- title:
--   A periodic Reeb orbit inside an embedded disk misses the points of Reeb transversality
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$, let $e:\mathbb{C}\to\mathbb{R}^4$ be smooth and embed a disk $|z|<\rho$, $\rho>1$, into $S$, and let $Q=(x,T)$ be a periodic Reeb orbit with $x(\mathbb{R})\subset e(\overline{D})$, where $\overline{D}$ is the closed unit disk. If $z\in\overline{D}$ and $R(e(z))\notin\operatorname{im}De(z)$, then $e(z)\notin x(\mathbb{R})$.
--
--   So a periodic orbit lying in an embedded disk avoids the part of the disk that is transverse to the Reeb field. This controls which periodic orbits can lie on a modified spanning disk.
--
--   **Formalization Note** The disk condition is `IsEmbeddedDisk H e ρ`, the orbit is a `ReebOrbit H`, and the closed disk is `closedBall 0 1`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A periodic Reeb orbit lying in an embedded disk misses the points where the Reeb field is
transverse to the disk: if `e` embeds a disk of radius `ρ > 1` into `S`, the periodic orbit `Q` lies
in `e(D̄)`, and `R(e z) ∉ im De(z)` at a point `z` of the closed unit disk, then `e z` is not on `Q`. -/
theorem notMem_range_reebOrbit_of_reeb_notMem_range_fderiv (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (Q : ReebOrbit H) (hQ : Set.range Q.x ⊆ e '' closedBall 0 1) (z : ℂ)
    (hz : z ∈ closedBall (0 : ℂ) 1) (hR : reeb H (e z) ∉ Set.range (fderiv ℝ e z)) :
    e z ∉ Set.range Q.x := by
  sorry

end FiniteEnergyPlane

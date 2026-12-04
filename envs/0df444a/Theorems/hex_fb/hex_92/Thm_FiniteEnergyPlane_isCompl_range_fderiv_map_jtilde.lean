-- Prove2me | Theorems.hex_fb.hex_92.Thm_FiniteEnergyPlane_isCompl_range_fderiv_map_jtilde
-- name    : FiniteEnergyPlane.isCompl_range_fderiv_map_jtilde
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T13:30:37.118401+00:00
-- url     : https://prove2.me/theorems/fb9236ed-2b6b-5c22-b2fe-0032c15b6192
-- title:
--   A disk in the contact manifold is totally real in the symplectization where its characteristic field does not vanish
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on its contact planes $\xi$, and $\tilde J$ the associated almost complex structure on $\mathbb{R}^4\setminus\{0\}$. Let $e$ be a smooth map embedding the disk $B_\rho$ ($\rho>1$) into $S$, and let $z\in B_\rho$ be a point where the characteristic field of $e$ does not vanish. Put $P=De(z)(\mathbb{C})\subset\mathbb{R}^4$. Then
--   $$\mathbb{R}^4=P\oplus\tilde J(e(z))\,P .$$
--
--   In other words, the surface $\{0\}\times e(B_\rho)$ of the symplectization is totally real for $\tilde J$ at every point of the disk that is not a singular point of its characteristic foliation.
--
--   Role: the totally real boundary condition for pseudoholomorphic disks with boundary on a spanning disk.
--
--   **Formalization Note** $P$ is `LinearMap.range (fderiv ℝ e z)`, its image is `P.map (Jtilde H J (e z))`, and the direct sum is `IsCompl`. The characteristic field is `charField e`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A disk in `S` is totally real for `J̃` away from the zeros of its characteristic field. Let `e`
embed the disk of radius `ρ` into `S` and let `z ∈ B_ρ` with `charField e z ≠ 0`. Then the tangent plane
`P = De(z)(ℂ)` and its image `J̃(e z) P` are complementary subspaces of `ℝ⁴`. -/
theorem isCompl_range_fderiv_map_jtilde (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ)
    (hc : charField e z ≠ 0) :
    IsCompl (LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] V 1))
      ((LinearMap.range (fderiv ℝ e z : ℂ →ₗ[ℝ] V 1)).map (Jtilde H J (e z) : V 1 →ₗ[ℝ] V 1)) := by
  sorry

end FiniteEnergyPlane

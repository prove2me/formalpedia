-- Prove2me | Theorems.hex_e8.hex_bb.Thm_FiniteEnergyPlane_hasLoopWind_xiCoordC_fderiv_charField
-- name    : FiniteEnergyPlane.hasLoopWind_xiCoordC_fderiv_charField
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T11:47:19.324587+00:00
-- url     : https://prove2.me/theorems/e8bb4e34-9a8b-51ba-a8cc-fb15e2bb12fc
-- title:
--   The characteristic direction of a disk winds once around a positive elliptic point
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$ and let $\chi_x$ be the complex coordinate of Hryniewicz's global frame of $\xi$ (`xiCoordC`). Let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$ so that, on $B_\rho$, the characteristic field $V$ of $e$ vanishes only at $z_0\in D$, which is positive and nicely elliptic. Let $c:\mathbb{R}\to D$ be a loop in the open unit disk such that $t\mapsto c(t)-z_0$ has winding number $1$. Then
--   $$t\mapsto\chi_{e(c(t))}\big(De(c(t))\,V(c(t))\big)$$
--   is a loop in $\mathbb{C}\setminus\{0\}$ with winding number $1$.
--
--   Role: the image under $De$ of the characteristic field spans $Te\cap\xi$ away from $z_0$; this computes its rotation in $\xi$ along loops around the elliptic point, which is the topological input for the normal Maslov index of holomorphic disks with boundary on $e$.
--
--   **Formalization Note** The hypotheses on $e$ and $z_0$ are `IsEmbeddedDisk H e ρ` and `HasNicelyEllipticPoint e z₀ ρ`; $V$ is `charField e`, $De(c)\,V(c)$ is `fderiv ℝ e (c t) (charField e (c t))`; winding numbers are `HasLoopWind`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Along a loop `c` in the open unit disk winding once around the nicely elliptic point `z₀` of an
embedded disk `e` in `S`, the characteristic direction `De(c t) V(c t)` (`V` the characteristic
field) is a nonvanishing loop in `ξ` of winding number `1` in the global frame of `ξ`. -/
theorem hasLoopWind_xiCoordC_fderiv_charField (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (c : ℝ → ℂ) (hc : ∀ t, c t ∈ ball (0 : ℂ) 1)
    (hw : HasLoopWind (fun t => c t - z₀) 1) :
    HasLoopWind (fun t => xiCoordC H (e (c t)) (fderiv ℝ e (c t) (charField e (c t)))) 1 := by
  sorry

end FiniteEnergyPlane

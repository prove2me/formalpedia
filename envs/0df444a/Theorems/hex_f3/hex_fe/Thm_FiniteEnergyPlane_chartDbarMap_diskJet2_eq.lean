-- Prove2me | Theorems.hex_f3.hex_fe.Thm_FiniteEnergyPlane_chartDbarMap_diskJet2_eq
-- name    : FiniteEnergyPlane.chartDbarMap_diskJet2_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-09T21:13:38.18702+00:00
-- url     : https://prove2.me/theorems/f3fe0e7f-4184-5be6-9c01-e6b92e3f8e3e
-- title:
--   The chart Cauchy-Riemann operator on the 2-jet of a smooth map
-- statement:
--   Let $r\in\mathbb{R}$, $\Phi:\mathbb{C}\times\mathbb{R}^4\to\mathbb{R}^4$ be $C^\infty$ on $\bar D\times B_r(0)$, $J:\mathbb{R}^4\to\mathrm{End}(\mathbb{R}^4)$ be $C^\infty$ on $\mathbb{R}^4\setminus\{0\}$, and $v:\mathbb{C}\to\mathbb{R}^4$ be $C^\infty$ on $\bar D$ with $v(\bar D)\subseteq B_r(0)$ and $\Phi(z,v(z))\ne0$ for $z\in\bar D$. Put $u(z)=\Phi(z,v(z))$ and $g(z)=\partial_s u(z)+J(u(z))\,\partial_t u(z)$, with the derivatives of $u$ taken within $\bar D$. Then the chart operator applied to the $L^4$ 2-jet $(v,Dv,D^2v)$ is the $L^4$ 1-jet $(g,Dg)$; moreover $g$ is $C^\infty$ on $\bar D$, and this 1-jet lies in $W^{1,4}$.
--
--   Role: evaluates the chart Cauchy–Riemann operator on smooth jets and shows it lands in $W^{1,4}$ there (not on its junk value).
--
--   **Formalization Note** In `FiniteEnergyPlane_DiskSobolevJets`: the operator is `chartDbarMap Φ J`, the jets are `diskJet2 v` and `diskJet1 g`, $W^{1,4}$ is `diskW1p`; $\bar D$ is `closedBall 0 1`, derivatives within $\bar D$ are `fderivWithin ℝ u (closedBall 0 1) z` applied to `1` and `Complex.I`, and smoothness of $J$ is `ContDiffOn ℝ ∞ J {y | y ≠ 0}`.
-- source:
--   Standard real analysis; used for Hofer, Invent. Math. 114 (1993), Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- On the 2-jet of a map `v` smooth on the closed disk with values in `B_r(0)` and with
`Φ (z, v z) ≠ 0`, the chart operator `chartDbarMap Φ J` is the 1-jet of
`z ↦ ∂ₛu + J(u) ∂ₜu` (derivatives within the closed disk) for `u = Φ(·, v ·)`, and this 1-jet lies
in `diskW1p`; that map is smooth on the closed disk. -/
theorem chartDbarMap_diskJet2_eq (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1) (r : ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hJ : ContDiffOn ℝ ∞ J {y | y ≠ 0}) (v : ℂ → V 1)
    (hv : ContDiffOn ℝ ∞ v (closedBall 0 1))
    (hvr : ∀ z ∈ closedBall (0 : ℂ) 1, v z ∈ ball (0 : V 1) r)
    (hne : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, v z) ≠ 0) :
    chartDbarMap Φ J (diskJet2 v) = diskJet1 (fun z =>
      fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z 1 +
        J (Φ (z, v z)) (fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z Complex.I)) ∧
    ContDiffOn ℝ ∞ (fun z =>
      fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z 1 +
        J (Φ (z, v z)) (fderivWithin ℝ (fun z' => Φ (z', v z')) (closedBall 0 1) z Complex.I))
      (closedBall 0 1) ∧
    chartDbarMap Φ J (diskJet2 v) ∈ diskW1p := by
  sorry

end FiniteEnergyPlane

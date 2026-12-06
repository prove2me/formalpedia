-- Prove2me | Theorems.hex_f2.hex_1e.Thm_FiniteEnergyPlane_exists_norm_le_sobolevNorm_closedBall
-- name    : FiniteEnergyPlane.exists_norm_le_sobolevNorm_closedBall
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:35:55.772462+00:00
-- url     : https://prove2.me/theorems/f21e5283-b381-514a-849e-c96957f73018
-- title:
--   Sup bounds for maps and their derivatives on the closed unit disk from W^{1,p} and W^{2,p} norms, p > 2
-- statement:
--   Let $E$ be a real Banach space and $2<p<\infty$, and write $\|\varphi\|_{W^{k,p}(D)}=\sum_{j\le k}\|D^j\varphi\|_{L^p(D)}$ for the Sobolev norm on the open unit disk $D$. There is a constant $C\ge0$ such that every $g:\mathbb{C}\to E$ of class $C^2$ on the closed unit disk $\bar D$ satisfies, for every $z\in\bar D$,
--   $$|g(z)|\le C\,\|g\|_{W^{1,p}(D)},\qquad \|Dg(z)\|\le C\,\|g\|_{W^{2,p}(D)},$$
--   where $Dg$ is the derivative of $g$ within $\bar D$.
--
--   Role: Sobolev embeddings $W^{1,p}\subset C^0$ and $W^{2,p}\subset C^1$ on the closed disk, for vector-valued maps.
--
--   **Formalization Note** The Sobolev norm is `DbarRegularity.sobolevNorm k p (ball 0 1)` (values in `ℝ≥0∞`, with Fréchet derivatives `iteratedFDeriv`), so the bounds are stated as `ENNReal.ofReal ‖·‖ ≤ ENNReal.ofReal C * sobolevNorm`. $C^2$ on $\bar D$ is `ContDiffOn ℝ 2 g (closedBall 0 1)` and $Dg(z)$ is `fderivWithin ℝ g (closedBall 0 1) z`.
-- source:
--   Standard (Morrey's inequality on a planar disk); cf. R. A. Adams, J. J. F. Fournier, Sobolev Spaces, 2nd ed., Academic Press 2003, Theorem 4.12

import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Sobolev sup bounds on the closed unit disk `D`, `2 < p < ∞`. There is a constant `C ≥ 0` such
that every map `g : ℂ → E` of class `C²` on `D` satisfies, at every `z ∈ D`,
`|g z| ≤ C ‖g‖_{W^{1,p}(D)}` and `‖Dg(z)‖ ≤ C ‖g‖_{W^{2,p}(D)}`, where `Dg` is the derivative within
`D` and the Sobolev norms are taken on the open disk. -/
theorem exists_norm_le_sobolevNorm_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → E, ContDiffOn ℝ 2 g (closedBall 0 1) →
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ENNReal.ofReal ‖g z‖ ≤ ENNReal.ofReal C * DbarRegularity.sobolevNorm 1 p (ball 0 1) g ∧
        ENNReal.ofReal ‖fderivWithin ℝ g (closedBall 0 1) z‖ ≤
          ENNReal.ofReal C * DbarRegularity.sobolevNorm 2 p (ball 0 1) g := by
  sorry

end FiniteEnergyPlane

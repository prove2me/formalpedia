-- Prove2me | Theorems.hex_f7.hex_63.Thm_FiniteEnergyPlane_exists_clm_boundedContinuous_rep_diskW2p
-- name    : FiniteEnergyPlane.exists_clm_boundedContinuous_rep_diskW2p
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T16:51:01.034486+00:00
-- url     : https://prove2.me/theorems/f763f061-65ab-5992-af08-bcba77a2d14a
-- title:
--   Bounded continuous representative of W^{2,4} tangent jets on the disk
-- statement:
--   Let $e:\mathbb C\to\mathbb R^4$ and $c_0:\mathbb R\to\mathbb C$, and let $W^{2,4}_T$ be the space `diskW2p e c₀`: the closure, in the space of $L^4$ 2-jets $(v,Dv,D^2v)$ on the open unit disk $\mathbb D$, of the jets of maps smooth on $\overline{\mathbb D}$ whose boundary values $v(e^{2\pi i t})$ lie in $\operatorname{range} De(c_0(t))$.
--
--   Then there is a continuous linear map $U$ from $W^{2,4}_T$ to the bounded continuous functions $\mathbb C\to\mathbb R^4\times L(\mathbb C,\mathbb R^4)$ such that for every jet $x=(x_1,x_2,x_3)\in W^{2,4}_T$ we have $U x=(x_1,x_2)$ almost everywhere on $\mathbb D$.
--
--   Role: every $W^{2,4}_T$ jet has a continuous representative of its value and first derivative, depending linearly and continuously on the jet in the sup norm. Used to evaluate nonlinear pointwise expressions in $(v,Dv)$ on $W^{2,4}_T$.
--
--   **Formalization Note** The jets are triples in `DiskJet2 = L⁴(V 1) × L⁴(ℂ [×1]→L[ℝ] V 1) × L⁴(ℂ [×2]→L[ℝ] V 1)` for Lebesgue measure on the open unit disk (`diskMeasure`), with the product (sup) norm; $L(\mathbb C,\mathbb R^4)$ is represented by one-variable continuous multilinear maps `ℂ [×1]→L[ℝ] V 1`; the bounded continuous functions carry the sup norm.
-- source:
--   Standard (Morrey embedding W^{2,p} into C^1 for p > 2 in dimension two); cf. D. Gilbarg, N. Trudinger, Elliptic PDE of Second Order, Springer, Thm 7.26

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace FiniteEnergyPlane

open MeasureTheory
open scoped BoundedContinuousFunction

/-- Continuous representative of `W^{2,4}_T` jets: there is a continuous linear map `U` from
`diskW2p e c₀` to bounded continuous functions `ℂ → V 1 × (ℂ [×1]→L[ℝ] V 1)` such that, for every
`x`, `U x = (x.1, x.2.1)` almost everywhere on the open unit disk. -/
theorem exists_clm_boundedContinuous_rep_diskW2p (e : ℂ → V 1) (c₀ : ℝ → ℂ) :
    ∃ U : diskW2p e c₀ →L[ℝ] (ℂ →ᵇ V 1 × (ℂ [×1]→L[ℝ] V 1)), ∀ x : diskW2p e c₀,
      ∀ᵐ z ∂diskMeasure, U x z = ((x : DiskJet2).1 z, (x : DiskJet2).2.1 z) := by
  sorry

end FiniteEnergyPlane

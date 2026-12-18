-- Prove2me | Theorems.hex_df.hex_0e.Thm_RiskBasedADL_psi_properties
-- name    : RiskBasedADL.psi_properties
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:13.181531+00:00
-- url     : https://prove2.me/theorems/df0e80b7-47c8-5291-816a-fa26788a9398
-- title:
--   Proposition B.2 — $\psi$ is convex and $C^1$, $\psi'(z)=\mathbb E[\epsilon\mathbf 1\{\epsilon z>1\}]$, $\psi'$ strictly increasing
-- statement:
--   Under Assumption 3.6, $\psi(z)=\mathbb E[(\epsilon z-1)_+]$ is convex and continuously differentiable on $\mathbb R$, and $\psi'(z)=\mathbb E[\epsilon\mathbf 1\{\epsilon z>1\}]$ for every $z\in\mathbb R$ (63). Moreover, $\psi'$ is strictly increasing on $\mathbb R$.
--
--   Differences from the source: none.
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Proposition B.2, p. 64

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
import Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor

open MeasureTheory

namespace RiskBasedADL

/-- **Proposition B.2** (arXiv:2603.15963v2, Proposition B.2, p. 64). Under Assumption 3.6,
`ψ(z) = E[(ϵ z − 1)₊]` is convex and continuously differentiable on `ℝ`, with derivative
`ψ'(z) = E[ϵ 1{ϵ z > 1}]` for every `z ∈ ℝ` (63). Moreover `ψ'` is strictly increasing on `ℝ`. -/
theorem psi_properties {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (pτ v : Fin d → ℝ) (ϵ : Ω → ℝ) (pT : Ω → Fin d → ℝ)
    (h36 : Assumption36 P pτ v ϵ pT) :
    ConvexOn ℝ Set.univ (psi P ϵ) ∧ ContDiff ℝ 1 (psi P ϵ) ∧
      (∀ z : ℝ, HasDerivAt (psi P ϵ) (∫ ω, Set.indicator {ω | 1 < ϵ ω * z} ϵ ω ∂P) z) ∧
      StrictMono (deriv (psi P ϵ)) := by sorry

end RiskBasedADL

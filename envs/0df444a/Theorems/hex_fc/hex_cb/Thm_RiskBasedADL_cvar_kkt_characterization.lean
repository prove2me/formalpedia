-- Prove2me | Theorems.hex_fc.hex_cb.Thm_RiskBasedADL_cvar_kkt_characterization
-- name    : RiskBasedADL.cvar_kkt_characterization
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:22:18.929123+00:00
-- url     : https://prove2.me/theorems/fccb5125-bc44-51a4-8366-26b62bdcf7ee
-- title:
--   Lemma A.14 — optimality conditions for the CVaR problem (9) in terms of $h_\beta$
-- statement:
--   Under Assumptions 2.1–2.3 and $\beta\in(0,1)$, let $p_\beta=\mathrm{VaR}_\beta(p_T)$, $\bar p_i(x_i)=\max\{p_\beta,p^{(z)}_i(x_i)\}$ and $h_\beta(x_i)=\mathbb E[(p_T-p_\tau)\mathbf 1\{p_T\ge\bar p_i(x_i)\}]$. A point $x^\star\in X$ solves (9) iff some $\theta^\star\in\mathbb R$ satisfies, for each $i$:
--   - $0<x^\star_i<q_i\Rightarrow h_\beta(x^\star_i)=\theta^\star$;
--   - $x^\star_i=0\Rightarrow h_\beta(0)\le\theta^\star$;
--   - $x^\star_i=q_i\Rightarrow h_\beta(q_i)\ge\theta^\star$.
--
--   Moreover, for $x^\star\in X$, every such $\theta^\star$ satisfies $\theta^\star\ge0$, and $\theta^\star=0$ if $x^\star_i=q_i$ for some $i$.
--
--   Differences from the source:
--   - encoding: "Moreover … θ⋆ ≥ 0 … θ⋆ = 0" → stated for every x⋆ ∈ X and every θ⋆ satisfying the three implications; reason: the page derives it from feasibility and the three implications alone
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma A.14, p. 52

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR
import Definitions.hex_48.hex_26.Def_RiskBasedADL_TailFunctions

open MeasureTheory

namespace RiskBasedADL

/-- **Lemma A.14** (arXiv:2603.15963v2, Lemma A.14, p. 52). With `p̄ᵢ(xᵢ) = max{p_β, p^(z)_i(xᵢ)}` and
`h_β(xᵢ) = E[(p_T − pτ) 1{p_T ≥ p̄ᵢ(xᵢ)}]`, under Assumptions 2.1–2.3 a point `x⋆ ∈ X` solves (9)
iff there is `θ⋆ ∈ ℝ` with, for each `i`, `0 < x⋆ᵢ < qᵢ ⟹ h_β(x⋆ᵢ) = θ⋆`,
`x⋆ᵢ = 0 ⟹ h_β(0) ≤ θ⋆`, `x⋆ᵢ = qᵢ ⟹ h_β(qᵢ) ≥ θ⋆`. Moreover any such `θ⋆` satisfies `θ⋆ ≥ 0`,
and `θ⋆ = 0` if `x⋆ᵢ = qᵢ` for some `i`. Here `β ∈ (0, 1)` and `p_β = VaR_β(p_T)`. -/
theorem cvar_kkt_characterization {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) (β : ℝ) (hβ : β ∈ Set.Ioo 0 1) :
    (∀ x ∈ M.feasible, M.SolvesCVaR P pT β x ↔ ∃ θ : ℝ, M.CVaRKKT P pT β x θ) ∧
    (∀ x ∈ M.feasible, ∀ θ : ℝ, M.CVaRKKT P pT β x θ →
      0 ≤ θ ∧ ((∃ i, x i = M.q i) → θ = 0)) := by sorry

end RiskBasedADL

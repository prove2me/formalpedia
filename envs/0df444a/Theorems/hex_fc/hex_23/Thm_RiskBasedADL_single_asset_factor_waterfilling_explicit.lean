-- Prove2me | Theorems.hex_fc.hex_23.Thm_RiskBasedADL_single_asset_factor_waterfilling_explicit
-- name    : RiskBasedADL.single_asset_factor_waterfilling_explicit
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:13.612486+00:00
-- url     : https://prove2.me/theorems/fc23e091-fb66-55c2-b344-95e422cdef41
-- title:
--   Corollary B.10 — the explicit single-asset factor water-filling allocation is feasible and optimal
-- statement:
--   Under Assumptions 3.1, 3.2 and 3.6, suppose $Q^k=0$ for $k\ne k_0$ and $v^{k_0}\ne0$, and let $\eta^\star$ solve the budget equation (30). Define $x^\star$ by $x^{\star,k}_i=0$ for $k\ne k_0$ and
--   $$x^{\star,k_0}_i=q^{k_0}_i-\frac{E_i\ell^\star_i(\eta^\star)-\sum_{k\ne k_0}v^kq^k_i}{v^{k_0}}.$$
--   Then $x^\star\in X$ and $x^\star$ is optimal for (15).
--
--   Differences from the source:
--   - encoding: Assumptions 3.1–3.6 (standing in Section 3.4) → Assumptions 3.1, 3.2, 3.6; 3.3 not stated separately; reason: 3.3 (p_T integrable) follows from 3.6 (p_T = pτ + ϵv, E|ϵ| < ∞); no instance changes
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Corollary B.10, p. 71

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
import Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor

open MeasureTheory

namespace RiskBasedADL

/-- **Corollary B.10** (arXiv:2603.15963v2, Corollary B.10, p. 71). Assume `Qᵏ = 0` for `k ≠ k₀` and `v^{k₀} ≠ 0`.
Let `η⋆` satisfy the budget equation (30) and define the targets `ℓ⋆ᵢ(η⋆)` by (28). Define `x⋆` by
`x⋆ᵢᵏ = 0` for `k ≠ k₀` and `x⋆ᵢ^{k₀} = qᵢ^{k₀} − (Eᵢ ℓ⋆ᵢ(η⋆) − ∑_{k ≠ k₀} vᵏ qᵢᵏ)/v^{k₀}`. Then
`x⋆ ∈ X` and `x⋆` is optimal for (15).

**Formalization Note** Assumptions 3.1, 3.2 and 3.6 are the standing assumptions of Section 3.4 / Appendix B.6
("Assumptions 3.1–3.6"); Assumption 3.3 is implied by 3.6 (`p_T = pτ + ϵ v` with `E|ϵ| < ∞`). -/
theorem single_asset_factor_waterfilling_explicit {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (k₀ : Fin d) (hQ : ∀ k, k ≠ k₀ → M.Q k = 0) (hv : v k₀ ≠ 0) (η : ℝ)
    (hη : M.BudgetEq P ϵ v η) :
    (fun i => Pi.single k₀ (M.q i k₀ - (M.E i * M.ellStar P ϵ v i η -
        ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀)) ∈ M.feasible ∧
      M.IsOptimal P pT (fun i => Pi.single k₀ (M.q i k₀ - (M.E i * M.ellStar P ϵ v i η -
        ∑ k ∈ Finset.univ.erase k₀, v k * M.q i k) / v k₀)) := by sorry

end RiskBasedADL

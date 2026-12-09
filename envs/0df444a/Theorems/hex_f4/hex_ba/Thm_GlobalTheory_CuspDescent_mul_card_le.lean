-- Prove2me | Theorems.hex_f4.hex_ba.Thm_GlobalTheory_CuspDescent_mul_card_le
-- name    : GlobalTheory.CuspDescent.mul_card_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:35:40.343169+00:00
-- url     : https://prove2.me/theorems/f4ba6957-8db9-5535-b620-ebe35c688864
-- title:
--   Cusp Descent: mul card le
-- statement:
--   The Cusp Descent construction uses the mul card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModerateGrowthOfFirstMinimumAndFlowBounds.lean#L75-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ModerateGrowthOfFirstMinimumAndFlowBounds.lean#L75-L144

import Mathlib
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_ca.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumEqZeroOfRankZero
import Definitions.hex_89.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicThreshold
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_02.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBounds
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspDescent
variable {G : Type} [AddCommGroup G]

theorem GlobalTheory.CuspDescent.mul_card_le (Q Q' : G → ℝ)
    (hsub : ∀ v w, Q (v - w) ≤ 2 * Q v + 2 * Q w) (hsm : ∀ (k : ℤ) v, Q (k • v) = (k : ℝ) ^ 2 * Q v)
    (hsub' : ∀ v w, Q' (v - w) ≤ 2 * Q' v + 2 * Q' w) (hsm' : ∀ (k : ℤ) v, Q' (k • v) = (k : ℝ) ^ 2 * Q' v)
    (δ : ℝ) (K : ℕ) (ξ : G) (h0 : 0 < Q ξ) (hξ : 16 * (K : ℝ) ^ 2 * Q ξ < δ)
    (hξ' : Q' ξ = 16 * (K : ℝ) ^ 2 * Q ξ) (hK : 0 < K)
    (hle : ∀ v, Q' v < δ → Q v ≤ Q' v) (hS : {v | Q v < δ}.Finite) :
    K * {v | Q' v < δ / 4}.ncard ≤ {v | Q v < δ}.ncard := by sorry

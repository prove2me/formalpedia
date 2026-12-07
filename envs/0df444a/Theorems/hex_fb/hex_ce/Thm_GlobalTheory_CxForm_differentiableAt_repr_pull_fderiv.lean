-- Prove2me | Theorems.hex_fb.hex_ce.Thm_GlobalTheory_CxForm_differentiableAt_repr_pull_fderiv
-- name    : GlobalTheory.CxForm.differentiableAt_repr_pull_fderiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:23:15.109613+00:00
-- url     : https://prove2.me/theorems/fbce5441-5ce2-53bc-9c2c-9ca395e4116c
-- title:
--   Cx Form: differentiable At repr pull fderiv
-- statement:
--   The Cx Form construction uses the differentiable At repr pull fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtReprPullbackHolomorphicFderiv.lean#L48-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtReprPullbackHolomorphicFderiv.lean#L48-L65

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtReprPullbackHolomorphicFderiv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory Filter Topology
open GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff ComplexConjugate
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.CxForm
variable {n : ℕ}

theorem GlobalTheory.CxForm.differentiableAt_repr_pull_fderiv : ∀ {n : ℕ} {φ : ReciprocityTheory.L2DbarEstimates.V n → ReciprocityTheory.L2DbarEstimates.V n}
    {v : ReciprocityTheory.L2DbarEstimates.V n}, ContDiffAt ℂ 2 φ v → ∀ (γ : GlobalTheory.CxForm.Alt n) (S : Finset (Fin (n + n))),
    DifferentiableAt ℝ (fun w => (GlobalTheory.CxForm.bas n).repr (GlobalTheory.CxForm.pull (fderiv ℂ φ w) γ) S) v := by sorry

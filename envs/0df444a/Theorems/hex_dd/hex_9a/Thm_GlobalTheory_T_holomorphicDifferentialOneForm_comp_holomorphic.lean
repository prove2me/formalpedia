-- Prove2me | Theorems.hex_dd.hex_9a.Thm_GlobalTheory_T_holomorphicDifferentialOneForm_comp_holomorphic
-- name    : GlobalTheory.T.holomorphicDifferentialOneForm_comp_holomorphic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:24:38.799411+00:00
-- url     : https://prove2.me/theorems/dd9a7f85-339b-5293-9a8b-51b1507aac78
-- title:
--   T: holomorphic Differential One Form comp holomorphic
-- statement:
--   The T construction uses the holomorphic Differential One Form comp holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDifferentialOneFormCompHolomorphicStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDifferentialOneFormCompHolomorphicStatement.lean#L11-L12

import Mathlib
import Definitions.hex_84.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDifferentialOneFormCompHolomorphic
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDifferentialOneFormCompHolomorphicStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.holomorphicDifferentialOneForm_comp_holomorphic : ∀ {n : ℕ} {φ : ReciprocityTheory.L2DbarEstimates.V n → ReciprocityTheory.L2DbarEstimates.V n} {c : ReciprocityTheory.L2DbarEstimates.V n → ℂ} {v : ReciprocityTheory.L2DbarEstimates.V n}, DifferentiableAt ℝ c (φ v) → DifferentiableAt ℂ φ v → GlobalTheory.CxForm.DelForm.dOne (fun w => c (φ w)) v = GlobalTheory.CxForm.pull (fderiv ℂ φ v) (GlobalTheory.CxForm.DelForm.dOne c (φ v)) := by sorry

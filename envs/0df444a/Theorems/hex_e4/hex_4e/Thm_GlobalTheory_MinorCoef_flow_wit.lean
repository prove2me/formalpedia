-- Prove2me | Theorems.hex_e4.hex_4e.Thm_GlobalTheory_MinorCoef_flow_wit
-- name    : GlobalTheory.MinorCoef.flow_wit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:11:03.063135+00:00
-- url     : https://prove2.me/theorems/e44e6a88-ed52-58d5-a8a6-27f88368cb51
-- title:
--   Minor Coef: flow wit
-- statement:
--   The Minor Coef construction uses the flow wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L226-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L226-L241

import Mathlib
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProdForm
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_58.hex_2c.Thm_GlobalTheory_ExpAct_flow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.MinorCoef
variable {P Q R S : ℕ}

theorem GlobalTheory.MinorCoef.flow_wit (hS : S = Q) (h : P ≤ R) (h' : Q ≤ S) (k k' : ℕ) {Y : Mat R S} (hY : IsKC Y) (c : ℂ) (e₁ e₂ e₃ : ℤ)
    (h₁ : e₁ = k) (h₂ : (e₂ : ℂ) = ((P : ℂ) - Q) / 2 + c) (h₃ : (e₃ : ℂ) = k' + ((Q : ℂ) - P) / 2 + c) :
    flow (base P Q R S) Y c 1 (GlobalTheory.KFixIrr.LowMinor.wit P Q R S h h' k k') =
      GlobalTheory.HwCoef.coef P e₁ e₂ e₃ (NormedSpace.exp Y) := by sorry

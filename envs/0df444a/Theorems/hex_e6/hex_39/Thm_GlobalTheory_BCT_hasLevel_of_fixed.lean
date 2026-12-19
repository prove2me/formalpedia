-- Prove2me | Theorems.hex_e6.hex_39.Thm_GlobalTheory_BCT_hasLevel_of_fixed
-- name    : GlobalTheory.BCT.hasLevel_of_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:29:36.012963+00:00
-- url     : https://prove2.me/theorems/e639efc4-7c2d-54ad-a4b7-5cebfa853afc
-- title:
--   BCT: has Level of fixed
-- statement:
--   The BCT construction uses the has Level of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasLevelOfFixed.lean#L34-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasLevelOfFixed.lean#L34-L54

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_7a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductEqFinprodStatement
import Definitions.hex_4f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAdmissibleLocalComponentDefiniteUnitStatement
import Definitions.hex_fa.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAutFormsWeightLevelFiniteSumFixedVectorsStatement
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceHeckeLevelVectorsEqDimMulLocalTracesStatement
import Definitions.hex_1e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTraceWeightFormsEqDimMulRationalClassesStatement
import Definitions.hex_0d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOnInvariantSubmoduleISupEqSumStatement
import Definitions.hex_b3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfFixedVectorsAdelicLevelNeBotOfLocalLevelStatement
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentLevelFixedVectorsNeBotStatement
import Definitions.hex_82.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorTestFamilyPreservesLevelFormsStatement
import Definitions.hex_dd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLevelOfFixed
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.BCT.hasLevel_of_fixed {S : Set (Pl E)} (hS : IsSection S) {π : Submodule ℂ (UA E n → ℂ)}
    {K' : ∀ w : Pl E, Subgroup (UL n w)} (h : π ⊓ fixed (RF E n) (globLev S K') ≠ ⊥) : HasLevel S π K' := by sorry

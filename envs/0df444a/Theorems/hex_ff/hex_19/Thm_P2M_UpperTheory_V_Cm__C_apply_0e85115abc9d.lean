-- Prove2me | Theorems.hex_ff.hex_19.Thm_P2M_UpperTheory_V_Cm__C_apply_0e85115abc9d
-- name    : P2M_UpperTheory_V_Cm__C_apply_0e85115abc9d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:55:21.011469+00:00
-- url     : https://prove2.me/theorems/ff196846-bcc3-5451-be81-d67128ff77ff
-- title:
--   P2 M Upper Theory V Cm  C apply 0e85115abc9d: P2 M Upper Theory V Cm  C apply 0e85115abc9d
-- statement:
--   The P2 M Upper Theory V Cm  C apply 0e85115abc9d construction uses the P2 M Upper Theory V Cm  C apply 0e85115abc9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/OneTmulMemCenter.lean#L65-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ArchimedeanCompact/OneTmulMemCenter.lean#L65-L65

import Definitions.hex_c4.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_GrpEqMemArchCompact
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_9f.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_SLApply
import Definitions.hex_af.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_LieDecomp
import Definitions.hex_5b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_OneTmulMemCenter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Cm
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
variable {E a}

theorem P2M_UpperTheory_V_Cm__C_apply_0e85115abc9d (X : Lie E a) : ιC E a X = 1 ⊗ₜ UniversalEnvelopingAlgebra.ι ℝ (lieEq E a X) := by sorry

alias «UpperTheory».«V».«Cm».«ιC_apply» := P2M_UpperTheory_V_Cm__C_apply_0e85115abc9d

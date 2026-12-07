-- Prove2me | Theorems.hex_f9.hex_74.Thm_PositivityTheory_ThKF0_Chr_axInt
-- name    : PositivityTheory.ThKF0.Chr.axInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:14:25.664484+00:00
-- url     : https://prove2.me/theorems/f974f3bf-eac3-584b-ba85-94809133f6db
-- title:
--   Chr: ax Int
-- statement:
--   The Chr construction uses the ax Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/AdelInt.lean#L86-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/AdelInt.lean#L86-L166

import Definitions.hex_78.hex_3f.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_ResAdm
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_6e.hex_84.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.DiagForm GlobalTheory.GaugeEx GlobalTheory.ModuLR
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKF0.Chr.axInt [IsTotallyReal F] : AxInt (adeleClass F) := by sorry

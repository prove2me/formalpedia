-- Prove2me | Theorems.hex_f4.hex_db.Thm_P2M_GlobalTheory_Phase_Mult_isSB_smul__1709a45bcb61
-- name    : P2M_GlobalTheory_Phase_Mult_isSB_smul__1709a45bcb61
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:05:18.84671+00:00
-- url     : https://prove2.me/theorems/f4dbee3f-5a78-5fc5-beb5-7d06164443a1
-- title:
--   P2 M Global Theory Phase Mult is SB smul  1709a45bcb61: P2 M Global Theory Phase Mult is SB smul  1709a45bcb61
-- statement:
--   The P2 M Global Theory Phase Mult is SB smul  1709a45bcb61 construction uses the P2 M Global Theory Phase Mult is SB smul  1709a45bcb61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MultiplierSqMulDetUnitaryColumnChange.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MultiplierSqMulDetUnitaryColumnChange.lean#L30-L38

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariant
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplectic
import Definitions.hex_69.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledRowTestFunctionPropertiesStatement
import Definitions.hex_33.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComplexPhaseCalculusRootOfUnity
import Definitions.hex_5f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergVacuumProjectionRootOfUnityPhasesStatement
import Definitions.hex_64.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalSymplecticUnitaryColumnsStatement
import Definitions.hex_2a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RootOfUnityPhaseVacuumSiegelThetaTransformStatement
import Definitions.hex_60.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MultiplierSqMulDetUnitaryColumnChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex GlobalTheory.SW GlobalTheory.Phase
open scoped ComplexConjugate Real
open GlobalTheory GlobalTheory.Phase GlobalTheory.Phase.Mult

theorem P2M_GlobalTheory_Phase_Mult_isSB_smul__1709a45bcb61 {κ ι : Type} [Fintype κ] [Fintype ι] (c : ℂ) {φ : Matrix κ ι ℚ → ℂ} (h : IsSB φ) :
    IsSB (c • φ) := by sorry

alias «GlobalTheory».«Phase».«Mult».«isSB_smul'» := P2M_GlobalTheory_Phase_Mult_isSB_smul__1709a45bcb61

-- Prove2me | Theorems.hex_de.hex_26.Thm_GlobalTheory_howeDualityReal_holds
-- name    : GlobalTheory.howeDualityReal_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:33.414529+00:00
-- url     : https://prove2.me/theorems/de2675ee-5586-5453-9784-a8ad51f31f87
-- title:
--   Global Theory: howe Duality Real holds
-- statement:
--   The Global Theory construction uses the howe Duality Real holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweDualityRealHolds.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweDualityRealHolds.lean#L18-L47

import Mathlib
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_8f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityCharactersFockTensorProductStatement
import Definitions.hex_cd.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFramesFockMapPolynomialLieActionsStatement
import Definitions.hex_2f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftSubmoduleComapStableSecondMemberStatement
import Definitions.hex_16.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftSubmoduleContainsFirstMemberCoinvariantStatement
import Definitions.hex_bf.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweDualityRealHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
  GlobalTheory.HoweD GlobalTheory.HoweR
open GlobalTheory

theorem GlobalTheory.howeDualityReal_holds : GlobalTheory.Published.HoweDualityReal := by sorry

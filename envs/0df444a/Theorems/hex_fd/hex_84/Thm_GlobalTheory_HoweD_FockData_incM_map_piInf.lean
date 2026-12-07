-- Prove2me | Theorems.hex_fd.hex_84.Thm_GlobalTheory_HoweD_FockData_incM_map_piInf
-- name    : GlobalTheory.HoweD.FockData.incM_map_piInf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:57:58.826387+00:00
-- url     : https://prove2.me/theorems/fd846aba-cb8f-53d5-8d70-5d927545556d
-- title:
--   Fock Data: inc M map pi Inf
-- statement:
--   The Fock Data construction uses the inc M map pi Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFramesFockMapPolynomialLieActions.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFramesFockMapPolynomialLieActions.lean#L19-L22

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_84.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockMapSignaturesDependOnPlaceStatement
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSignatureOrthonormalFrameEigenOfCartanInvoStatement
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstMemberLieActionFockPlusTraceStatement
import Definitions.hex_5e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweSplittingActsFockActionPlusTraceMultiplesStatement
import Definitions.hex_05.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialFockSpaceEqRangeFockMapVariableSignatuStatement
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFramesFockMapPolynomialLieActions
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
open GlobalTheory GlobalTheory.HoweD GlobalTheory.HoweD.FockData

theorem GlobalTheory.HoweD.FockData.incM_map_piInf {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n m : Type}
    (J : Matrix n m E) {w : InfinitePlace F} (τ : EmbOver E w) : (incM F J).map (piInf τ) = J.map τ.1 := by sorry

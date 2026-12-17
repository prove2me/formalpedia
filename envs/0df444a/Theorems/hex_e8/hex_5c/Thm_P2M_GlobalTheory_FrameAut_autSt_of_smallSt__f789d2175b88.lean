-- Prove2me | Theorems.hex_e8.hex_5c.Thm_P2M_GlobalTheory_FrameAut_autSt_of_smallSt__f789d2175b88
-- name    : P2M_GlobalTheory_FrameAut_autSt_of_smallSt__f789d2175b88
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:19:56.600575+00:00
-- url     : https://prove2.me/theorems/e85cfa61-ecd3-5bf8-bc2d-582abd9a4d3e
-- title:
--   P2 M Global Theory Frame Aut aut St of small St  f789d2175b88: P2 M Global Theory Frame Aut aut St of small St  f789d2175b88
-- statement:
--   The P2 M Global Theory Frame Aut aut St of small St  f789d2175b88 construction uses the P2 M Global Theory Frame Aut aut St of small St  f789d2175b88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AutAtOf.lean#L138-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AutAtOf.lean#L138-L139

import Definitions.hex_19.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphyFromSmallExponent
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_dd.hex_56.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SmallnessCondition
import Definitions.hex_b8.hex_d8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AutSt
import Definitions.hex_fa.hex_c3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LabelsOkStatement
import Definitions.hex_ec.hex_a3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CofiniteLabelsAtStatement
import Definitions.hex_d3.hex_4a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormSqBlockValueStatement
import Definitions.hex_92.hex_50.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SmallPlacePrimeLocal
import Definitions.hex_4e.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Realised
import Definitions.hex_62.hex_d6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AutAtOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn
open Formalism.CohomologicalDescent.LogSmallConstantBounds (Par)
open Formalism.CohomologicalDescent.ShortWeightBounds (Wts)
open GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.FrameAut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameAut

theorem P2M_GlobalTheory_FrameAut_autSt_of_smallSt__f789d2175b88 : _root_.GlobalTheory.ExpTie.SmallnessCondition → _root_.GlobalTheory.FrameAut.AutStAlt := by sorry

alias «GlobalTheory».«FrameAut».«autSt_of_smallSt'» := P2M_GlobalTheory_FrameAut_autSt_of_smallSt__f789d2175b88

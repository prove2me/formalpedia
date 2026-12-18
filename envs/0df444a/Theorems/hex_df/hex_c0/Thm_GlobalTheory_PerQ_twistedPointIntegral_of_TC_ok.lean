-- Prove2me | Theorems.hex_df.hex_c0.Thm_GlobalTheory_PerQ_twistedPointIntegral_of_TC_ok
-- name    : GlobalTheory.PerQ.twistedPointIntegral_of_TC_ok
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:25.412069+00:00
-- url     : https://prove2.me/theorems/dfc06e88-1a30-5ac1-b351-7290ddc13b3b
-- title:
--   Per Q: twisted Point Integral of TC ok
-- statement:
--   The Per Q construction uses the twisted Point Integral of TC ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedPointRowAdmissibleTrueColumns.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedPointRowAdmissibleTrueColumns.lean#L12-L15

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedEvaluationBranchingAllTuplesTrueColumnsStatement
import Definitions.hex_f4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LowerTwistedCompatibleOfEvaluationBranchingStatement
import Definitions.hex_90.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPointRowAdmissibleTrueColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PerQ

theorem GlobalTheory.PerQ.twistedPointIntegral_of_TC_ok : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l), Formalism.L2.G.Adm2InU.TwistedPointIntegral (I.rec7 l Z) (I.tw l l0 Z) := by sorry

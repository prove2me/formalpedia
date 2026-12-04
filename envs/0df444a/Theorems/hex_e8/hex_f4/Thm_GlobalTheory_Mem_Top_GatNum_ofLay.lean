-- Prove2me | Theorems.hex_e8.hex_f4.Thm_GlobalTheory_Mem_Top_GatNum_ofLay
-- name    : GlobalTheory.Mem.Top.GatNum.ofLay
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:25:30.767154+00:00
-- url     : https://prove2.me/theorems/e8f4c210-5d9f-5e2e-b1eb-0e0fea8d11c3
-- title:
--   Gat Num: of Lay
-- statement:
--   The Gat Num construction uses the of Lay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AmbientBaseHeq.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AmbientBaseHeq.lean#L78-L82

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_6a.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EtaJUntw
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
variable {D : D7}

theorem GlobalTheory.Mem.Top.GatNum.ofLay {K : Ctx} (Y : Lay D) (hL : LedOK K.s K.C K.cD K.ch Y K.a K.b) {L : SizeData₂ D} (hs : L.sc = K.s)
    (hW : WtEq L K.a K.b) (hV : Val K.C K.cD K.ch L) {X : G.Inst D L} (hX : CanonInst X) (he : G.EpDef X K.C.cX.Ce)
    (hk : G.KapIDef X K.C.GK) (hf : ∀ w, G.ParametersFill X K.C.GK w) : GatNum K.s D := by sorry

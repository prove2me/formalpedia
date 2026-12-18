-- Prove2me | Theorems.hex_fd.hex_ee.Thm_P2M_UpperTheory_TNZ_CuspidalSupport__twist_detRep_one_f1111a93f583
-- name    : P2M_UpperTheory_TNZ_CuspidalSupport__twist_detRep_one_f1111a93f583
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:12:35.375138+00:00
-- url     : https://prove2.me/theorems/fdee68ee-9dca-5b3e-866b-db377e514dda
-- title:
--   P2 M Upper Theory TNZ Cuspidal Support  twist det Rep one f1111a93f583: P2 M Upper Theory TNZ Cuspidal Support  twist det Rep one f1111a93f583
-- statement:
--   The P2 M Upper Theory TNZ Cuspidal Support  twist det Rep one f1111a93f583 construction uses the P2 M Upper Theory TNZ Cuspidal Support  twist det Rep one f1111a93f583 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/CuspidalSupport2.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/CuspidalSupport2.lean#L15-L22

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalRepGLExistsSatakeParameters
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PrincipalSeriesSubquotientOfCharacters
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_f8.hex_9b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CuspidalSupport2
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.CuspidalSupport₂
variable {k : Type} [Field k]

theorem P2M_UpperTheory_TNZ_CuspidalSupport__twist_detRep_one_f1111a93f583 (χ η : kˣ →* ℂˣ) :
    twist (detRep (Fin 1) χ) (detChar (Fin 1) η) = detRep (Fin 1) (η * χ) := by sorry

alias «UpperTheory».«TNZ».«CuspidalSupport₂».«twist_detRep_one» := P2M_UpperTheory_TNZ_CuspidalSupport__twist_detRep_one_f1111a93f583

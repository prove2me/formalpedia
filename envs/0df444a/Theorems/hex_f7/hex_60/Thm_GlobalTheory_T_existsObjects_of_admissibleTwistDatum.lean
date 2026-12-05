-- Prove2me | Theorems.hex_f7.hex_60.Thm_GlobalTheory_T_existsObjects_of_admissibleTwistDatum
-- name    : GlobalTheory.T.existsObjects_of_admissibleTwistDatum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:24:58.090424+00:00
-- url     : https://prove2.me/theorems/f7607a3c-da5a-5b43-a5e8-2d0168366c63
-- title:
--   T: exists Objects of admissible Twist Datum
-- statement:
--   The T construction uses the exists Objects of admissible Twist Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsObjectsOfAdmissibleTwistDatumStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsObjectsOfAdmissibleTwistDatumStatement.lean#L8-L9

import Mathlib
import Definitions.hex_54.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsObjectsOfAdmissibleTwistDatum
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsObjectsOfAdmissibleTwistDatumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existsObjects_of_admissibleTwistDatum : ∀ QO : Par → ∀ D : D7, Obj D → Prop, LevelPrime → RecExP QO → ObjCP (fun κ => DC.withObj (ptO (QO κ))) := by sorry

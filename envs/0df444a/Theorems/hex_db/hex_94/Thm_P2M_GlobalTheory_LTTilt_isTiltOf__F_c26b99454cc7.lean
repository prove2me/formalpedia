-- Prove2me | Theorems.hex_db.hex_94.Thm_P2M_GlobalTheory_LTTilt_isTiltOf__F_c26b99454cc7
-- name    : P2M_GlobalTheory_LTTilt_isTiltOf__F_c26b99454cc7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:53.999213+00:00
-- url     : https://prove2.me/theorems/db94b551-a5fc-50af-b63d-8b4bb2638286
-- title:
--   P2 M Global Theory LTTilt is Tilt Of  F c26b99454cc7: P2 M Global Theory LTTilt is Tilt Of  F c26b99454cc7
-- statement:
--   The P2 M Global Theory LTTilt is Tilt Of  F c26b99454cc7 construction uses the P2 M Global Theory LTTilt is Tilt Of  F c26b99454cc7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L501-L512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L501-L512

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_LTTilt_isTiltOf__F_c26b99454cc7 {f : ℕ} {π : OC l} {x : OCb l} {v : ℕ → OC l} (hx : IsTiltOf f π x v) (g : GQ l) :
    IsTiltOf f π (Per.σF g x) (fun n => Per.σO g (v n)) := by sorry

alias «GlobalTheory».«LTTilt».«isTiltOf_σF» := P2M_GlobalTheory_LTTilt_isTiltOf__F_c26b99454cc7

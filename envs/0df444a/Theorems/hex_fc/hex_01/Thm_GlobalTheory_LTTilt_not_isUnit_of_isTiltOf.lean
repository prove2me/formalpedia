-- Prove2me | Theorems.hex_fc.hex_01.Thm_GlobalTheory_LTTilt_not_isUnit_of_isTiltOf
-- name    : GlobalTheory.LTTilt.not_isUnit_of_isTiltOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:10.090612+00:00
-- url     : https://prove2.me/theorems/fc01fa90-400f-5b1f-86cf-0da1373846ec
-- title:
--   LTTilt: not is Unit of is Tilt Of
-- statement:
--   The LTTilt construction uses the not is Unit of is Tilt Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L160-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L160-L173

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
variable {O : Type} [CommRing O] {l : ℕ} [hl : Fact l.Prime] [Fact (¬ IsUnit (l : O))]
variable (f : ℕ) (π : O)
variable {f π}

theorem GlobalTheory.LTTilt.not_isUnit_of_isTiltOf (hπl : (l : O) ∈ span {π}) (hπ : ¬ IsUnit π) {v : ℕ → O} {x : PreTilt O l}
    (hx : IsTiltOf f π x v) (h0 : v 0 ∈ span {π}) : ¬ IsUnit x := by sorry

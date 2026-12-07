-- Prove2me | Theorems.hex_f5.hex_bb.Thm_GlobalTheory_LTTilt_pow_sub_mem
-- name    : GlobalTheory.LTTilt.pow_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:50.493794+00:00
-- url     : https://prove2.me/theorems/f5bbaccb-394b-5e27-bf08-6f0d90782125
-- title:
--   LTTilt: pow sub mem
-- statement:
--   The LTTilt construction uses the pow sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L56-L59

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_9b.hex_dd.Thm_GlobalTheory_UnramValue_pow_sub_mem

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
omit [hl : Fact l.Prime] [Fact (¬ IsUnit (l : O))]

theorem GlobalTheory.LTTilt.pow_sub_mem (I : Ideal O) {a b : O} (h : a - b ∈ I) (m : ℕ) : a ^ m - b ^ m ∈ I := by sorry

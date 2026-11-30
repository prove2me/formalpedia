-- Prove2me | Theorems.hex_e8.hex_f2.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_monic
-- name    : GroundTheory.LocalField.FormalGroup.ltPolyIter_monic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:33:29.104861+00:00
-- url     : https://prove2.me/theorems/e8f2184c-7c28-5dda-bd02-1667f582158c
-- title:
--   Formal Group: lt Poly Iter monic
-- statement:
--   The Formal Group construction uses the lt Poly Iter monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L102-L112

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GroundTheory.LocalField.FormalGroup.ltPolyIter_monic (π : 𝒪[K]) (n : ℕ) : (ltPolyIter π n).Monic ∧
    (ltPolyIter π n).natDegree = Nat.card 𝓀[K] ^ n := by sorry

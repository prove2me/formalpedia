-- Prove2me | Theorems.hex_fe.hex_1a.Thm_GroundTheory_ProfCoh_IdeleLimit_toClassLimit_smul
-- name    : GroundTheory.ProfCoh.IdeleLimit.toClassLimit_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:24.494669+00:00
-- url     : https://prove2.me/theorems/fe1ab368-aff0-5699-a355-e651378c228f
-- title:
--   Idele Limit: to Class Limit smul
-- statement:
--   The Idele Limit construction uses the to Class Limit smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/SmulOfEqOfMemFixingSubgroup.lean#L215-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/SmulOfEqOfMemFixingSubgroup.lean#L215-L218

import Mathlib
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_96.hex_57.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_SmulOfEqOfMemFixingSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.IdeleLimit
open FiniteSubfield

theorem GroundTheory.ProfCoh.IdeleLimit.toClassLimit_smul (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (z : IdeleLimit) :
    toClassLimit (σ • z) = σ • toClassLimit z := by sorry

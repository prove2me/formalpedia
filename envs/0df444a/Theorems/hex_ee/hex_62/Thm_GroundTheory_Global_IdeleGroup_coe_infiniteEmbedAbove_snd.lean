-- Prove2me | Theorems.hex_ee.hex_62.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedAbove_snd
-- name    : GroundTheory.Global.IdeleGroup.coe_infiniteEmbedAbove_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:03:19.385767+00:00
-- url     : https://prove2.me/theorems/ee62eaa8-4e83-476c-9a3e-81e5442972a2
-- title:
--   Idele Group: coe infinite Embed Above snd
-- statement:
--   The Idele Group construction uses the coe infinite Embed Above snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L67-L69

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : InfinitePlace K)
omit [NumberField K]

theorem GroundTheory.Global.IdeleGroup.coe_infiniteEmbedAbove_snd (y : (w : v.placesOver L) → (w.1.Completion)ˣ) :
    ((infiniteEmbedAbove v y : IdeleGroup L) : 𝔸[L]).2 = 1 := by sorry

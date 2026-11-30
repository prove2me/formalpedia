-- Prove2me | Theorems.hex_f1.hex_4e.Thm_GroundTheory_Global_IdeleGroup_infiniteProjAbove_infiniteEmbedAbove_of_ne
-- name    : GroundTheory.Global.IdeleGroup.infiniteProjAbove_infiniteEmbedAbove_of_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:06:59.480482+00:00
-- url     : https://prove2.me/theorems/f14e85e3-571c-5ac1-8b15-690e01f1cba8
-- title:
--   Idele Group: infinite Proj Above infinite Embed Above of ne
-- statement:
--   The Idele Group construction uses the infinite Proj Above infinite Embed Above of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L170-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L170-L180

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

theorem GroundTheory.Global.IdeleGroup.infiniteProjAbove_infiniteEmbedAbove_of_ne {v v' : InfinitePlace K} (h : v' ≠ v)
    (y : (w : v.placesOver L) → (w.1.Completion)ˣ) :
    infiniteProjAbove v' (infiniteEmbedAbove v y) = 1 := by sorry

-- Prove2me | Theorems.hex_ee.hex_a9.Thm_GroundTheory_Global_IdeleGroup_infiniteProjAbove_finiteEmbedAbove
-- name    : GroundTheory.Global.IdeleGroup.infiniteProjAbove_finiteEmbedAbove
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:06:20.262385+00:00
-- url     : https://prove2.me/theorems/eea9d8e4-7dce-5bbe-bb2f-f9c8990a8c56
-- title:
--   Idele Group: infinite Proj Above finite Embed Above
-- statement:
--   The Idele Group construction uses the infinite Proj Above finite Embed Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L189-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/InfinitePlaces.lean#L189-L192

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

theorem GroundTheory.Global.IdeleGroup.infiniteProjAbove_finiteEmbedAbove (v' : HeightOneSpectrum (𝓞 K))
    (y : (w : PlacesOver L v') → (w.1.adicCompletion L)ˣ) :
    infiniteProjAbove v (finiteEmbedAbove v' y) = 1 := by sorry

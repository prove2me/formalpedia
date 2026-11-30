-- Prove2me | Theorems.hex_db.hex_8b.Thm_GroundTheory_GroupCoh_tateZeroClass_surjective
-- name    : GroundTheory.GroupCoh.tateZeroClass_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T23:44:44.532265+00:00
-- url     : https://prove2.me/theorems/db8b7ec1-bdb3-407c-adfd-ebce97fcefe4
-- title:
--   Group Coh: tate Zero Class surjective
-- statement:
--   The Group Coh construction uses the tate Zero Class surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateZeroClass.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/TateZeroClass.lean#L21-L26

import Mathlib
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_7d.hex_e4.Def_GroundTheory_TateCohomology_TateZeroClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory Limits Rep groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

theorem GroundTheory.GroupCoh.tateZeroClass_surjective (M : Rep.{u} k G) : Function.Surjective (tateZeroClass M) := by sorry

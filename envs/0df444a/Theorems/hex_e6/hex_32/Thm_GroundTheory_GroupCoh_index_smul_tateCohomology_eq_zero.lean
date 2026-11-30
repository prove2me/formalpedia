-- Prove2me | Theorems.hex_e6.hex_32.Thm_GroundTheory_GroupCoh_index_smul_tateCohomology_eq_zero
-- name    : GroundTheory.GroupCoh.index_smul_tateCohomology_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:55:02.501876+00:00
-- url     : https://prove2.me/theorems/e632af96-93e7-596b-88cc-f66604fd1f0b
-- title:
--   Group Coh: index smul tate Cohomology eq zero
-- statement:
--   The Group Coh construction uses the index smul tate Cohomology eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/CohTrivial.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/TateCohomology/CohTrivial.lean#L17-L23

import Mathlib
import Definitions.hex_11.hex_7c.Def_GroundTheory_TateCohomology_CohTrivialPGroup
import Definitions.hex_9c.hex_9b.Def_GroundTheory_TateCohomology_TateGroupIso
import Definitions.hex_49.hex_55.Def_GroundTheory_TateCohomology_CoresRes
import Definitions.hex_3f.hex_eb.Def_GroundTheory_TateCohomology_CohTrivial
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
open CategoryTheory Limits Rep
universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

theorem GroundTheory.GroupCoh.index_smul_tateCohomology_eq_zero (A : Rep.{u} k G) (n : ℤ) (P : Subgroup G) [Fintype P]
    (hP : IsZero (tateCohomology (res P.subtype A) n)) (x : tateCohomology A n) :
    P.index • x = 0 := by sorry

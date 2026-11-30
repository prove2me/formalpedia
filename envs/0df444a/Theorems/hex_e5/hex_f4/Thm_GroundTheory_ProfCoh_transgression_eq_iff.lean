-- Prove2me | Theorems.hex_e5.hex_f4.Thm_GroundTheory_ProfCoh_transgression_eq_iff
-- name    : GroundTheory.ProfCoh.transgression_eq_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:41:45.380981+00:00
-- url     : https://prove2.me/theorems/e5f487bf-8494-5a3d-beae-f27d4b12a150
-- title:
--   Prof Coh: transgression eq iff
-- statement:
--   The Prof Coh construction uses the transgression eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Transgression.lean#L345-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/Transgression.lean#L345-L349

import Mathlib
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.transgression_eq_iff (hN : IsClosed (N : Set G)) (h : cohomologyConjInvariants A N 1)
    (t : cohomology (A.quotientToInvariants N) 2) :
    transgression A N hN h = t ↔ IsTransgression A N h t := by sorry

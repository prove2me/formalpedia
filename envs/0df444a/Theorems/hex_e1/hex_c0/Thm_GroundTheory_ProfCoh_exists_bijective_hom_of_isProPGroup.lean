-- Prove2me | Theorems.hex_e1.hex_c0.Thm_GroundTheory_ProfCoh_exists_bijective_hom_of_isProPGroup
-- name    : GroundTheory.ProfCoh.exists_bijective_hom_of_isProPGroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:49:04.180213+00:00
-- url     : https://prove2.me/theorems/e1c0491c-cb27-55bb-a3f6-fee4bac58464
-- title:
--   Prof Coh: exists bijective hom of is Pro PGroup
-- statement:
--   The Prof Coh construction uses the exists bijective hom of is Pro PGroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/NotDvdSuperIndexBotOfIsProPGroup.lean#L23-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/NotDvdSuperIndexBotOfIsProPGroup.lean#L23-L122

import Mathlib
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
import Definitions.hex_b0.hex_50.Def_GroundTheory_ProfiniteCohomology_IsProPGroupSubgroupIffIsPGroupMap
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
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
open CategoryTheory Limits
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
attribute [local instance 2000] Rep.hV2
omit [TotallyDisconnectedSpace G]

theorem GroundTheory.ProfCoh.exists_bijective_hom_of_isProPGroup {p : ℕ} (hp : p.Prime) (hG : IsProPGroup p G)
    (A : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep A] (hsimple : IsSimpleOrder (Subrepresentation A.ρ))
    (hA : ∀ a : A, p • a = 0) :
    ∃ f : Rep.trivial (ULift.{u} ℤ) G (ULift.{u} (ZMod p)) ⟶ A, Function.Bijective f.hom := by sorry

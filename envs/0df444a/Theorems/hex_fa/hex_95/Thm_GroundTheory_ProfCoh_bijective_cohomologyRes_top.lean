-- Prove2me | Theorems.hex_fa.hex_95.Thm_GroundTheory_ProfCoh_bijective_cohomologyRes_top
-- name    : GroundTheory.ProfCoh.bijective_cohomologyRes_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:39:13.423619+00:00
-- url     : https://prove2.me/theorems/fa95582e-f6f7-5756-872e-e9bec7e6021f
-- title:
--   Prof Coh: bijective cohomology Res top
-- statement:
--   The Prof Coh construction uses the bijective cohomology Res top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L295-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L295-L300

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.bijective_cohomologyRes_top {k : Type u} [CommRing k] (A : Rep.{u} k G) [IsDiscreteRep A]
    (m : ℕ) : Function.Bijective (cohomologyRes A ((⊤ : OpenSubgroup G) : Subgroup G) m).hom := by sorry

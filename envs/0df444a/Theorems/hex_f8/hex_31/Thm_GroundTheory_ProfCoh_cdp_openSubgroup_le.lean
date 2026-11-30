-- Prove2me | Theorems.hex_f8.hex_31.Thm_GroundTheory_ProfCoh_cdp_openSubgroup_le
-- name    : GroundTheory.ProfCoh.cdp_openSubgroup_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:31.89613+00:00
-- url     : https://prove2.me/theorems/f831aeb9-1cab-521a-803c-e0359106c642
-- title:
--   Prof Coh: cdp open Subgroup le
-- statement:
--   The Prof Coh construction uses the cdp open Subgroup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/CdpOpenSubgroupLe.lean#L27-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologicalDimension/CdpOpenSubgroupLe.lean#L27-L35

import Mathlib
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_2a.hex_09.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_CdpOpenSubgroupLe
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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem GroundTheory.ProfCoh.cdp_openSubgroup_le (p : ℕ) (U : OpenSubgroup G) : cdp p (U : Subgroup G) ≤ cdp p G := by sorry

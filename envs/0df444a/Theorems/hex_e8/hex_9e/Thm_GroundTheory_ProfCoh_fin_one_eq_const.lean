-- Prove2me | Theorems.hex_e8.hex_9e.Thm_GroundTheory_ProfCoh_fin_one_eq_const
-- name    : GroundTheory.ProfCoh.fin_one_eq_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:20.5464+00:00
-- url     : https://prove2.me/theorems/e89e0562-4edb-4fd0-a692-c2d643062022
-- title:
--   Prof Coh: fin one eq const
-- statement:
--   The Prof Coh construction uses the fin one eq const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/CohomologyResMemCohomologyConjInvariants.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/CohomologyResMemCohomologyConjInvariants.lean#L48-L49

import Mathlib
import Definitions.hex_b2.hex_87.Def_GroundTheory_TateCohomology_ConjAction
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
omit [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.fin_one_eq_const (g : Fin 1 → G) : g = fun _ => g 0 := by sorry

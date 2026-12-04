-- Prove2me | Theorems.hex_f5.hex_14.Thm_GroundTheory_ProfCoh_idelesShortComplexRes_shortExact
-- name    : GroundTheory.ProfCoh.idelesShortComplexRes_shortExact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:03:00.165484+00:00
-- url     : https://prove2.me/theorems/f514067b-baf5-56a5-88f1-fcdb72c6e6f9
-- title:
--   Prof Coh: ideles Short Complex Res short Exact
-- statement:
--   The Prof Coh construction uses the ideles Short Complex Res short Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/ClassLimitDefs.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/ClassLimitDefs.lean#L81-L82

import Mathlib
import Definitions.hex_72.hex_8f.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Sequence
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure
import Definitions.hex_68.hex_fe.Def_GroundTheory_ProfiniteCohomology_GaloisModules_Discrete
import Definitions.hex_40.hex_3c.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_ClassLimitDefs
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
universe u
open CategoryTheory NumberField IntermediateField GroundTheory.Global FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (K : FiniteSubfield)

theorem GroundTheory.ProfCoh.idelesShortComplexRes_shortExact : (idelesShortComplexRes K).ShortExact := by sorry

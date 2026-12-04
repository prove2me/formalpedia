-- Prove2me | Theorems.hex_f8.hex_74.Thm_GroundTheory_ProfCoh_levelCochainsMap_comp_levelCochainsInfl
-- name    : GroundTheory.ProfCoh.levelCochainsMap_comp_levelCochainsInfl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:28.939202+00:00
-- url     : https://prove2.me/theorems/f8749b2d-2d24-5e41-a2f1-afe48ab3e99c
-- title:
--   Prof Coh: level Cochains Map comp level Cochains Infl
-- statement:
--   The Prof Coh construction uses the level Cochains Map comp level Cochains Infl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LevelsColimit.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/LevelsColimit.lean#L33-L36

import Mathlib
import Definitions.hex_72.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_84.hex_36.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LevelsColimit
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
open CategoryTheory NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  FiniteSubfield IdeleLimit
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (K : FiniteSubfield)
variable {K}

theorem GroundTheory.ProfCoh.levelCochainsMap_comp_levelCochainsInfl {p q : GLevel K} (h : p ≤ q) :
    levelCochainsMap h ≫ levelCochainsInfl q = levelCochainsInfl p := by sorry

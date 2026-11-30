-- Prove2me | Theorems.hex_e4.hex_45.Thm_GroundTheory_ProfCoh_evalCharQZ_apply
-- name    : GroundTheory.ProfCoh.evalCharQZ_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:10.503013+00:00
-- url     : https://prove2.me/theorems/e445ae8a-4afa-5135-972c-284e027d3c27
-- title:
--   Prof Coh: eval Char QZ apply
-- statement:
--   The Prof Coh construction uses the eval Char QZ apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/Unramified.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/Unramified.lean#L93-L95

import Mathlib
import Definitions.hex_45.hex_58.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_IntegerUnitsToUnitsHomApply
import Definitions.hex_57.hex_69.Def_GroundTheory_LocalFields_UnramifiedNorms
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
import Definitions.hex_5e.hex_d9.Def_GroundTheory_TateCohomology_TateLow
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_cf.hex_8f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_Unramified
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
open CategoryTheory Limits GroundTheory.LocalField ValuativeRel
variable {G : Type} [Group G]

theorem GroundTheory.ProfCoh.evalCharQZ_apply (σ : G) (χ : Additive G →+ AddCircle (1 : ℚ)) :
    evalCharQZ σ χ = QZ.toAddCircle.symm (χ (Additive.ofMul σ)) := by sorry

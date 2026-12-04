-- Prove2me | Theorems.hex_e2.hex_9c.Thm_GroundTheory_ProfCoh_coindToCosetFun_bijective
-- name    : GroundTheory.ProfCoh.coindToCosetFun_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:55:00.401479+00:00
-- url     : https://prove2.me/theorems/e29cbe07-3457-5b8e-8678-6938fe8b920c
-- title:
--   Prof Coh: coind To Coset Fun bijective
-- statement:
--   The Prof Coh construction uses the coind To Coset Fun bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ShapiroCoind.lean#L189-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ShapiroCoind.lean#L189-L199

import Mathlib
import Definitions.hex_f3.hex_78.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroDefs
import Definitions.hex_dc.hex_b2.Def_GroundTheory_ProfiniteCohomology_EulerCharDefs
import Definitions.hex_96.hex_ef.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeModules
import Definitions.hex_65.hex_47.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroCoind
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
noncomputable section
variable {k G : Type u} [CommRing k] [Group G] (U : Subgroup G) (B : Rep.{u} k U)

theorem GroundTheory.ProfCoh.coindToCosetFun_bijective : Function.Bijective (coindToCosetFun U B) := by sorry

-- Prove2me | Theorems.hex_f7.hex_5c.Thm_GroundTheory_ProfCoh_zmodToCyclic_comp_cyclicToZMod
-- name    : GroundTheory.ProfCoh.zmodToCyclic_comp_cyclicToZMod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:37:35.205267+00:00
-- url     : https://prove2.me/theorems/f75cb6e7-9b43-5f91-8cee-5b6cf06694e4
-- title:
--   Prof Coh: zmod To Cyclic comp cyclic To ZMod
-- statement:
--   The Prof Coh construction uses the zmod To Cyclic comp cyclic To ZMod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L269-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L269-L270

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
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
variable {G : Type u} [Group G] {n : ℕ} (D : Rep.{u} (ULift.{u} ℤ) G) (e : D ≃+ ZMod n)
  (htriv : ∀ (g : G) (d : D), D.ρ g d = d)

theorem GroundTheory.ProfCoh.zmodToCyclic_comp_cyclicToZMod : zmodToCyclic D e htriv ≫ cyclicToZMod D e htriv = 𝟙 _ := by sorry

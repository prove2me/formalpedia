-- Prove2me | Theorems.hex_eb.hex_0e.Thm_GroundTheory_ProfCoh_DualityHypotheses_isPerfectPairing_openSubgroupOf
-- name    : GroundTheory.ProfCoh.DualityHypotheses.isPerfectPairing_openSubgroupOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:41:48.722483+00:00
-- url     : https://prove2.me/theorems/eb0e4ad3-6e8a-56c2-acb6-720e7a5d5d74
-- title:
--   Duality Hypotheses: is Perfect Pairing open Subgroup Of
-- statement:
--   The Duality Hypotheses construction uses the is Perfect Pairing open Subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L199-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L199-L229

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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
open GroundTheory.ProfCoh.DualityHypotheses
variable (H : DualityHypotheses n D)
include H

theorem GroundTheory.ProfCoh.DualityHypotheses.isPerfectPairing_openSubgroupOf (U V : OpenSubgroup G) (hVU : V ≤ U) :
    IsPerfectPairing
      (bilinAddHom (cupPairing (zmodMulPairing n (Rep.res (openSubgroupOf U V :
        Subgroup (U : Subgroup G)).subtype (Rep.res (U : Subgroup G).subtype D))
        (nsmul_eq_zero_of_nonempty_addEquiv H.nonempty_addEquiv)) (show 1 + 1 = 2 from rfl)))
      ((H.t U).toAddMonoidHom.comp (cohomologyCores (openSubgroupOf U V)
        (Rep.res (U : Subgroup G).subtype D) 2).hom.toAddMonoidHom) := by sorry

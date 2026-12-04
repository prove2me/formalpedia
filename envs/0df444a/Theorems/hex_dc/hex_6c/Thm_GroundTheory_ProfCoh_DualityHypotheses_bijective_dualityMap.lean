-- Prove2me | Theorems.hex_dc.hex_6c.Thm_GroundTheory_ProfCoh_DualityHypotheses_bijective_dualityMap
-- name    : GroundTheory.ProfCoh.DualityHypotheses.bijective_dualityMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:53:58.289606+00:00
-- url     : https://prove2.me/theorems/dc6c3a4c-ae6f-5a01-b138-76a56d94fd22
-- title:
--   Duality Hypotheses: bijective duality Map
-- statement:
--   The Duality Hypotheses construction uses the bijective duality Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L264-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean#L264-L268

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
import Theorems.hex_77.hex_f5.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_bijective_dualityMap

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
  [TotallyDisconnectedSpace G] {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
open GroundTheory.ProfCoh.DualityHypotheses
variable (H : DualityHypotheses n D)
include H

theorem GroundTheory.ProfCoh.DualityHypotheses.bijective_dualityMap (U : OpenSubgroup G) (M : Rep.{u} (ULift.{u} ℤ) (U : Subgroup G))
    [IsDiscreteRep M] [Finite M] (hM : ∀ m : M, n • m = 0) {r s : ℕ} (h : r + s = 2) :
    Function.Bijective
      (dualityMap (Rep.res (U : Subgroup G).subtype D) h (H.t U).toAddMonoidHom M) := by sorry

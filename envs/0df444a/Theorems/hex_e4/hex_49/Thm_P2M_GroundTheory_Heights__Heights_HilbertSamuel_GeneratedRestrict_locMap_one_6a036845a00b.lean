-- Prove2me | Theorems.hex_e4.hex_49.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_one_6a036845a00b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_one_6a036845a00b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:26.241475+00:00
-- url     : https://prove2.me/theorems/e4490433-afe1-51a7-8df8-9c6bb3cfb66b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map one 6a036845a00b: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map one 6a036845a00b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map one 6a036845a00b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Restrict loc Map one 6a036845a00b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedRestrict.lean#L71-L76

import Mathlib
import Definitions.hex_f6.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedRestrict
import Definitions.hex_7c.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedRestrict
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V W : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_one_6a036845a00b (hVW : V ≤ W) (T : Submonoid (MRingOver S ι)) :
    locMap T (quotMap hVW) (1 : LocalizedModule T (MRingOver S ι ⧸ V)) = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedRestrict».«locMap_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedRestrict_locMap_one_6a036845a00b

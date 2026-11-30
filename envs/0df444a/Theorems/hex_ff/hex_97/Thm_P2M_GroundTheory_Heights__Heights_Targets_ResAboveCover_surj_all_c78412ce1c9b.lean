-- Prove2me | Theorems.hex_ff.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_surj_all_c78412ce1c9b
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_surj_all_c78412ce1c9b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:16:39.39861+00:00
-- url     : https://prove2.me/theorems/ff97d380-d958-5f4f-9f37-c68a6238377d
-- title:
--   P2 M Ground Theory Heights  Heights Targets Res Above Cover surj all c78412ce1c9b: P2 M Ground Theory Heights  Heights Targets Res Above Cover surj all c78412ce1c9b
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Res Above Cover surj all c78412ce1c9b construction uses the P2 M Ground Theory Heights  Heights Targets Res Above Cover surj all c78412ce1c9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L116-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PResAboveCover.lean#L116-L130

import Mathlib
import Definitions.hex_54.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsResAboveCover
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Topology Filter ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_surj_all_c78412ce1c9b (hND : HilbertSamuel.NonvanishingDense.Statement)
    (P J : Ideal (MRing ι)) {e d : ℕ} (R : AnLogRes P J e) (hP : IsArithVar P d) :
    ∀ v ∈ mcPts P, ∃ x, SameOrbit v (R.lift x x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ResAboveCover».«surj_all» := P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_surj_all_c78412ce1c9b

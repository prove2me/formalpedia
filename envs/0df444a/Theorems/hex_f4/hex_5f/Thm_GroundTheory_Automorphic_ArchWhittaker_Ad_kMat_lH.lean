-- Prove2me | Theorems.hex_f4.hex_5f.Thm_GroundTheory_Automorphic_ArchWhittaker_Ad_kMat_lH
-- name    : GroundTheory.Automorphic.ArchWhittaker.Ad_kMat_lH
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:28:38.990875+00:00
-- url     : https://prove2.me/theorems/f45f5171-3056-4823-83f8-40d81b2491a3
-- title:
--   Arch Whittaker: Ad k Mat l H
-- statement:
--   The Arch Whittaker construction uses the Ad k Mat l H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L224-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L224-L231

import Mathlib
import Definitions.hex_90.hex_3c.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Frechet
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_1b.hex_b3.Def_GroundTheory_AutomorphicForms_RealGroupsKAK
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

theorem GroundTheory.Automorphic.ArchWhittaker.Ad_kMat_lH (θ : ℝ) :
    hGL2.Ad (kMat θ) lH = Real.cos (2 * θ) • lH - Real.sin (2 * θ) • lS := by sorry

-- Prove2me | Theorems.hex_ff.hex_8e.Thm_GlobalTheory_HomStab_grpHMap_stab_surjective_congr
-- name    : GlobalTheory.HomStab.grpHMap_stab_surjective_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:56:46.406881+00:00
-- url     : https://prove2.me/theorems/ff8eb190-fa78-50dd-b24a-1dc171c82f0d
-- title:
--   Hom Stab: grp HMap stab surjective congr
-- statement:
--   The Hom Stab construction uses the grp HMap stab surjective congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/GroupHomologyGLStabSurjectiveOfStableRangeInduct.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/GroupHomologyGLStabSurjectiveOfStableRangeInduct.lean#L12-L15

import Mathlib
import Definitions.hex_7b.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_MemSplitSeqIff
import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_3e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_QuillenStabilisationSurjectiveBottom
import Definitions.hex_b5.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SplitSeqFirstPageIsoAndDifferential
import Definitions.hex_2a.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SplitSequenceRepComplexExact
import Definitions.hex_d5.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SplitSeqExactAtOfTwoMulAddStableRangeLe
import Definitions.hex_db.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_GroupHomologyGLStabSurjectiveOfStableRangeInduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab GlobalTheory.SeqCx UpperTheory.V.KL
open GlobalTheory GlobalTheory.HomStab

theorem GlobalTheory.HomStab.grpHMap_stab_surjective_congr (R : Type) [CommRing R] (i a b a' b' : ℕ) (h : a ≤ b) (h' : a' ≤ b') (ha : a = a') (hb : b = b')
    (hs : Function.Surjective (grpHMap (stab R a b h) i).hom) :
    Function.Surjective (grpHMap (stab R a' b' h') i).hom := by sorry

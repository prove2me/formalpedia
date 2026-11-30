-- Prove2me | Theorems.hex_f1.hex_07.Thm_GlobalTheory_EmbThroughCompletion_norm_le_one_of_isIntegral
-- name    : GlobalTheory.EmbThroughCompletion.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:05:03.35853+00:00
-- url     : https://prove2.me/theorems/f10719d7-5ec8-5bf7-957e-d18d26463ad2
-- title:
--   Emb Through Completion: norm le one of is Integral
-- statement:
--   The Emb Through Completion construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceEmb.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceEmb.lean#L10-L20

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.LengthValuationTwists
open GlobalTheory GlobalTheory.EmbThroughCompletion

theorem GlobalTheory.EmbThroughCompletion.norm_le_one_of_isIntegral {R C : Type} [CommRing R] [NormedField C] [IsUltrametricDist C]
    [Algebra R C] (hR : ∀ r : R, ‖algebraMap R C r‖ ≤ 1) {x : C} (hx : IsIntegral R x) : ‖x‖ ≤ 1 := by sorry

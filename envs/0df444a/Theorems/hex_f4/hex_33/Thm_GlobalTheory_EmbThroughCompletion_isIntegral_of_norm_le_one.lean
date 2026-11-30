-- Prove2me | Theorems.hex_f4.hex_33.Thm_GlobalTheory_EmbThroughCompletion_isIntegral_of_norm_le_one
-- name    : GlobalTheory.EmbThroughCompletion.isIntegral_of_norm_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:21:53.020949+00:00
-- url     : https://prove2.me/theorems/f4338d00-f7ce-4577-b61d-2fd938d24b6e
-- title:
--   Emb Through Completion: is Integral of norm le one
-- statement:
--   The Emb Through Completion construction uses the is Integral of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceEmb.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceEmb.lean#L63-L71

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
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
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.EmbThroughCompletion.isIntegral_of_norm_le_one (x : PadicAlgCl l) (h : ‖x‖ ≤ 1) : IsIntegral ℤ_[l] x := by sorry

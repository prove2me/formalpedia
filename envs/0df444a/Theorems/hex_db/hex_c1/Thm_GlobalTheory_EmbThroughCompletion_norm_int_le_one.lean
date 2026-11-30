-- Prove2me | Theorems.hex_db.hex_c1.Thm_GlobalTheory_EmbThroughCompletion_norm_int_le_one
-- name    : GlobalTheory.EmbThroughCompletion.norm_int_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:28:51.568701+00:00
-- url     : https://prove2.me/theorems/dbc1c205-f67b-533f-bfab-a546687bc599
-- title:
--   Emb Through Completion: norm int le one
-- statement:
--   The Emb Through Completion construction uses the norm int le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceEmb.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceEmb.lean#L24-L26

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
variable {E C : Type} [Field E] [NumberField E] [NormedField C] [IsUltrametricDist C]

theorem GlobalTheory.EmbThroughCompletion.norm_int_le_one (a : E →+* C) (x : 𝓞 E) : ‖a (x : E)‖ ≤ 1 := by sorry

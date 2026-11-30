-- Prove2me | Theorems.hex_db.hex_66.Thm_GlobalTheory_SA_AmbSig_amb_of_sig
-- name    : GlobalTheory.SA.AmbSig.amb_of_sig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:41:44.13619+00:00
-- url     : https://prove2.me/theorems/db6649fe-d7e5-5bf1-ae04-efa005a59346
-- title:
--   Amb Sig: amb of sig
-- statement:
--   The Amb Sig construction uses the amb of sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfDiag.lean#L60-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfDiag.lean#L60-L127

import Mathlib
import Definitions.hex_0b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmStarOfIsCMUnram
import Definitions.hex_0f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsRest
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_5d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.SA GlobalTheory.SA.AmbSig
open Matrix Module

theorem GlobalTheory.SA.AmbSig.amb_of_sig : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (k r : ℕ),
    GlobalTheory.SA.CMStar E → S.SigOK → (∀ τ : E →+* ℂ, S.sig τ = (k + r, r + 1)) → GlobalTheory.SA.Amb S k r := by sorry

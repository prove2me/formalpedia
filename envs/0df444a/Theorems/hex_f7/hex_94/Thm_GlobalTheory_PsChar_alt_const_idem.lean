-- Prove2me | Theorems.hex_f7.hex_94.Thm_GlobalTheory_PsChar_alt_const_idem
-- name    : GlobalTheory.PsChar.alt_const_idem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:09:09.327819+00:00
-- url     : https://prove2.me/theorems/f7949810-af5a-477e-a6d0-8e381fa47511
-- title:
--   Ps Char: alt const idem
-- statement:
--   The Ps Char construction uses the alt const idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterApplyIdempotentNatLe.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterApplyIdempotentNatLe.lean#L12-L22

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_9f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterApplyIdempotentNatLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N GlobalTheory.PsChar
open GlobalTheory GlobalTheory.PsChar
variable {M A : Type*} [Monoid M] [CommRing A]

theorem GlobalTheory.PsChar.alt_const_idem (T : M → A) (e : M) (he : e * e = e) :
    ∀ n : ℕ, alt T n (fun _ => e) = ∏ i ∈ Finset.range n, (T e - (i : A))
  := by sorry

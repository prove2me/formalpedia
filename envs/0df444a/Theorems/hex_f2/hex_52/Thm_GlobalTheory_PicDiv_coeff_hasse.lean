-- Prove2me | Theorems.hex_f2.hex_52.Thm_GlobalTheory_PicDiv_coeff_hasse
-- name    : GlobalTheory.PicDiv.coeff_hasse
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:52:10.269885+00:00
-- url     : https://prove2.me/theorems/f252521a-628b-5b70-98da-f9e490a69408
-- title:
--   Pic Div: coeff hasse
-- statement:
--   The Pic Div construction uses the coeff hasse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffHasse.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffHasse.lean#L12-L14

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PicDiv
variable {R : Type*} [CommRing R]

theorem GlobalTheory.PicDiv.coeff_hasse (l n : ℕ) (φ : PowerSeries R) :
    PowerSeries.coeff n (hasse l φ) = ((n + l).choose l : R) * PowerSeries.coeff (n + l) φ := by sorry

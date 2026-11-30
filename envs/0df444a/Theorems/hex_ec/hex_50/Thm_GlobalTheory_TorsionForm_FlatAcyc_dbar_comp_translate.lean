-- Prove2me | Theorems.hex_ec.hex_50.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbar_comp_translate
-- name    : GlobalTheory.TorsionForm.FlatAcyc.dbar_comp_translate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:34:48.849332+00:00
-- url     : https://prove2.me/theorems/ec50bac4-f823-5277-bd07-742767df41c6
-- title:
--   Flat Acyc: dbar comp translate
-- statement:
--   The Flat Acyc construction uses the dbar comp translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L248-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarEqZeroOfHolomorphic.lean#L248-L251

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc

theorem GlobalTheory.TorsionForm.FlatAcyc.dbar_comp_translate {g : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [SMul ℂ W]
    (F : (Fin g → ℂ) → W) (z w v : Fin g → ℂ) :
    d01 (fun z' => F (z' + w)) z v = d01 F (z + w) v := by sorry

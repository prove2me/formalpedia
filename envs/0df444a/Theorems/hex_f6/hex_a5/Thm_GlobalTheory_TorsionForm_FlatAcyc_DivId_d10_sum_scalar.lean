-- Prove2me | Theorems.hex_f6.hex_a5.Thm_GlobalTheory_TorsionForm_FlatAcyc_DivId_d10_sum_scalar
-- name    : GlobalTheory.TorsionForm.FlatAcyc.DivId.d10_sum_scalar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:33:37.721841+00:00
-- url     : https://prove2.me/theorems/f6a5d656-a792-4c7a-a282-8422a728681e
-- title:
--   Div Id: d10 sum scalar
-- statement:
--   The Div Id construction uses the d10 sum scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10OfRealEqMulLog.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/D10OfRealEqMulLog.lean#L11-L15

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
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
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DivId

theorem GlobalTheory.TorsionForm.FlatAcyc.DivId.d10_sum_scalar {g : ℕ} {ι : Type} (s : Finset ι) {F : ι → (Fin g → ℂ) → ℂ}
    {P : Fin g → ℂ} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) P) (v : Fin g → ℂ) :
    d10 (fun Q => ∑ i ∈ s, F i Q) P v = ∑ i ∈ s, d10 (F i) P v := by sorry

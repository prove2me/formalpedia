-- Prove2me | Theorems.hex_f9.hex_88.Thm_GlobalTheory_TorsionForm_sp_vecMul_quasiMeasurePreserving
-- name    : GlobalTheory.TorsionForm.sp_vecMul_quasiMeasurePreserving
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:47:02.159057+00:00
-- url     : https://prove2.me/theorems/f988737f-b302-4222-aff1-0d7ce3f7541d
-- title:
--   Torsion Form: sp vec Mul quasi Measure Preserving
-- statement:
--   The Torsion Form construction uses the sp vec Mul quasi Measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSymplecticPreimage.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSymplecticPreimage.lean#L21-L34

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSymplecticPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm

theorem GlobalTheory.TorsionForm.sp_vecMul_quasiMeasurePreserving {g : ℕ} (γ : Sp g) :
    Measure.QuasiMeasurePreserving (fun x : Fl g => x ᵥ* γ.mat) volume volume := by sorry

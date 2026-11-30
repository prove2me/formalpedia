-- Prove2me | Theorems.hex_e2.hex_a1.Thm_GlobalTheory_TorsionForm_sp_vecMul_inv_vecMul
-- name    : GlobalTheory.TorsionForm.sp_vecMul_inv_vecMul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:47:26.728343+00:00
-- url     : https://prove2.me/theorems/e2a1050b-9d84-5b01-b182-0c2a739c921e
-- title:
--   Torsion Form: sp vec Mul inv vec Mul
-- statement:
--   The Torsion Form construction uses the sp vec Mul inv vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSymplecticPreimage.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainSymplecticPreimage.lean#L16-L19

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

theorem GlobalTheory.TorsionForm.sp_vecMul_inv_vecMul {g : ℕ} (γ : Sp g) (x : Fl g) :
    (x ᵥ* (γ⁻¹).mat) ᵥ* γ.mat = x := by sorry

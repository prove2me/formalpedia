-- Prove2me | Theorems.hex_fb.hex_6a.Thm_P2M_GlobalTheory_PolyEntryMul_totalDegree_bind__le_of_le_one_2e1c0c3eb6f8
-- name    : P2M_GlobalTheory_PolyEntryMul_totalDegree_bind__le_of_le_one_2e1c0c3eb6f8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:29:41.572788+00:00
-- url     : https://prove2.me/theorems/fb6a686f-3628-418c-837d-c25445728c3a
-- title:
--   P2 M Global Theory Poly Entry Mul total Degree bind  le of le one 2e1c0c3eb6f8: P2 M Global Theory Poly Entry Mul total Degree bind  le of le one 2e1c0c3eb6f8
-- statement:
--   The P2 M Global Theory Poly Entry Mul total Degree bind  le of le one 2e1c0c3eb6f8 construction uses the P2 M Global Theory Poly Entry Mul total Degree bind  le of le one 2e1c0c3eb6f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyEntriesConjLeftRightMul.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolyEntriesConjLeftRightMul.lean#L9-L22

import Mathlib
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.PolyEntryMul

theorem P2M_GlobalTheory_PolyEntryMul_totalDegree_bind__le_of_le_one_2e1c0c3eb6f8 {σ τ : Type*} (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (Q : MvPolynomial σ ℂ) :
    (bind₁ f Q).totalDegree ≤ Q.totalDegree := by sorry

alias «GlobalTheory».«PolyEntryMul».«totalDegree_bind₁_le_of_le_one» := P2M_GlobalTheory_PolyEntryMul_totalDegree_bind__le_of_le_one_2e1c0c3eb6f8

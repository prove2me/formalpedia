-- Prove2me | Theorems.hex_f8.hex_3a.Thm_GlobalTheory_exists_det_ne_zero_col_mem_of_span_eq_top
-- name    : GlobalTheory.exists_det_ne_zero_col_mem_of_span_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:20.653616+00:00
-- url     : https://prove2.me/theorems/f83ab512-7023-510e-acbc-a3a2e85ef85d
-- title:
--   Global Theory: exists det ne zero col mem of span eq top
-- statement:
--   The Global Theory construction uses the exists det ne zero col mem of span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalBasisAtPrimeOfIsLattice.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalBasisAtPrimeOfIsLattice.lean#L41-L61

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_d8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisAtPrimeOfIsLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.exists_det_ne_zero_col_mem_of_span_eq_top {E : Type} [Field E] {n : ℕ}
    {S : Set (Fin n → E)} (hS : Submodule.span E S = ⊤) :
    ∃ X : Matrix (Fin n) (Fin n) E, X.det ≠ 0 ∧ ∀ j, (fun i => X i j) ∈ S := by sorry

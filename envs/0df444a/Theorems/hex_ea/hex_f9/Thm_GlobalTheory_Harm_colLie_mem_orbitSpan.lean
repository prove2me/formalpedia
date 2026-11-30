-- Prove2me | Theorems.hex_ea.hex_f9.Thm_GlobalTheory_Harm_colLie_mem_orbitSpan
-- name    : GlobalTheory.Harm.colLie_mem_orbitSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:01:13.887713+00:00
-- url     : https://prove2.me/theorems/eaf9801a-39e7-5be2-b3ef-864b5916053b
-- title:
--   Harm: col Lie mem orbit Span
-- statement:
--   The Harm construction uses the col Lie mem orbit Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L334-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L334-L337

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}

theorem GlobalTheory.Harm.colLie_mem_orbitSpan {K : Type*} [Field K] [Infinite K] [Fintype T] {n : ℕ} (h : p + q ≤ n)
    (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) (t : T) (k l : Fin n) {w : Poly K T p q (Fin n)}
    (hw : w ∈ orbitSpan K h c c') : colLie K p q t k l w ∈ orbitSpan K h c c' := by sorry

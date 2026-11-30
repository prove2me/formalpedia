-- Prove2me | Theorems.hex_dc.hex_a1.Thm_GlobalTheory_Harm_derivation_mem_of_aeval_mem
-- name    : GlobalTheory.Harm.derivation_mem_of_aeval_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:02:18.893807+00:00
-- url     : https://prove2.me/theorems/dca13be5-38c3-41d6-9f10-29aee357378b
-- title:
--   Harm: derivation mem of aeval mem
-- statement:
--   The Harm construction uses the derivation mem of aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L47-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L47-L84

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
variable {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]

theorem GlobalTheory.Harm.derivation_mem_of_aeval_mem {σ : Type*} (W : Submodule K (MvPolynomial σ K))
    (D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (w : MvPolynomial σ K)
    (h : ∀ s : K, aeval (fun v => X v + s • D (X v)) w ∈ W) : D w ∈ W := by sorry

-- Prove2me | Theorems.hex_f0.hex_ac.Thm_GlobalTheory_Harm_colLie_mem_of_colAct_mem
-- name    : GlobalTheory.Harm.colLie_mem_of_colAct_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:45:27.756944+00:00
-- url     : https://prove2.me/theorems/f0ac87de-2ded-4be4-b20f-df48cd514350
-- title:
--   Harm: col Lie mem of col Act mem
-- statement:
--   The Harm construction uses the col Lie mem of col Act mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L314-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L314-L332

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

theorem GlobalTheory.Harm.colLie_mem_of_colAct_mem {K : Type*} [Field K] [Infinite K] [Fintype κ] [DecidableEq κ]
    (W : Submodule K (Poly K T p q κ))
    (hW : ∀ g : T → GL κ K, ∀ w ∈ W, colAct K T p q κ g w ∈ W)
    (t : T) (k l : κ) {w : Poly K T p q κ} (hw : w ∈ W) : colLie K p q t k l w ∈ W := by sorry

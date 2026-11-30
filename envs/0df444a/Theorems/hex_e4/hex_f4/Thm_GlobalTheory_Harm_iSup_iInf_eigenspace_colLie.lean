-- Prove2me | Theorems.hex_e4.hex_f4.Thm_GlobalTheory_Harm_iSup_iInf_eigenspace_colLie
-- name    : GlobalTheory.Harm.iSup_iInf_eigenspace_colLie
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:49:30.360589+00:00
-- url     : https://prove2.me/theorems/e4f41d23-f7e1-4082-8e9c-6e558303b60c
-- title:
--   Harm: i Sup i Inf eigenspace col Lie
-- statement:
--   The Harm construction uses the i Sup i Inf eigenspace col Lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L168-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean#L168-L174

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
variable (R T p q κ)

theorem GlobalTheory.Harm.iSup_iInf_eigenspace_colLie :
    ⨆ μ : T → κ → ℤ, (⨅ t, ⨅ k, Module.End.eigenspace (colLie R p q t k k) (μ t k : R)) = ⊤ := by sorry

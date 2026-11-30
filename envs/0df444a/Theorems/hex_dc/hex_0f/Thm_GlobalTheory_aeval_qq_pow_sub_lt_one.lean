-- Prove2me | Theorems.hex_dc.hex_0f.Thm_GlobalTheory_aeval_qq_pow_sub_lt_one
-- name    : GlobalTheory.aeval_qq_pow_sub_lt_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:13:21.1936+00:00
-- url     : https://prove2.me/theorems/dc0f638b-f15b-4f1b-82ee-2744d2a66015
-- title:
--   Global Theory: aeval qq pow sub lt one
-- statement:
--   The Global Theory construction uses the aeval qq pow sub lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrobeniusPowerReductionCongruence.lean#L8-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FrobeniusPowerReductionCongruence.lean#L8-L50

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusPowerReductionCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
open GlobalTheory

theorem GlobalTheory.aeval_qq_pow_sub_lt_one : ∀ (p : ℕ) [Fact p.Prime] (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ (v : Valuation Ωl ℝ≥0), (∀ x : Ωl, v x ≤ 1 ↔ IsInt p x) → v (p : Ωl) < 1 → ∀ (T : Tower p Ωl) (n : ℕ) (f : (O0 p)[X]), f.natDegree < p ^ n → v (aeval (T.qq n) f ^ (p ^ n) - algebraMap (O0 p) Ωl (∑ i ∈ Finset.range (p ^ n), f.coeff i ^ (p ^ n) * qO p ^ i)) < 1 := by sorry

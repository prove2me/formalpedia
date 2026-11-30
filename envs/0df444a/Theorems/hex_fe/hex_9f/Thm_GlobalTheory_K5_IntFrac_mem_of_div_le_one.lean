-- Prove2me | Theorems.hex_fe.hex_9f.Thm_GlobalTheory_K5_IntFrac_mem_of_div_le_one
-- name    : GlobalTheory.K5.IntFrac.mem_of_div_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:59:46.62055+00:00
-- url     : https://prove2.me/theorems/fe9f1096-97a2-4187-b60e-e73392d0e55b
-- title:
--   Int Frac: mem of div le one
-- statement:
--   The Int Frac construction uses the mem of div le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivMemSubalgebraOfValuationLeOneOfUniformizer.lean#L39-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivMemSubalgebraOfValuationLeOneOfUniformizer.lean#L39-L109

import Mathlib
import Definitions.hex_1e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivMemSubalgebraOfValuationLeOneOfUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.IntFrac
open Polynomial

theorem GlobalTheory.K5.IntFrac.mem_of_div_le_one : ∀ (O Ω : Type) [CommRing O] [Field Ω] [Algebra O Ω] (v : Valuation Ω NNReal), (∀ x : Ω, v x ≤ 1 ↔ IsIntegral O x) →
  ∀ (B : Subalgebra O Ω), (∀ x ∈ B, v x ≤ 1) → ∀ π ∈ B, π ≠ 0 → v π < 1 → (∀ x ∈ B, v x < 1 → x / π ∈ B) →
  ∀ a ∈ B, ∀ b ∈ B, v (a / b) ≤ 1 → a / b ∈ B := by sorry

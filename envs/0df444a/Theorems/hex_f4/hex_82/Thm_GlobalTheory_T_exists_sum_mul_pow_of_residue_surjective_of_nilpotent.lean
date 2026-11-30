-- Prove2me | Theorems.hex_f4.hex_82.Thm_GlobalTheory_T_exists_sum_mul_pow_of_residue_surjective_of_nilpotent
-- name    : GlobalTheory.T.exists_sum_mul_pow_of_residue_surjective_of_nilpotent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:02.48374+00:00
-- url     : https://prove2.me/theorems/f48269e4-3fa0-5905-923a-4f421a6b4f2c
-- title:
--   T: exists sum mul pow of residue surjective of nilpotent
-- statement:
--   The T construction uses the exists sum mul pow of residue surjective of nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanPowersOfUniformizerOfNilpotentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanPowersOfUniformizerOfNilpotentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanPowersOfUniformizerOfNilpotent
import Mathlib
import Definitions.hex_20.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanPowersOfUniformizerOfNilpotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_sum_mul_pow_of_residue_surjective_of_nilpotent : ∀ (C B : Type) [CommRing C] [CommRing B] (φ : C →+* B) (π : B) (L : C) (e m : ℕ), (∀ x : B, ∃ y : C, x - φ y ∈ Ideal.span {π}) → π ^ e ∈ Ideal.span {φ L} → φ L ^ m = 0 → ∀ x : B, ∃ c : Fin e → C, x = ∑ j, φ (c j) * π ^ (j : ℕ) := by sorry

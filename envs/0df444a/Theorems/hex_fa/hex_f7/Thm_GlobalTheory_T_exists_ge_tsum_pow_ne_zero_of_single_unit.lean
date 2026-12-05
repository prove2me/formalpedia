-- Prove2me | Theorems.hex_fa.hex_f7.Thm_GlobalTheory_T_exists_ge_tsum_pow_ne_zero_of_single_unit
-- name    : GlobalTheory.T.exists_ge_tsum_pow_ne_zero_of_single_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:30:10.465927+00:00
-- url     : https://prove2.me/theorems/faf7f01e-c1cc-521b-930d-a694d251531b
-- title:
--   T: exists ge tsum pow ne zero of single unit
-- statement:
--   The T construction uses the exists ge tsum pow ne zero of single unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeTsumPowNeZeroOfSingleUnitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeTsumPowNeZeroOfSingleUnitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_29.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeTsumPowNeZeroOfSingleUnit
import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeTsumPowNeZeroOfSingleUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ge_tsum_pow_ne_zero_of_single_unit : ∀ {ι : Type} (a : ι → ℂ) (i0 : ι) (k0 : ℕ), a i0 = 1 → (∀ i, ‖a i‖ ≤ 1) → (∀ i, i ≠ i0 → ‖a i‖ < 1) → Summable (fun i => ‖a i‖ ^ k0) → ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ ∑' i, a i ^ k ≠ 0 := by sorry

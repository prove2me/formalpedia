-- Prove2me | Theorems.hex_f4.hex_f2.Thm_GlobalTheory_T_exists_deltaPow_qExpansion_iff_laurentSeries
-- name    : GlobalTheory.T.exists_deltaPow_qExpansion_iff_laurentSeries
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:45.469023+00:00
-- url     : https://prove2.me/theorems/f4f27ed6-93f7-4873-895a-a998140e0342
-- title:
--   T: exists delta Pow q Expansion iff laurent Series
-- statement:
--   The T construction uses the exists delta Pow q Expansion iff laurent Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDeltaPowQExpansionIffLaurentSeriesStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDeltaPowQExpansionIffLaurentSeriesStatement.lean#L12-L13

import Mathlib
import Definitions.hex_95.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDeltaPowQExpansionIffLaurentSeries
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_56.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDeltaPowQExpansionIffLaurentSeriesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_deltaPow_qExpansion_iff_laurentSeries : ∀ (E : Subring ℂ) (M : ℕ) (φ : ℍ → ℂ), 0 < M → ((∃ w : ℕ, QAll (· ∈ E) M fun τ => DD τ ^ w * φ τ) ↔ ∃ (c : ℤ → ℂ) (n₀ : ℤ), (∀ n, c n ∈ E) ∧ (∀ n < n₀, c n = 0) ∧ ∀ τ : ℍ, HasSum (fun n : ℤ => c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * τ / M)) (φ τ)) := by sorry

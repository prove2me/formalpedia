-- Prove2me | Theorems.hex_f9.hex_04.Thm_GlobalTheory_T_matrix_family_critical_rows
-- name    : GlobalTheory.T.matrix_family_critical_rows
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:35:15.657146+00:00
-- url     : https://prove2.me/theorems/f904c8bb-cd9d-48cc-b975-fe581348641f
-- title:
--   T: matrix family critical rows
-- statement:
--   The T construction uses the matrix family critical rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MatrixFamilyCriticalRowsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MatrixFamilyCriticalRowsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_68.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixFamilyCriticalRows
import Mathlib
import Definitions.hex_43.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixFamilyCriticalRowsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matrix_family_critical_rows : ∀ (p q : ℕ) (ι : Type) [Countable ι] (r : ℝ) (_ : 0 < r) (z₀ w : Matrix (Fin p) (Fin q) ℂ) (M : ι → ℂ → Matrix (Fin p) (Fin p ⊕ Fin q) ℂ), (∀ i a b, DifferentiableOn ℂ (fun t => M i t a b) (Metric.ball 0 r)) → (∀ i a b, deriv (fun t => M i t a b) 0 = 0) → (∀ t ∈ Metric.ball (0 : ℂ) r, ∃ i, M i t * Matrix.fromRows (z₀ + t • w) (1 : Matrix (Fin q) (Fin q) ℂ) = 0) → (∀ i, ∃ R : Matrix (Fin p ⊕ Fin q) (Fin p) ℂ, M i 0 * R = 1) → w = 0 := by sorry

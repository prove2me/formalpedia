-- Prove2me | Theorems.hex_fe.hex_7d.Thm_GlobalTheory_T_ncard_unitCells_dirichletLZeros_near_one_le
-- name    : GlobalTheory.T.ncard_unitCells_dirichletLZeros_near_one_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:59.035002+00:00
-- url     : https://prove2.me/theorems/fe7d8734-8a51-51d6-b272-18148ac86cbd
-- title:
--   T: ncard unit Cells dirichlet LZeros near one le
-- statement:
--   The T construction uses the ncard unit Cells dirichlet LZeros near one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NcardUnitCellsDirichletLZerosNearOneLeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NcardUnitCellsDirichletLZerosNearOneLeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardUnitCellsDirichletLZerosNearOneLe
import Mathlib
import Definitions.hex_06.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardUnitCellsDirichletLZerosNearOneLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ncard_unitCells_dirichletLZeros_near_one_le : ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 3 ≤ Q → ∀ T : Finset (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ), (∀ p ∈ T, ((p.1 + 1 : ℕ) : ℝ) ≤ Q ∧ p.2.1.IsPrimitive ∧ LFunction p.2.1 p.2.2 = 0 ∧ 1 - 1 / 400 ≤ p.2.2.re ∧ |p.2.2.im| ≤ Q) → ((((fun p : (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ) => (⟨p.1, p.2.1, ⌊p.2.2.im⌋⟩ : Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℤ)) '' (T : Set (Σ N : ℕ, DirichletCharacter ℂ (N + 1) × ℂ))).ncard : ℕ) : ℝ) ≤ C * Q ^ ((1 : ℝ) / 8) := by sorry

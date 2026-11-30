-- Prove2me | Theorems.hex_ea.hex_d2.Thm_GlobalTheory_exists_matrix_no_invariant_subspace
-- name    : GlobalTheory.exists_matrix_no_invariant_subspace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:25:54.983422+00:00
-- url     : https://prove2.me/theorems/ead2e938-8888-4b04-8f1f-a9821244a2ee
-- title:
--   Global Theory: exists matrix no invariant subspace
-- statement:
--   The Global Theory construction uses the exists matrix no invariant subspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsMatrixNoInvariantSubspaceFiniteField.lean#L7-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsMatrixNoInvariantSubspaceFiniteField.lean#L7-L55

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_b0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixNoInvariantSubspaceFiniteField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
open GlobalTheory

theorem GlobalTheory.exists_matrix_no_invariant_subspace :
    ∀ (κ : Type) [Field κ] [Finite κ] (a : ℕ), 1 ≤ a → ∃ B : Matrix (Fin a) (Fin a) κ,
      ∀ W : Submodule κ (Fin a → κ), (∀ v ∈ W, B.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤ := by sorry

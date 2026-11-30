-- Prove2me | Theorems.hex_e5.hex_9a.Thm_GlobalTheory_T_exists_matrix_no_invariant_subspace_finite_field
-- name    : GlobalTheory.T.exists_matrix_no_invariant_subspace_finite_field
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:19:36.886841+00:00
-- url     : https://prove2.me/theorems/e59a5799-1ae6-5de1-a221-00eb2f340fe5
-- title:
--   T: exists matrix no invariant subspace finite field
-- statement:
--   The T construction uses the exists matrix no invariant subspace finite field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsMatrixNoInvariantSubspaceFiniteFieldStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsMatrixNoInvariantSubspaceFiniteFieldStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixNoInvariantSubspaceFiniteField
import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_c2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixNoInvariantSubspaceFiniteFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_matrix_no_invariant_subspace_finite_field : ∀ (κ : Type) [Field κ] [Finite κ] (a : ℕ), 1 ≤ a → ∃ B : Matrix (Fin a) (Fin a) κ, ∀ W : Submodule κ (Fin a → κ), (∀ v ∈ W, B.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤ := by sorry

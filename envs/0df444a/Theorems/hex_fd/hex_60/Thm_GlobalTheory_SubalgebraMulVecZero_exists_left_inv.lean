-- Prove2me | Theorems.hex_fd.hex_60.Thm_GlobalTheory_SubalgebraMulVecZero_exists_left_inv
-- name    : GlobalTheory.SubalgebraMulVecZero.exists_left_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:02:34.416469+00:00
-- url     : https://prove2.me/theorems/fd60ba00-9e23-4ea3-b999-97812c854d0c
-- title:
--   Subalgebra Mul Vec Zero: exists left inv
-- statement:
--   The Subalgebra Mul Vec Zero construction uses the exists left inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MulVecEqZeroOfSubalgebra.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MulVecEqZeroOfSubalgebra.lean#L31-L41

import Mathlib
import Definitions.hex_34.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulVecEqZeroOfSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SubalgebraMulVecZero

theorem GlobalTheory.SubalgebraMulVecZero.exists_left_inv {K : Type} [Field K] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix κ ι K) (hA : ∀ v : ι → K, A.mulVec v = 0 → v = 0) :
    ∃ N : Matrix ι κ K, N * A = 1 := by sorry

-- Prove2me | Theorems.hex_e2.hex_8e.Thm_PermanentRollout_permanent_rollout_homogeneous_linear_slice_ideal_snoc
-- name    : PermanentRollout.permanent_rollout_homogeneous_linear_slice_ideal_snoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:34.673665+00:00
-- url     : https://prove2.me/theorems/e28e97e6-2723-47ed-845c-b493d372fc20
-- title:
--   PermanentRollout.permanent_rollout_homogeneous_linear_slice_ideal_snoc
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open Set Filter Module
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

theorem PermanentRollout.permanent_rollout_homogeneous_linear_slice_ideal_snoc
    {m n : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ))
    (c : Fin n → Fin m → ℂ) (x : Fin m → ℂ) :
    permanentRolloutHomogeneousLinearSliceIdeal I (Fin.snoc c x) =
      permanentRolloutHomogeneousLinearSliceIdeal I c ⊔
        Ideal.span
          ({permanentRolloutLinearCoordinateCombination m x} :
            Set (MvPolynomial (Fin m) ℂ)) := by sorry

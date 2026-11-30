-- Prove2me | Theorems.hex_e8.hex_2a.Thm_PermanentRollout_homogeneousIdeal_le_idealOfVars_of_ne_top
-- name    : PermanentRollout.homogeneousIdeal_le_idealOfVars_of_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:34.673665+00:00
-- url     : https://prove2.me/theorems/e82a7475-447e-4c85-8ac4-073cf84d1be3
-- title:
--   PermanentRollout.homogeneousIdeal_le_idealOfVars_of_ne_top
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra

theorem PermanentRollout.homogeneousIdeal_le_idealOfVars_of_ne_top
    {t : ℕ} (I : Ideal (MvPolynomial (Fin t) ℂ))
    (hI : I.IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin t) ℂ))
    (hproper : I ≠ ⊤) :
    I ≤ MvPolynomial.idealOfVars (Fin t) ℂ := by sorry

-- Prove2me | Theorems.hex_f4.hex_1a.Thm_ExteriorAlgebra_finrank_eq_two_pow
-- name    : ExteriorAlgebra.finrank_eq_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:16:53.183168+00:00
-- url     : https://prove2.me/theorems/f41af1f5-0976-5bd4-bd85-4b11ce8a2a9f
-- title:
--   Exterior Algebra: finrank eq two pow
-- statement:
--   The exterior algebra of a finite-dimensional vector space has dimension `2 ^ dim M`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L79-L88
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L79-L88

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open ExteriorAlgebra
open Classical
universe uK uM
variable {K : Type uK} [Field K]
variable {M : Type uM} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

theorem ExteriorAlgebra.finrank_eq_two_pow :
    Module.finrank K (ExteriorAlgebra K M) = 2 ^ Module.finrank K M := by sorry

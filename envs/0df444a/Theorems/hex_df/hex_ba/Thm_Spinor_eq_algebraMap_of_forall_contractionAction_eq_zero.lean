-- Prove2me | Theorems.hex_df.hex_ba.Thm_Spinor_eq_algebraMap_of_forall_contractionAction_eq_zero
-- name    : Spinor.eq_algebraMap_of_forall_contractionAction_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:49.771865+00:00
-- url     : https://prove2.me/theorems/dfbaa748-b8fb-5353-a429-949059812cad
-- title:
--   Spinor: eq algebra Map of forall contraction Action eq zero
-- statement:
--   The Spinor construction uses the eq algebra Map of forall contraction Action eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1225-L1233
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1225-L1233

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {I : Type*} [LinearOrder I]

theorem Spinor.eq_algebraMap_of_forall_contractionAction_eq_zero
    {W : Submodule K V} [FiniteDimensional K W]
    {x : IsotropicExteriorModel (K := K) W}
    (hx : ∀ d : Module.Dual K W, contractionAction (K := K) W d x = 0) :
    ∃ c : K, x = algebraMap K _ c := by sorry

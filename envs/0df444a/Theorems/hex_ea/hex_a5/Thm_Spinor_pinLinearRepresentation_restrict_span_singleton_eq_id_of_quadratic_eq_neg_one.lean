-- Prove2me | Theorems.hex_ea.hex_a5.Thm_Spinor_pinLinearRepresentation_restrict_span_singleton_eq_id_of_quadratic_eq_neg_one
-- name    : Spinor.pinLinearRepresentation_restrict_span_singleton_eq_id_of_quadratic_eq_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:01:52.605617+00:00
-- url     : https://prove2.me/theorems/eaa5ac8d-3fed-5851-b27d-f23393cf93e1
-- title:
--   Spinor: pin Linear Representation restrict span singleton eq id of quadratic eq neg one
-- statement:
--   On the line spanned by a norm-`-1` vector, its ambient pin action is the identity.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1181-L1197
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L1181-L1197

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.pinLinearRepresentation_restrict_span_singleton_eq_id_of_quadratic_eq_neg_one
    (a : M) (hq : Q a = -1) :
    ((((pinLinearRepresentation (Q := Q)
        ⟨CliffordAlgebra.ι Q a, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a hq⟩) :
          M ≃ₗ[R] M) : M →ₗ[R] M).restrict
      (pinLinearRepresentation_span_singleton_le_comap_of_quadratic_eq_neg_one (Q := Q) a hq)) =
      LinearMap.id := by sorry

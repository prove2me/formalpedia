-- Prove2me | Theorems.hex_eb.hex_b1.Thm_Spinor_HyperbolicPresentation_positiveChiralSpinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
-- name    : Spinor.HyperbolicPresentation.positiveChiralSpinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:29.766821+00:00
-- url     : https://prove2.me/theorems/ebb1cf32-48cf-5d85-99cd-c6bd0e7496a1
-- title:
--   Hyperbolic Presentation: positive Chiral Spin Representation not factor through isometry of exists quadratic eq neg one
-- statement:
--   If the quadratic form represents `-1`, then in positive hyperbolic rank the positive half-spin
--   representation does not factor through the ambient isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1002-L1020
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L1002-L1020

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]

theorem Spinor.HyperbolicPresentation.positiveChiralSpinRepresentation_not_factor_through_isometry_of_exists_quadratic_eq_neg_one
    (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W)
    (hQ : ∃ v : V, Q v = -1) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K P.positiveChiralSpinorModule,
        P.positiveChiralSpinRepresentation = ρ.comp (spinIsometryRepresentation (Q := Q)) := by sorry

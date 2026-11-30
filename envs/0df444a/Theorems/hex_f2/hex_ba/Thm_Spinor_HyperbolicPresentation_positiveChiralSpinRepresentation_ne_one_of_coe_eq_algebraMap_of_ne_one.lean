-- Prove2me | Theorems.hex_f2.hex_ba.Thm_Spinor_HyperbolicPresentation_positiveChiralSpinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
-- name    : Spinor.HyperbolicPresentation.positiveChiralSpinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:31:14.299129+00:00
-- url     : https://prove2.me/theorems/f2ba92c6-9b21-5bf1-9020-d16b7900c0ee
-- title:
--   Hyperbolic Presentation: positive Chiral Spin Representation ne one of coe eq algebra Map of ne one
-- statement:
--   In positive hyperbolic rank, a nontrivial scalar spin element acts nontrivially on the
--   positive-chiral half.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L902-L915
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L902-L915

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

theorem Spinor.HyperbolicPresentation.positiveChiralSpinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
    (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W)
    (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    P.positiveChiralSpinRepresentation x ≠ 1 := by sorry

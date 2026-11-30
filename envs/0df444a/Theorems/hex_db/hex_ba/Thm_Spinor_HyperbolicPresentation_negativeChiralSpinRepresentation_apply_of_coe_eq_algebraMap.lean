-- Prove2me | Theorems.hex_db.hex_ba.Thm_Spinor_HyperbolicPresentation_negativeChiralSpinRepresentation_apply_of_coe_eq_algebraMap
-- name    : Spinor.HyperbolicPresentation.negativeChiralSpinRepresentation_apply_of_coe_eq_algebraMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:16.293655+00:00
-- url     : https://prove2.me/theorems/dbba928e-c684-52fe-a382-2182c65db423
-- title:
--   Hyperbolic Presentation: negative Chiral Spin Representation apply of coe eq algebra Map
-- statement:
--   Pointwise form of scalar action on the negative-chiral half.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L891-L898
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L891-L898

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
omit [FiniteDimensional K V]

theorem Spinor.HyperbolicPresentation.negativeChiralSpinRepresentation_apply_of_coe_eq_algebraMap
    (P : HyperbolicPresentation Q) (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r)
    (v : P.negativeChiralSpinorModule) :
    P.negativeChiralSpinRepresentation x v = r • v := by sorry

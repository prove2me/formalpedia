-- Prove2me | Theorems.hex_e2.hex_25.Thm_Spinor_HyperbolicPresentation_negativeChiralCliffordModule_isSimple
-- name    : Spinor.HyperbolicPresentation.negativeChiralCliffordModule_isSimple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:30:51.538068+00:00
-- url     : https://prove2.me/theorems/e2258067-bc1c-5e05-99aa-fe90271e7c1b
-- title:
--   Hyperbolic Presentation: negative Chiral Clifford Module is Simple
-- statement:
--   For positive split rank, the negative-chiral half of the presented chosen model is simple under
--   the even Clifford action.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L785-L793
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L785-L793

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

theorem Spinor.HyperbolicPresentation.negativeChiralCliffordModule_isSimple (P : HyperbolicPresentation Q)
    (hW : 0 < Module.finrank K P.W) :
    letI := P.negativeChiralCliffordModule
    IsSimpleModule (CliffordAlgebra.even Q) P.negativeChiralSpinorModule := by sorry

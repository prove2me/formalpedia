-- Prove2me | Theorems.hex_fc.hex_14.Thm_Spinor_HyperbolicPresentation_isotropicSubmodule_isTotallyIsotropic
-- name    : Spinor.HyperbolicPresentation.isotropicSubmodule_isTotallyIsotropic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:01.548135+00:00
-- url     : https://prove2.me/theorems/fc143e00-9702-5b96-b970-6cee9e1d5a1e
-- title:
--   Hyperbolic Presentation: isotropic Submodule is Totally Isotropic
-- statement:
--   The transported split factor is totally isotropic.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L148-L150
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L148-L150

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

theorem Spinor.HyperbolicPresentation.isotropicSubmodule_isTotallyIsotropic (P : HyperbolicPresentation Q) :
    Q.IsTotallyIsotropic (P.isotropicSubmodule) := by sorry

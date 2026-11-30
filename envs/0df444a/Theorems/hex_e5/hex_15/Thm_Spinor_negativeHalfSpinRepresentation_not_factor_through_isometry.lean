-- Prove2me | Theorems.hex_e5.hex_15.Thm_Spinor_negativeHalfSpinRepresentation_not_factor_through_isometry
-- name    : Spinor.negativeHalfSpinRepresentation_not_factor_through_isometry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:34:53.169589+00:00
-- url     : https://prove2.me/theorems/e515170c-1d9a-533c-a23b-dc5ee32ff06a
-- title:
--   Spinor: negative Half Spin Representation not factor through isometry
-- statement:
--   In positive split rank, the canonical negative half-spin representation does not factor through
--   the ambient isometry representation.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2393-L2404
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2393-L2404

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
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]

theorem Spinor.negativeHalfSpinRepresentation_not_factor_through_isometry (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (hW : 0 < Q.wittIndex) :
    ¬ ∃ ρ : Q.IsometryEquiv Q →* Module.End K (negativeHalfSpinorModule (K := K) Q),
        negativeHalfSpinRepresentation (K := K) Q hQ hsplit =
          ρ.comp (spinIsometryRepresentation (Q := Q)) := by sorry

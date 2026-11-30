-- Prove2me | Theorems.hex_f3.hex_b7.Thm_Spinor_splitSpinorRepresentation_mem_positiveHalfSpinor
-- name    : Spinor.splitSpinorRepresentation_mem_positiveHalfSpinor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:14.928402+00:00
-- url     : https://prove2.me/theorems/f3b7af14-a45f-55de-a3e7-ace37ce4a5f5
-- title:
--   Spinor: split Spinor Representation mem positive Half Spinor
-- statement:
--   The split-rank spin action preserves the canonical positive half-spin module.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2561-L2567
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean#L2561-L2567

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

theorem Spinor.splitSpinorRepresentation_mem_positiveHalfSpinor (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    {g : spinGroup Q} {x : splitSpinorModule (K := K) Q}
    (hx : x ∈ positiveHalfSpinorModule (K := K) Q) :
    splitSpinorRepresentation (K := K) Q hQ hsplit g x ∈ positiveHalfSpinorModule (K := K) Q := by sorry

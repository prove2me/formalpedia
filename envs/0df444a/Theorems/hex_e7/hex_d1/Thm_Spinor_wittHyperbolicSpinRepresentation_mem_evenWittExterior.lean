-- Prove2me | Theorems.hex_e7.hex_d1.Thm_Spinor_wittHyperbolicSpinRepresentation_mem_evenWittExterior
-- name    : Spinor.wittHyperbolicSpinRepresentation_mem_evenWittExterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:24:07.19174+00:00
-- url     : https://prove2.me/theorems/e7d1e289-7a16-59b8-907c-0667a132fe6a
-- title:
--   Spinor: witt Hyperbolic Spin Representation mem even Witt Exterior
-- statement:
--   The transported hyperbolic spin action preserves the even half of the canonical Witt model.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2531-L2536
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2531-L2536

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]

theorem Spinor.wittHyperbolicSpinRepresentation_mem_evenWittExterior (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    {g : spinGroup Q}
    {x : WittExteriorModel (K := K) Q} (hx : x ∈ evenWittExterior (K := K) Q) :
    wittHyperbolicSpinRepresentation (K := K) Q e g x ∈ evenWittExterior (K := K) Q := by sorry

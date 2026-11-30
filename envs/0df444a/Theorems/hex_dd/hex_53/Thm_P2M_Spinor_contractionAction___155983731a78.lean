-- Prove2me | Theorems.hex_dd.hex_53.Thm_P2M_Spinor_contractionAction___155983731a78
-- name    : P2M_Spinor_contractionAction___155983731a78
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:37.561302+00:00
-- url     : https://prove2.me/theorems/dd535888-2979-5943-8814-58abe4949dce
-- title:
--   P2 M Spinor contraction Action   155983731a78: P2 M Spinor contraction Action   155983731a78
-- statement:
--   The P2 M Spinor contraction Action   155983731a78 construction uses the P2 M Spinor contraction Action   155983731a78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L528-L531
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L528-L531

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

theorem P2M_Spinor_contractionAction___155983731a78 (W : Submodule K V) (d : Module.Dual K W) (w : W) :
    contractionAction (K := K) W d (ExteriorAlgebra.ι K w) = algebraMap K _ (d w) := by sorry

alias «Spinor».«contractionAction_ι» := P2M_Spinor_contractionAction___155983731a78

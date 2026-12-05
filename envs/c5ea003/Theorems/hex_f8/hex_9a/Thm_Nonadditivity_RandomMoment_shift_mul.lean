-- Prove2me | Theorems.hex_f8.hex_9a.Thm_Nonadditivity_RandomMoment_shift_mul
-- name    : Nonadditivity.RandomMoment.shift_mul
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:22:40.647086+00:00
-- url     : https://prove2.me/theorems/f89a2bca-250f-5a39-83f2-151396844ef0
-- title:
--   The projective multiplication law in the ordinary matrix algebra
-- statement:
--   The projective multiplication law in the ordinary matrix algebra.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/RandomMoment.lean#L56-L70

import Definitions.hex_1b.hex_12.Def_CapacityGap_RandomMoment
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Moments of the finite twisted regular representation

The matrix of a shift by `v` carries phase `e_p(J(v,b))` on basis vector `b`.
Its multiplication law gives the ordered phase used in the averaged word count.
-/


open Nonadditivity
open Nonadditivity.RandomMoment
open RandomForm
open scoped BigOperators
variable {p m : ℕ}










variable [NeZero p]

theorem Nonadditivity.RandomMoment.shift_mul (J : Nonadditivity.RandomMoment.Form p m) (v w : Nonadditivity.RandomMoment.V p m) :
    shift J v * shift J w = ZMod.stdAddChar (alternating J v w) • shift J (v + w) := by sorry

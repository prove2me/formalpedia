-- Prove2me | solution 1 for Nonadditivity.RandomMoment.shift_mul
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:49.020392+00:00
-- url     : https://prove2.me/submissions/b525dd10-11df-4e3f-8ef7-4bd5dd0817e7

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

noncomputable section
namespace Nonadditivity.RandomMoment
open RandomForm
open scoped BigOperators
variable {p m : ℕ}




private theorem alternating_add_right (J : Nonadditivity.RandomMoment.Form p m) (x y z : Nonadditivity.RandomMoment.V p m) :
    alternating J x (y + z) = alternating J x y + alternating J x z := by
  unfold alternating
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  ring

private theorem alternating_add_left (J : Nonadditivity.RandomMoment.Form p m) (x y z : Nonadditivity.RandomMoment.V p m) :
    alternating J (x + y) z = alternating J x z + alternating J y z := by
  unfold alternating
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  ring



variable [NeZero p]

















section Representation
variable {d : Type*} [Fintype d] [DecidableEq d]









end Representation



















open scoped Matrix.Norms.L2Operator





section Physical
variable {p m : ℕ} [Fact p.Prime]
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]









end Physical

end Nonadditivity.RandomMoment

end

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

theorem solution (J : Nonadditivity.RandomMoment.Form p m) (v w : Nonadditivity.RandomMoment.V p m) :
    shift J v * shift J w = ZMod.stdAddChar (alternating J v w) • shift J (v + w) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (w + b)]
  · change (if a = v + (w + b) then _ else _) * (if w+b = w+b then _ else _) = _
    simp only [ite_true, Matrix.smul_apply, smul_eq_mul, shift, Matrix.of_apply]
    rw [add_assoc]
    split_ifs with h
    · rw [alternating_add_left, alternating_add_right, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    · simp
  · intro j _ hj
    simp [shift, hj]
  · simp

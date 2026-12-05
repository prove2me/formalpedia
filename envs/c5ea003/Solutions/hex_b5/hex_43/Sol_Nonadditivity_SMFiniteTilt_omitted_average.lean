-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.omitted_average
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:17.684026+00:00
-- url     : https://prove2.me/submissions/f2704e42-eb92-4c0a-9caa-16a46e08904c

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Passing from the original-mask slope and collision bounds to the finite
rejection estimate for the single-coordinate test on its normalized law. -/

open Nonadditivity
open Nonadditivity.SMFiniteTilt
open SMFiniteBin Entropy Affinity SMBinWidth PhysicalSprinkling MaskDerivative Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

theorem solution {m : ℕ} (l : ℝ) (r : (Fin m → Bool) → ℕ)
    (e : ∀ T, Fin (r T) ≃ {i : Fin m // i ∉ Collision.trueSites T})
    (f : ((Fin m → Bool) × Fin m) → ℝ) :
    (∑ j, omittedWeight l j * f j) =
      ((∑ T, Tilt.maskMass l T * ∑ j, f (T, ((e T) j).val))/(m:ℝ))/(1-l) := by
  classical
  have each (T : Fin m → Bool) (i : Fin m) : omittedWeight l (T,i)*f (T,i) =
      Tilt.maskMass l T * (if i ∈ Collision.trueSites T then 0 else f (T,i)) / ((m:ℝ)*(1-l)) := by
    cases h : T i <;> simp [omittedWeight,Collision.trueSites,h,div_mul_eq_mul_div]
  have count (T : Fin m → Bool) : (∑ i, if i ∈ Collision.trueSites T then 0 else f (T,i)) =
      ∑ j, f (T,((e T) j).val) := by
    calc
      _ = ∑ i : {i : Fin m // i ∉ Collision.trueSites T}, f (T,i.val) := by
        calc
          _ = ∑ i ∈ univ.filter (fun i => i ∉ Collision.trueSites T), f (T,i) := by
            rw [Finset.sum_filter]; simp only [ite_not]
          _ = _ := Finset.sum_subtype _ (fun _ => by simp) _
      _ = _ := ((e T).sum_comp (fun i => f (T,i.val))).symm
  rw [Fintype.sum_prod_type]
  simp_rw [each]
  simp only [←Finset.sum_div, ←Finset.mul_sum, count, div_div]

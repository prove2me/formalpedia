-- Prove2me | solution 1 for Nonadditivity.QueryLaw.sum
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:22:12.664822+00:00
-- url     : https://prove2.me/submissions/48a41a75-a379-47cd-a273-a9ac428304e8

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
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
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Joint Bernoulli law of the two masks and a uniformly sampled eligible row. -/

open Nonadditivity
open Nonadditivity.QueryLaw
open Finset PhysicalSprinkling SprinkledMask MaskDerivative QueryAccounting Entropy
open scoped MatrixOrder Matrix ComplexOrder
variable {m p : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mask" => Fin m → Bool

theorem solution (C : Mask → Finset (Fin m)) (l t : ℝ) (f : Mask → Mask → Fin m → ℝ) :
    (∑ a : Row C,weight C l t a*f a.1 a.2.1 a.2.2.val) = average C l t f/(m:ℝ) := by
  have row (b c : Mask) : (∑ i : {i : Fin m // joinMask (bits (C b)) c i=false},f b c i.val) =
      ∑ i, if joinMask (bits (C b)) c i then 0 else f b c i := by
    rw [←Finset.sum_subtype (univ.filter (fun i => joinMask (bits (C b)) c i=false)) (by simp) (f b c),sum_filter]
    apply sum_congr rfl
    intro i _
    cases joinMask (bits (C b)) c i <;> simp
  simp only [Fintype.sum_sigma,weight,average,mean,Finset.sum_div,Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  have h := row b c
  let u := ∏ i,bit l (b i)
  let v := ∏ i,bit t (c i)
  change (∑ i : {i : Fin m // joinMask (bits (C b)) c i=false},u*v/(m:ℝ)*f b c i.val) = _
  rw [← Finset.mul_sum,h,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only [u,v]
  ring

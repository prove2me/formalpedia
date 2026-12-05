-- Prove2me | solution 1 for Nonadditivity.Collision.exterior_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:11:44.917091+00:00
-- url     : https://prove2.me/submissions/6cea535a-96e7-435d-87e7-7bc09ecc8f34

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_fb.hex_da.Def_CapacityGap_CollisionAffinity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-! The physical sandwiched collision trace in the conditional entropy bound. -/

open Nonadditivity
open Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

theorem solution {m r : ℕ} (S : Finset (Fin m)) (e : Fin r ≃ {i : Fin m // i ∉ S})
    (s : ℝ) (f : (Fin r → Bool) → ℝ) :
    (∑ b : Fin m → Bool, Tilt.maskMass s b * f (fun j => b (e j).val)) =
      ∑ x : Fin r → Bool, Tilt.maskMass s x*f x := by
  classical
  let split := (Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ S) (fun _ => Bool)).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr e.symm (Equiv.refl Bool)))
  let b (a : S → Bool) (x : Fin r → Bool) := split.symm (a,x)
  have hin (a : S → Bool) (x : Fin r → Bool) (i : S) : b a x i = a i := by
    simp [b,split,Equiv.piEquivPiSubtypeProd,i.property]
  have hout (a : S → Bool) (x : Fin r → Bool) (j : Fin r) : b a x (e j).val = x j := by
    simp [b,split,Equiv.piEquivPiSubtypeProd,(e j).property]
  let g (v : Bool) := if v then s else 1-s
  have inside (a : S → Bool) (x : Fin r → Bool) : Tilt.maskMass s (b a x) =
        (∏ i : S, g (a i))*Tilt.maskMass s x := by
    change (∏ i, g (b a x i)) = (∏ i : S, g (a i)) * ∏ j, g (x j)
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin m => i ∈ S)]
    simp_rw [hin]
    rw [←e.prod_comp (fun k => g (b a x k.val))]
    simp only [hout]
    rw [Subsingleton.elim (Subtype.fintype (fun i : Fin m => i ∈ S)) (Finset.Subtype.fintype S)]
  have m1 : (∑ a : S → Bool, ∏ i, g (a i)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : S) (v : Bool) => g v)]
    simp [g]
  rw [←split.symm.sum_comp (fun y => Tilt.maskMass s y*f (fun j => y (e j).val)),Fintype.sum_prod_type]
  change (∑ a : S → Bool, ∑ x : Fin r → Bool, Tilt.maskMass s (b a x)*f (fun j => b a x (e j).val)) = _
  simp_rw [inside,hout,mul_assoc,← Finset.mul_sum,← Finset.sum_mul,m1,one_mul]

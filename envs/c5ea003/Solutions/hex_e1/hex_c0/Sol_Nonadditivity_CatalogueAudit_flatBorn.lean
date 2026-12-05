-- Prove2me | solution 1 for Nonadditivity.CatalogueAudit.flatBorn
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:17:00.059552+00:00
-- url     : https://prove2.me/submissions/b6b060a3-9e4d-469b-975b-2134c7992114

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_30.hex_f0.Def_CapacityGap_OneShotReadout
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic

noncomputable section
namespace Nonadditivity.CatalogueAudit
open Entropy Channels Finset Dilation
open scoped Matrix Classical
set_option maxHeartbeats 600000

private theorem born_entries {d G F : Type*} [Fintype d] [Nonempty d] [DecidableEq d]
    [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
    (W : G → Matrix d d ℂ)
    (orth : ∀ a b, ((W a)ᴴ*W b).trace = if a=b then (Fintype.card d:ℂ) else 0)
    (e : (d×d) ≃ G) (ρ : DensityMatrix (F×G)) (s : F) (a : G) :
    basisProbability (BellDecode.basis W orth e) ρ (s,a) =
      (∑ i : d×d, ∑ j : d×d, star (BellColumns.amplitude W a i) *
        ρ.matrix (s,e i) (s,e j) * BellColumns.amplitude W a j).re := by
  let D : Matrix (F×G) (F×G) ℂ := (BellDecode.basis (F:=F) W orth e : unitary _)
  have entry (f : F) (y : G) :
      D (f,y) (s,a) = if f=s then BellColumns.amplitude W a (e.symm y) else 0 := by
    change (1 : Matrix F F ℂ) f s * BellColumns.amplitude W a (e.symm y) = _
    by_cases h : f=s <;> simp [Matrix.one_apply, h]
  have col (t : F×G → ℂ) :
      ∑ u, t u * D u (s,a) = ∑ v : G, t (s,v) * BellColumns.amplitude W a (e.symm v) := by
    rw [Fintype.sum_prod_type, sum_eq_single s]
    · simp [entry]
    · intro f _ hf; simp [entry, hf]
    · simp
  have row (t : F×G → ℂ) :
      ∑ u, star (D u (s,a)) * t u = ∑ v : G, star (BellColumns.amplitude W a (e.symm v)) * t (s,v) := by
    rw [Fintype.sum_prod_type, sum_eq_single s]
    · simp [entry]
    · intro f _ hf; simp [entry, hf]
    · simp
  change ((Dᴴ * ρ.matrix * D) (s,a) (s,a)).re = _
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [row]
  simp_rw [col, mul_sum, ← mul_assoc]
  congr 1
  refine Fintype.sum_equiv e.symm _ _ (fun i => ?_)
  refine Fintype.sum_equiv e.symm _ _ (fun j => ?_)
  simp





end Nonadditivity.CatalogueAudit

end

open Nonadditivity
open Nonadditivity.CatalogueAudit
open Entropy Channels Finset Dilation
open scoped Matrix Classical
set_option maxHeartbeats 600000

theorem solution {A B d G : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype d] [Nonempty d] [DecidableEq d]
    [Fintype G] [DecidableEq G]
    (W : G → Matrix d d ℂ)
    (orth : ∀ a b, ((W a)ᴴ*W b).trace = if a=b then (Fintype.card d:ℂ) else 0)
    (e : (d×d) ≃ G) (ρ : DensityMatrix ((A×d)×(B×d))) (o : (A×B)×G) :
    let π := (Equiv.prodProdProdComm A d B d).trans ((Equiv.refl (A×B)).prodCongr e)
    basisProbability (BellDecode.basis W orth e) (ρ.reindex π) o =
      (∑ i : d×d, ∑ j : d×d, star (BellColumns.amplitude W o.2 i) *
        ρ.matrix ((o.1.1,i.1),(o.1.2,i.2)) ((o.1.1,j.1),(o.1.2,j.2)) *
        BellColumns.amplitude W o.2 j).re := by
  intro π
  rw [born_entries W orth e (ρ.reindex π) o.1 o.2]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change star _ * ρ.matrix (π.symm (o.1,e i)) (π.symm (o.1,e j)) * _ = _
  have undo (u : d×d) : π.symm (o.1,e u) = ((o.1.1,u.1),(o.1.2,u.2)) := by
    change ((o.1.1,(e.symm (e u)).1),(o.1.2,(e.symm (e u)).2)) = _
    rw [e.symm_apply_apply]
  rw [undo,undo]

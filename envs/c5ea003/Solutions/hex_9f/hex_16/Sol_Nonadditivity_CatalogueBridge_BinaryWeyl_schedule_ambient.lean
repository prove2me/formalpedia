-- Prove2me | solution 1 for Nonadditivity.CatalogueBridge.BinaryWeyl.schedule_ambient
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:20:40.432782+00:00
-- url     : https://prove2.me/submissions/0af02f9f-090d-4703-847f-f9ecba503724

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_e9.hex_5e.Def_ScheduleAmbient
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
import Mathlib.LinearAlgebra.Trace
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
namespace Nonadditivity.CatalogueBridge
open DeterministicCatalogue Matrix Finset
open scoped Classical Matrix

private theorem diagonal_eval {R I T : Type*} [CommRing R] [Fintype I] [Fintype T]
    [DecidableEq I] [DecidableEq T] (M : T → Matrix I I R) (x y : I × T → R) :
    (blockDiagonal M).toBilin' x y =
    ∑ t, (M t).toBilin' (fun i => x (i,t)) (fun i => y (i,t)) := by
  simp only [Matrix.toBilin'_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply',
    mul_ite, ite_mul, mul_zero, zero_mul]
  simp only [Finset.sum_ite_eq, mem_univ, if_true]
  exact Finset.sum_comm

private theorem sum_eval {R I J : Type*} [CommRing R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Matrix I I R) (D : Matrix J J R) (x y : I⊕J → R) :
    (Matrix.fromBlocks A 0 0 D).toBilin' x y =
    A.toBilin' (x ∘ .inl) (y ∘ .inl) + D.toBilin' (x ∘ .inr) (y ∘ .inr) := by
  simp only [Matrix.toBilin'_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, zero_mul, sum_const_zero, add_zero, zero_add, Function.comp_apply]

private theorem reindex_eval {R I J : Type*} [CommRing R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (M : Matrix I I R) (e : J ≃ I) (x y : J → R) :
    (M.submatrix e e).toBilin' x y = M.toBilin' (x ∘ e.symm) (y ∘ e.symm) := by
  simp only [Matrix.toBilin'_apply, Matrix.submatrix_apply, Function.comp_apply]
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  simp


/-- The ambient commutation phase is the sum of the phases on the indexed catalogue
copies and the indexed padding pairs. -/
theorem ambient_blocks_eval (p H : ℕ) [Fact p.Prime] (x y : Fin (2*H) → ZMod p) :
    let h := halfWidth p H
    let e := site p H
    (ambient p H).val.toBilin' x y =
    (∑ t : Fin (copies p H) × Fin (count p h), (catalogue p h t.2).val.toBilin'
      (fun i => x (e.symm (.inl (i,t)))) (fun i => y (e.symm (.inl (i,t))))) +
    ∑ r : Fin (paddingPairs p H), (paddingForm p).val.toBilin'
      (fun i => x (e.symm (.inr (i,r)))) (fun i => y (e.symm (.inr (i,r)))) := by
  intro h e
  change ((Nonadditivity.DeterministicCatalogue.blocks p h (copies p H) (paddingPairs p H)).submatrix e e).toBilin' x y = _
  rw [reindex_eval]
  unfold Nonadditivity.DeterministicCatalogue.blocks
  rw [sum_eval, diagonal_eval, diagonal_eval]
  rfl

end Nonadditivity.CatalogueBridge

end

noncomputable section
namespace Nonadditivity.CatalogueBridge.BinaryWeyl
open DeterministicCatalogue Matrix Finset
open scoped Matrix Classical
variable {p : ℕ} [Fact p.Prime]





private theorem list_eval (x y : ℕ → ZMod p) (xs : List (WeylBlock p)) (t : ℕ) :
    scheduleForm xs (fun i => x (t+i.val)) (fun i => y (t+i.val)) = Nonadditivity.CatalogueBridge.BinaryWeyl.atList x y xs t := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih =>
    change a.bilinear (fun i => x (t+i.val)) (fun i => y (t+i.val)) +
      scheduleForm xs (fun i => x (t+(a.size+i.val))) (fun i => y (t+(a.size+i.val))) =
      Nonadditivity.CatalogueBridge.BinaryWeyl.atBlock a t x y + Nonadditivity.CatalogueBridge.BinaryWeyl.atList x y xs (t+a.size)
    congr 1
    · change (ChartCore.matrix (upper p a.form)).toBilin' _ _ = a.form.val.toBilin' _ _
      rw [matrix_upper]
    · change scheduleForm xs (fun i => x (t+(a.size+i.val))) (fun i => y (t+(a.size+i.val))) = _
      simpa only [Nat.add_assoc] using ih (t+a.size)

private theorem append_eval (x y : ℕ → ZMod p) (us vs : List (WeylBlock p)) (t : ℕ) :
    Nonadditivity.CatalogueBridge.BinaryWeyl.atList x y (us++vs) t = Nonadditivity.CatalogueBridge.BinaryWeyl.atList x y us t + Nonadditivity.CatalogueBridge.BinaryWeyl.atList x y vs (t+totalWidth p us) := by
  induction us generalizing t with
  | nil => simp [Nonadditivity.CatalogueBridge.BinaryWeyl.atList,totalWidth]
  | cons a us ih =>
    simp only [List.cons_append, Nonadditivity.CatalogueBridge.BinaryWeyl.atList, totalWidth, List.map_cons, List.sum_cons, add_assoc]
    rw [ih]
    simp [add_assoc,totalWidth]

private theorem ofFn_width {h r : ℕ} (A : Fin r → Form (ZMod p) (2*h)) :
    totalWidth p (List.ofFn fun i => WeylBlock.mk h (A i)) = r*(2*h) := by
  simp [totalWidth, List.map_ofFn, List.sum_ofFn, WeylBlock.size, Nat.mul_comm]

private theorem ofFn_eval (x y : ℕ → ZMod p) {h r : ℕ} (A : Fin r → Form (ZMod p) (2*h)) (t : ℕ) :
    Nonadditivity.CatalogueBridge.BinaryWeyl.atList x y (List.ofFn fun i => WeylBlock.mk h (A i)) t =
      ∑ i : Fin r, Nonadditivity.CatalogueBridge.BinaryWeyl.atBlock ⟨h,A i⟩ (t+i.val*(2*h)) x y := by
  induction r generalizing t with
  | zero => simp [Nonadditivity.CatalogueBridge.BinaryWeyl.atList]
  | succ r ih =>
    rw [List.ofFn_succ, Nonadditivity.CatalogueBridge.BinaryWeyl.atList, Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_mul, add_zero, Fin.val_succ]
    rw [ih (fun i => A i.succ)]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [WeylBlock.size, Nat.add_mul, Nat.add_assoc, Nat.add_comm]

private theorem cycle_eval (x y : ℕ → ZMod p) (L : List (WeylBlock p)) (q t : ℕ) :
    Nonadditivity.CatalogueBridge.BinaryWeyl.atList x y (List.replicate q L).flatten t =
      ∑ i : Fin q, Nonadditivity.CatalogueBridge.BinaryWeyl.atList x y L (t+i.val*totalWidth p L) := by
  induction q generalizing t with
  | zero => simp [Nonadditivity.CatalogueBridge.BinaryWeyl.atList]
  | succ q ih =>
    rw [List.replicate_succ, List.flatten_cons, append_eval, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_mul, add_zero, Fin.val_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [Nat.add_mul,Nat.add_assoc,Nat.add_comm]

private theorem pads_eval (x y : ℕ → ZMod p) (a : WeylBlock p) (r t : ℕ) :
    Nonadditivity.CatalogueBridge.BinaryWeyl.atList x y (List.replicate r a) t =
      ∑ i : Fin r, Nonadditivity.CatalogueBridge.BinaryWeyl.atBlock a (t+i.val*a.size) x y := by
  induction r generalizing t with
  | zero => simp [Nonadditivity.CatalogueBridge.BinaryWeyl.atList]
  | succ r ih =>
    rw [List.replicate_succ, Nonadditivity.CatalogueBridge.BinaryWeyl.atList, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_mul, add_zero, Fin.val_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [Nat.add_mul,Nat.add_assoc,Nat.add_comm]

private theorem site_rank (p H : ℕ) (q : Fin (copies p H))
    (r : Fin (count p (halfWidth p H))) (i : Fin (2*halfWidth p H)) :
    ((site p H).symm (.inl (i,q,r))).val =
      i.val + (2*halfWidth p H)*(r.val + count p (halfWidth p H)*q.val) := rfl
private theorem site_pad (p H : ℕ) (r : Fin (paddingPairs p H)) (i : Fin 2) :
    ((site p H).symm (.inr (i,r))).val =
      copies p H * count p (halfWidth p H)*(2*halfWidth p H) + (i.val+2*r.val) := rfl

private theorem ordered_eval (p H : ℕ) [Fact p.Prime] (x y : ℕ → ZMod p) :
    scheduleForm (orderedBlocks p H) (fun i => x i.val) (fun i => y i.val) =
    (ambient p H).val.toBilin' (fun i => x i.val) (fun i => y i.val) := by
  classical
  let h := halfWidth p H
  let r := count p h
  let q := copies p H
  let f := paddingPairs p H
  let L : List (WeylBlock p) := List.ofFn (fun i : Fin r => ⟨h,catalogue p h i⟩)
  have W : totalWidth p L = r*(2*h) := ofFn_width _
  have WR : totalWidth p (List.replicate q L).flatten = q*(r*(2*h)) := by
    change ((List.replicate q L).flatten.map WeylBlock.size).sum = _
    simp [List.map_flatten, List.sum_flatten, List.sum_replicate, ← W, totalWidth]
  have eq := list_eval x y (orderedBlocks p H) 0
  simp only [Nat.zero_add] at eq
  rw [eq, ambient_blocks_eval]
  change Nonadditivity.CatalogueBridge.BinaryWeyl.atList x y ((List.replicate q L).flatten ++ List.replicate f ⟨1,paddingForm p⟩) 0 = _
  rw [append_eval,cycle_eval,WR,pads_eval]
  simp only [Nat.zero_add, W]
  congr 1
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro u _
    rw [show L = List.ofFn (fun i : Fin r => WeylBlock.mk h (catalogue p h i)) from rfl, ofFn_eval]
    apply sum_congr rfl
    intro v _
    unfold Nonadditivity.CatalogueBridge.BinaryWeyl.atBlock
    congr 2 <;> funext i <;> congr 1 <;> rw [site_rank] <;> dsimp only [h,r] <;> ring
  · apply sum_congr rfl
    intro u _
    unfold Nonadditivity.CatalogueBridge.BinaryWeyl.atBlock
    congr 2 <;> funext i <;> congr 1 <;> rw [site_pad] <;> dsimp only [h,r,q,WeylBlock.size] <;> ring



end Nonadditivity.CatalogueBridge.BinaryWeyl

end

open Nonadditivity
open Nonadditivity.CatalogueBridge
open Nonadditivity.CatalogueBridge.BinaryWeyl
open DeterministicCatalogue Matrix Finset
open scoped Matrix Classical
variable {p : ℕ} [Fact p.Prime]


















theorem solution (p H : ℕ) [Fact p.Prime] (x y : Fin (2*H) → ZMod p) :
    scheduleForm (orderedBlocks p H) (x ∘ Fin.cast (ordered_size p H)) (y ∘ Fin.cast (ordered_size p H)) =
    (ambient p H).val.toBilin' x y := by
  let extend (v : Fin (2*H) → ZMod p) (i : ℕ) := if hi : i < 2*H then v ⟨i,hi⟩ else 0
  have at_original (v : Fin (2*H) → ZMod p) : (fun i : Fin (2*H) => extend v i.val) = v := by
    funext i
    simp [extend, i.isLt]
  have at_scheduled (v : Fin (2*H) → ZMod p) :
      (fun i : Fin (totalWidth p (orderedBlocks p H)) => extend v i.val) = v ∘ Fin.cast (ordered_size p H) := by
    funext i
    have hi : i.val < 2*H := i.isLt.trans_eq (ordered_size p H)
    simp [extend,hi]
    exact congrArg v (Fin.ext rfl)
  simpa only [at_original, at_scheduled] using ordered_eval p H (extend x) (extend y)

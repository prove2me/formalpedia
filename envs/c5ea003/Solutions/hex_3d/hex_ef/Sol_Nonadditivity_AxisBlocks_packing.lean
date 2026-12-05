-- Prove2me | solution 1 for Nonadditivity.AxisBlocks.packing
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:14:03.331729+00:00
-- url     : https://prove2.me/submissions/9b4ad8e1-621a-4996-acc0-a135505d4713

import Definitions.hex_8b.hex_9b.Def_CapacityGap_AxisSpectrum
import Definitions.hex_47.hex_25.Def_CapacityGap_MaskWindow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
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
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic
import Theorems.hex_68.hex_19.Thm_Nonadditivity_ChartRecord_full_map

namespace Nonadditivity.FineWindow
end Nonadditivity.FineWindow

/-! Spectral projections for a nonzero cyclic residual Weyl axis. -/
noncomputable section
namespace Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)















theorem trace_projection (hv : v ≠ 0) (x : ZMod p) :
    (projection B X v x).trace=(p:ℂ)⁻¹ * Fintype.card R := by
  simp only [projection,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,X.trace,smul_eq_zero,hv,
    or_false,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [coeff]









end Nonadditivity.AxisSpectrum

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Matrix utilities

Matrix helper definitions for finite-dimensional QIT. The partial trace names
follow the source notation `Tr_A` and `Tr_B`: `partialTraceA` traces out the
`A` system and leaves the `B` system, while `partialTraceB` traces out `B` and
leaves `A` [Wilde2011Qst, qit-notes.tex:7690-7706].

The partial transpose names follow the same subsystem convention on product
indices: `partialTransposeA` transposes only the `A` indices and
`partialTransposeB` transposes only the `B` indices, matching the product-basis
PPT convention [Horodecki2007Entanglement, ent-review-last.tex:2234-2290].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section





variable {a : Type u} {b : Type v}















































































/-- Taking `Tr_B` of a Kronecker product leaves the first factor scaled by the
trace of the second factor [Wilde2011Qst, qit-notes.tex:7754-7762]. -/
theorem partialTraceB_kronecker [Fintype b] (M : CMatrix a) (N : CMatrix b) :
    partialTraceB (a := a) (b := b) (Matrix.kronecker M N) = matrixScale N.trace M := by
  ext i i'
  change (Finset.univ.sum fun j : b => M i i' * N j j) =
    (Finset.univ.sum fun j : b => N j j) * M i i'
  calc
    (Finset.univ.sum fun j : b => M i i' * N j j) =
        M i i' * (Finset.univ.sum fun j : b => N j j) := by
      simpa using (Finset.mul_sum Finset.univ (fun j : b => N j j) (M i i')).symm
    _ = (Finset.univ.sum fun j : b => N j j) * M i i' := by
      rw [mul_comm]











end

end QIT



/-! The physical matched-window effect on a single residual coordinate is a
family of positive binary memory effects with a common operator packing bound. -/
noncomputable section
namespace Nonadditivity.AxisBlocks
open QIT Channels Entropy CoreTensor AxisSpectrum
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)







omit [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R] in
private theorem sub_kron (A C : CMatrix M) (D : CMatrix R) :
    (A-C) ⊗ₖ D=A ⊗ₖ D-C ⊗ₖ D := by
  ext ⟨i,r⟩ ⟨j,s⟩ : 1
  simp [sub_mul]



omit [DecidableEq R] [Nonempty R] in
private theorem nonneg_factor (C : CMatrix M) (D : CMatrix R) (t : ℝ)
    (ht : 0<t) (hD : D.trace=t) (h : 0 ≤ C ⊗ₖ D) : 0 ≤ C := by
  have hh := (QIT.partialTraceB_posSemidef (Matrix.nonneg_iff_posSemidef.mp h)).nonneg
  change 0 ≤ QIT.partialTraceB (C ⊗ₖ D) at hh
  rw [show QIT.partialTraceB (C ⊗ₖ D)=D.trace • C from QIT.partialTraceB_kronecker C D,hD] at hh
  have hl := smul_nonneg (α:=ℝ) (inv_nonneg.mpr ht.le) (show 0 ≤ t • C from hh)
  simpa [smul_smul,ht.ne'] using hl







end Nonadditivity.AxisBlocks

end

/-! The physical matched-window effect on a single residual coordinate is a
family of positive binary memory effects with a common operator packing bound. -/

open Nonadditivity
open Nonadditivity.AxisBlocks
open QIT Channels Entropy CoreTensor AxisSpectrum
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {p : ℕ} [Fact p.Prime] {M R V : Type*} [AddCommGroup V]
  [Module (ZMod p) V] [Fintype V] [DecidableEq V] [FiniteDimensional (ZMod p) V]
  [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R] [Nonempty R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)
include ha

omit [FiniteDimensional (ZMod p) V] in

theorem solution (hv : v ≠ 0) (hn : B.Nondegenerate) (h₂ : (2:ZMod p)≠0)
    (hd : Fintype.card V=Fintype.card R*Fintype.card R)
    (P : CMatrix (M×R)) (E : ZMod p → CMatrix M) (k : ℝ)
    (hP : P=∑ x,E x ⊗ₖ projection B X v x)
    (hpack : (ChartRecord.full B X ha).map P ≤ k • 1) :
    (∑ x,E x) ≤ ((p:ℝ)*k) • 1 := by
  let n : ℂ := Fintype.card R
  let q : ℂ := p
  have hptr (Z : ZMod p → CMatrix (M×R)) : QIT.partialTraceB (∑ i,Z i)=∑ i,QIT.partialTraceB (Z i) := by
    ext j k : 1
    simp only [QIT.partialTraceB,Matrix.sum_apply]
    rw [Finset.sum_comm]
  have hk (x : ZMod p) : QIT.partialTraceB (E x ⊗ₖ projection B X v x)=
    (projection B X v x).trace • E x := QIT.partialTraceB_kronecker _ _
  have hfull : (ChartRecord.full B X ha).map P = ((p:ℝ)⁻¹ • ∑ x,E x) ⊗ₖ (1:CMatrix R) := by
    rw [ChartRecord.full_map B X ha hn h₂ hd,hP,hptr]
    simp only [hk,trace_projection B X v hv,← Finset.smul_sum,maximallyMixed,
      Matrix.kronecker_smul,Matrix.smul_kronecker,smul_smul,one_div,Complex.ofReal_inv,Complex.ofReal_natCast]
    have hc : n⁻¹*(q⁻¹*n)=q⁻¹ := by field_simp [n,Fintype.card_ne_zero]
    change (n⁻¹*(q⁻¹*n)) • _ = _
    rw [hc]
    change (p:ℂ)⁻¹ • _=_
    rw [←Complex.ofReal_natCast p,←Complex.ofReal_inv]
    rfl
  have hh : 0 ≤ (k • (1:CMatrix M) - (p:ℝ)⁻¹ • ∑ x,E x) ⊗ₖ (1:CMatrix R) := by
    rw [sub_kron,Matrix.smul_kronecker k,Matrix.one_kronecker_one,←hfull]
    exact sub_nonneg.mpr hpack
  have hm := sub_nonneg.mp (nonneg_factor _ _ (Fintype.card R:ℝ) (by positivity) (by simp) hh)
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simpa only [smul_smul,mul_inv_cancel₀ hp,one_smul] using
    smul_le_smul_of_nonneg_left hm (show 0≤(p:ℝ) by positivity)

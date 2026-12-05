-- Prove2me | solution 1 for Nonadditivity.WeightedNode.one_node
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:57:04.156571+00:00
-- url     : https://prove2.me/submissions/5c4531aa-415e-4ec6-b344-61d9b238088f

import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Definitions.hex_21.hex_2a.Def_CapacityGap_SMWeightedTest
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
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
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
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
import Theorems.hex_02.hex_fa.Thm_Nonadditivity_BinaryDPI_binary_test
import Theorems.hex_84.hex_12.Thm_Nonadditivity_FlagEntropy_entropy_of_flags
import Theorems.hex_9b.hex_c9.Thm_Nonadditivity_MaskIncrement_entropy_of_erase
import Theorems.hex_63.hex_e1.Thm_QIT_Classical_blockDiagonal_mul

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/








/-!
# Concrete state expectations and the adjoint-to-purity bridge

The norm on matrices in this file is the Euclidean operator norm. The
Hilbert--Schmidt length is defined by the actual matrix trace, independently
of the operator norm instance. The state expectation bound is proved from
positive semidefiniteness and trace normalization.
-/

noncomputable section

namespace Nonadditivity.AdjointPurity

open Nonadditivity.Entropy
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]



































end Nonadditivity.AdjointPurity

end

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]






































theorem trace_mono (A : Mat d) (hA : A.PosSemidef) {B C : Mat d}
    (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have htr := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg hA (Matrix.le_iff.mp h))).1
  change 0 ≤ (A*(C-B)).trace.re at htr
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using htr














/-- The support hypothesis in the affinity bound holds after averaging unitary
conjugates whenever one branch is the identity. -/
theorem le_card_smul_twirl {T : Type*} [Fintype T] [Nonempty T] (a b : DensityMatrix d)
    (U : T → unitary (Mat d)) (j : T) (hid : U j = 1)
    (havg : b.matrix = (Fintype.card T : ℝ)⁻¹ •
      (∑ k, (U k : Mat d) * a.matrix * (U k : Mat d)ᴴ)) :
    a.matrix ≤ (Fintype.card T : ℝ) • b.matrix := by
  rw [havg, smul_smul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α := T)), one_smul]
  simpa only [hid, OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using
    Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) =>
      (a.positive.mul_mul_conjTranspose_same (U k : Mat d)).nonneg) (Finset.mem_univ j)











end Nonadditivity.Affinity

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Classical-quantum states from ensembles

A classical-quantum (cq) state rho_XQ = Sum_x p_x |x><x|_X (x) rho_x is built
from a finite ensemble by block-diagonal embedding of each member state in the
classical register, instantiating the cq-state decomposition in the source
material [Tomamichel2015FiniteResources, prelim.tex:617-624].
-/


open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a]
variable [DecidableEq ι] [DecidableEq a]

namespace Ensemble











end Ensemble

namespace Classical

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]









/-- Block-diagonal reconstruction commutes with blockwise subtraction. -/
theorem blockDiagonal_sub (blocks blocks' : ι → CMatrix a) :
    blockDiagonal (fun x => blocks x - blocks' x) =
      blockDiagonal blocks - blockDiagonal blocks' := by
  classical
  unfold blockDiagonal
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ext xi xj
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
  ring





variable [Fintype a] [DecidableEq a]

































end Classical

end

end QIT



/-! Information in one parity answer from its actual effect on the memory. -/
noncomputable section
namespace Nonadditivity.WeightedNode
open Entropy Channels Affinity
open scoped Matrix MatrixOrder ComplexOrder
variable {d Y : Type*} [Fintype d] [DecidableEq d] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

omit [Fintype d] [DecidableEq d] [AddCommGroup Y] in
private theorem entry (M : Y → Mat d) (u v : Y) (i j : d) :
    QIT.Classical.blockDiagonal M (u,i) (v,j) = if u=v then M u i j else 0 := by
  change QIT.Classical.block (QIT.Classical.blockDiagonal M) u v i j = _
  by_cases h : u = v
  · subst v; simp
  · simp [h]



omit [AddCommGroup Y] in
private theorem cq_entropy (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1) (s : Y → DensityMatrix d) :
    (Nonadditivity.WeightedNode.cq w hw hs s).vonNeumann = shannon w + ∑ y, w y * (s y).vonNeumann := by
  apply FlagEntropy.entropy_of_flags w hw hs s _
  · intro f i j
    simp [Nonadditivity.WeightedNode.cq, entry, Matrix.smul_apply]
  · intro f g h i j
    simp [Nonadditivity.WeightedNode.cq, entry, h]





private theorem shift_apply (k : Y) (X : Mat (Y×d)) (u v : Y) (i j : d) :
    Collision.translate Nonadditivity.WeightedNode.shift k X (u,i) (v,j) = X (u+k,i) (v+k,j) := by
  simp only [Collision.translate, Nonadditivity.WeightedNode.shift, Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply,
    Equiv.Perm.inv_def, Equiv.symm_symm, id_eq]
  rfl



private theorem uniform_twirl (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y=1) (s : Y → DensityMatrix d) :
    let β := DensityMatrix.mixture w hw hs s
    let a := Nonadditivity.WeightedNode.cq w hw hs s
    let b := Nonadditivity.WeightedNode.cq (fun _ : Y => (Fintype.card Y : ℝ)⁻¹) (fun _ => by positivity) Nonadditivity.WeightedNode.uniform_sum (fun _ => β)
    (KrausChannel.uniformUnitary (Nonadditivity.WeightedNode.shift (d:=d) (Y:=Y))).map a.matrix = b.matrix ∧
      ∀ k, Collision.translate (Nonadditivity.WeightedNode.shift (d:=d)) k b.matrix = b.matrix := by
  dsimp only
  let N : ℝ := Fintype.card Y
  let a := Nonadditivity.WeightedNode.cq w hw hs s
  let β := DensityMatrix.mixture w hw hs s
  have hβ (i j : d) : β.matrix i j = ∑ y, (w y : ℂ)*(s y).matrix i j := by
    simp [β, DensityMatrix.mixture, Matrix.sum_apply, Matrix.smul_apply]
  constructor
  · ext ⟨u,i⟩ ⟨v,j⟩ : 1
    simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    change (∑ k, ((1/N:ℝ):ℂ) * Collision.translate (Nonadditivity.WeightedNode.shift (d:=d)) k a.matrix (u,i) (v,j)) = _
    simp only [shift_apply, a, Nonadditivity.WeightedNode.cq, entry, add_right_cancel_iff, Matrix.smul_apply, smul_eq_mul]
    by_cases h : u=v
    · simp only [h, if_true, ← Finset.mul_sum, one_div]
      change ((N⁻¹:ℝ):ℂ) * (∑ y, (w (v+y) : ℂ)*(s (v+y)).matrix i j) = ((N⁻¹:ℝ):ℂ) * β.matrix i j
      congr 1
      exact (Equiv.sum_comp (Equiv.addLeft v) (fun y => (w y : ℂ)*(s y).matrix i j)).trans (hβ i j).symm
    · simp [h]
  · intro k
    ext ⟨u,i⟩ ⟨v,j⟩ : 1
    simp [shift_apply, Nonadditivity.WeightedNode.cq, entry]

omit [AddCommGroup Y] in
private theorem block_test (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y=1)
    (s : Y → DensityMatrix d) (E : Y → Mat d) :
    ((Nonadditivity.WeightedNode.cq w hw hs s).matrix * QIT.Classical.blockDiagonal E).trace.re =
      ∑ y, w y * ((s y).matrix * E y).trace.re := by
  change (QIT.Classical.blockDiagonal _ * QIT.Classical.blockDiagonal E).trace.re = _
  rw [QIT.Classical.blockDiagonal_mul, QIT.Classical.blockDiagonal_trace, Complex.re_sum]
  simp [Matrix.trace_smul]

omit [AddCommGroup Y] in
private theorem controlled_effect (E : Y → Mat d) (h₀ : ∀ y, 0 ≤ E y) (h₁ : ∀ y, E y ≤ 1) :
    0 ≤ QIT.Classical.blockDiagonal E ∧ QIT.Classical.blockDiagonal E ≤ 1 := by
  refine ⟨(QIT.Classical.blockDiagonal_posSemidef _ (fun y => Matrix.nonneg_iff_posSemidef.mp (h₀ y))).nonneg, ?_⟩
  have h := QIT.Classical.blockDiagonal_posSemidef (fun y => 1-E y) (fun y => Matrix.le_iff.mp (h₁ y))
  rw [QIT.Classical.blockDiagonal_sub] at h
  have hone : QIT.Classical.blockDiagonal (fun _ : Y => (1 : Mat d)) = 1 := by
    ext ⟨u,i⟩ ⟨v,j⟩ : 1
    by_cases h : u=v <;> simp [entry, Matrix.one_apply, h]
  rw [hone] at h
  exact h



end Nonadditivity.WeightedNode

end

/-! Information in one parity answer from its actual effect on the memory. -/

open Nonadditivity
open Nonadditivity.WeightedNode
open Entropy Channels Affinity
open scoped Matrix MatrixOrder ComplexOrder
variable {d Y : Type*} [Fintype d] [DecidableEq d] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

theorem solution (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y=1)
    (s : Y → DensityMatrix d) (E : Y → Mat d) (h₀ : ∀ y, 0 ≤ E y) (h₁ : ∀ y, E y ≤ 1)
    (cap : ℝ) (hc : 1 ≤ cap) (hpack : ∑ y, E y ≤ cap • (1 : Mat d)) :
    let β := DensityMatrix.mixture w hw hs s
    let χ := β.vonNeumann - ∑ y, w y * (s y).vonNeumann
    let err := ∑ y, w y * (1 - ((s y).matrix*E y).trace.re)
    shannon w - χ ≤ Real.log cap + err * (Real.log (Fintype.card Y)-Real.log cap) + Real.log 2 := by
  let β := DensityMatrix.mixture w hw hs s
  let N : ℝ := Fintype.card Y
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let a := Nonadditivity.WeightedNode.cq w hw hs s
  let b := Nonadditivity.WeightedNode.cq (fun _ : Y => N⁻¹) (fun _ => inv_nonneg.mpr hN.le) Nonadditivity.WeightedNode.uniform_sum (fun _ => β)
  let P := QIT.Classical.blockDiagonal E
  obtain ⟨havg,hfix⟩ := uniform_twirl w hw hs s
  have hid : (Nonadditivity.WeightedNode.shift (0 : Y) : unitary (Mat (Y×d))) = 1 := by
    apply Subtype.ext
    have hz : (Nonadditivity.WeightedNode.rotate (d:=d) (0:Y)) = 1 := by ext x <;> simp [Nonadditivity.WeightedNode.rotate]
    simp [Nonadditivity.WeightedNode.shift, hz]
  have hd : a.matrix ≤ N • b.matrix := by
    apply le_card_smul_twirl a b Nonadditivity.WeightedNode.shift 0 hid
    rw [← havg]
    simp only [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ext i j : 1
    simp [a, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have hD : relativeEntropy a b = b.vonNeumann - a.vonNeumann :=
    MaskIncrement.entropy_of_erase _ _ _ havg hfix
  have hp := controlled_effect E h₀ h₁
  have hq : (b.matrix*P).trace.re ≤ cap/N := by
    rw [show (b.matrix*P).trace.re = _ from block_test _ _ _ _ E, ← Finset.mul_sum,
      ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    have hm := trace_mono _ β.positive hpack
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, β.normalized] at hm
    simpa [inv_mul_eq_div, Complex.real_smul] using
      mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hN.le)
  have h := BinaryDPI.binary_test a b hd P hp.1 hp.2 hq
  have hba := cq_entropy (fun _ : Y => N⁻¹) (fun _ => inv_nonneg.mpr hN.le) Nonadditivity.WeightedNode.uniform_sum (fun _ => β)
  have hu : shannon (fun _ : Y => N⁻¹) = Real.log N := by
    rw [shannon, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change -(N*(N⁻¹ * Real.log N⁻¹)) = Real.log N
    rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, Real.log_inv, neg_neg]
  have hS : b.vonNeumann = Real.log N + β.vonNeumann := by
    rw [hba, hu, ← Finset.sum_mul, Nonadditivity.WeightedNode.uniform_sum, one_mul]
  have hA : a.vonNeumann = _ := cq_entropy w hw hs s
  have htrue := block_test w hw hs s E
  change (a.matrix*P).trace.re = _ at htrue
  rw [hD, hS, hA, Real.log_div (zero_lt_one.trans_le hc).ne' hN.ne'] at h
  dsimp only
  rw [show (∑ y, w y*(1-((s y).matrix*E y).trace.re)) = 1-(a.matrix*P).trace.re by
    simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hs, htrue]]
  change _ ≤ Real.log cap + _ * (Real.log N-Real.log cap) + _
  nlinarith only [h]

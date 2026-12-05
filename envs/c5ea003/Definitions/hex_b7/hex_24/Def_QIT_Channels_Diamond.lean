-- Prove2me | Definitions.hex_b7.hex_24.Def_QIT_Channels_Diamond
-- name    : QIT_Channels_Diamond
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:01:44.026177+00:00
-- url     : https://prove2.me/theorems/b72444f4-67b7-50be-823c-6fabdfbe1430
-- title:
--   Source-shaped diamond trace distance for finite channels
-- statement:
--   This module supplies the finite-dimensional channel-difference and
--   diamond-distance-shaped API needed by the post-selection route.  The numerical
--   quantity is specialized to the finite-dimensional source statement: the
--   reference system is a copy of the input system, matching the CKR observation
--   that the supremum in the diamond norm is attained at input dimension.
--
--   Difference of two channel maps, as a linear map between matrix spaces. A finite matrix map is trace nonincreasing on positive semidefinite inputs when it never increases the real trace of a PSD matrix. Minimal finite-dimensional trace-nonincreasing completely positive map interface used by CKR extraction maps.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Channels/Diamond.lean

import Definitions.hex_4b.hex_76.Def_QIT_Classical_Bridge
import Definitions.hex_6f.hex_d6.Def_QIT_States_TraceNorm_Variational
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Source-shaped diamond trace distance for finite channels

This module supplies the finite-dimensional channel-difference and
diamond-distance-shaped API needed by the post-selection route.  The numerical
quantity is specialized to the finite-dimensional source statement: the
reference system is a copy of the input system, matching the CKR observation
that the supremum in the diamond norm is attained at input dimension.
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x

noncomputable section

namespace MatrixMap

variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype r] [DecidableEq r]

/-- Difference of two channel maps, as a linear map between matrix spaces. -/
def channelDifference (Φ Ψ : Channel a b) : MatrixMap a b :=
  Φ.map - Ψ.map

@[simp]
theorem channelDifference_apply (Φ Ψ : Channel a b) (X : CMatrix a) :
    channelDifference Φ Ψ X = Φ.map X - Ψ.map X :=
  rfl





/-- A finite matrix map is trace nonincreasing on positive semidefinite inputs
when it never increases the real trace of a PSD matrix. -/
def IsTraceNonincreasing (Φ : MatrixMap a b) : Prop :=
  ∀ X : CMatrix a, X.PosSemidef → (Φ X).trace.re ≤ X.trace.re





/-- Minimal finite-dimensional trace-nonincreasing completely positive map
interface used by CKR extraction maps. -/
structure TraceNonincreasingCP (Φ : MatrixMap a b) : Prop where
  completelyPositive : IsCompletelyPositive Φ
  traceNonincreasing : IsTraceNonincreasing Φ

theorem TraceNonincreasingCP.mapsPositive {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) :
    ∀ X : CMatrix a, X.PosSemidef → (Φ X).PosSemidef :=
  isCompletelyPositive_mapsPositive Φ hΦ.completelyPositive

noncomputable def TraceNonincreasingCP.kraus {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) : (a × b) → Matrix b a ℂ :=
  Classical.choose (exists_kraus_of_choi_psd Φ hΦ.completelyPositive)





/-- Kraus-form matrix maps are completely positive. -/
theorem ofKraus_isCompletelyPositive {κ : Type*} [Fintype κ]
    (K : κ → Matrix b a ℂ) :
    IsCompletelyPositive (ofKraus K) := by
  rw [IsCompletelyPositive, choi_ofKraus]
  exact Matrix.posSemidef_sum Finset.univ fun k _ =>
    Matrix.posSemidef_vecMulVec_self_star _

variable (a b)

/-- Matrix-map form of tracing out the second tensor factor. -/
def partialTraceB : MatrixMap (Prod a b) a where
  toFun X := QIT.partialTraceB (a := a) (b := b) X
  map_add' X Y := by
    ext i j
    simp [QIT.partialTraceB, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [QIT.partialTraceB, Finset.mul_sum]

/-- Matrix-map form of tracing out the first tensor factor. -/
def partialTraceA : MatrixMap (Prod a b) b where
  toFun X := QIT.partialTraceA (a := a) (b := b) X
  map_add' X Y := by
    ext i j
    simp [QIT.partialTraceA, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [QIT.partialTraceA, Finset.mul_sum]

variable {a b}

 def partialTraceBKraus (k : b) : Matrix a (Prod a b) ℂ :=
  fun i x => if x = (i, k) then 1 else 0

 def partialTraceAKraus (k : a) : Matrix b (Prod a b) ℂ :=
  fun j x => if x = (k, j) then 1 else 0

 theorem ofKraus_partialTraceBKraus :
    ofKraus (QIT.MatrixMap.partialTraceBKraus (a := a) (b := b)) = partialTraceB a b := by
  apply LinearMap.ext
  intro X
  ext i j
  simp only [ofKraus, partialTraceB, QIT.partialTraceB, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.sum_apply]
  simp [QIT.MatrixMap.partialTraceBKraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_ite_eq']

 theorem ofKraus_partialTraceAKraus :
    ofKraus (QIT.MatrixMap.partialTraceAKraus (a := a) (b := b)) = partialTraceA a b := by
  apply LinearMap.ext
  intro X
  ext i j
  simp only [ofKraus, partialTraceA, QIT.partialTraceA, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.sum_apply]
  simp [QIT.MatrixMap.partialTraceAKraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_ite_eq']

/-- Tracing out the second tensor factor is trace-nonincreasing CP. -/
theorem partialTraceB_traceNonincreasingCP :
    TraceNonincreasingCP (partialTraceB a b) where
  completelyPositive := by
    rw [← QIT.MatrixMap.ofKraus_partialTraceBKraus (a := a) (b := b)]
    exact ofKraus_isCompletelyPositive _
  traceNonincreasing := by
    intro X _hX
    change ((QIT.partialTraceB (a := a) (b := b) X).trace).re ≤ X.trace.re
    rw [QIT.partialTraceB_trace]

/-- Tracing out the first tensor factor is trace-nonincreasing CP. -/
theorem partialTraceA_traceNonincreasingCP :
    TraceNonincreasingCP (partialTraceA a b) where
  completelyPositive := by
    rw [← QIT.MatrixMap.ofKraus_partialTraceAKraus (a := a) (b := b)]
    exact ofKraus_isCompletelyPositive _
  traceNonincreasing := by
    intro X _hX
    change ((QIT.partialTraceA (a := a) (b := b) X).trace).re ≤ X.trace.re
    rw [QIT.partialTraceA_trace]

@[simp]
theorem partialTraceB_apply (X : CMatrix (Prod a b)) :
    partialTraceB a b X = QIT.partialTraceB (a := a) (b := b) X :=
  rfl

@[simp]
theorem partialTraceA_apply (X : CMatrix (Prod a b)) :
    partialTraceA a b X = QIT.partialTraceA (a := a) (b := b) X :=
  rfl

noncomputable def TraceNonincreasingCP.lossEffect {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) : CMatrix a :=
  1 - krausAdjoint hΦ.kraus (1 : CMatrix b)



noncomputable def TraceNonincreasingCP.hatCompletionKraus {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) :
    Sum (a × b) (Sum Unit a) → Matrix (Sum PUnit b) (Sum PUnit a) ℂ
  | Sum.inl k, Sum.inr y, Sum.inr x => hΦ.kraus k y x
  | Sum.inr (Sum.inl _), Sum.inl _, Sum.inl _ => 1
  | Sum.inr (Sum.inr l), Sum.inl _, Sum.inr x => psdSqrt hΦ.lossEffect l x
  | _, _, _ => 0

@[simp]
theorem TraceNonincreasingCP.hatCompletionKraus_original_fail_out {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) (k : a × b) (i : PUnit) (j : Sum PUnit a) :
    hΦ.hatCompletionKraus (Sum.inl k) (Sum.inl i) j = 0 := by
  cases j <;> rfl

@[simp]
theorem TraceNonincreasingCP.hatCompletionKraus_original_fail_in {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) (k : a × b) (i : b) (j : PUnit) :
    hΦ.hatCompletionKraus (Sum.inl k) (Sum.inr i) (Sum.inl j) = 0 :=
  rfl

@[simp]
theorem TraceNonincreasingCP.hatCompletionKraus_original_state_state {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) (k : a × b) (i : b) (j : a) :
    hΦ.hatCompletionKraus (Sum.inl k) (Sum.inr i) (Sum.inr j) =
      hΦ.kraus k i j :=
  rfl

@[simp]
theorem TraceNonincreasingCP.hatCompletionKraus_keep_fail_fail {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) (u : Unit) (i : PUnit) (j : PUnit) :
    hΦ.hatCompletionKraus (Sum.inr (Sum.inl u)) (Sum.inl i) (Sum.inl j) = 1 := by
  cases u
  cases i
  cases j
  rfl

@[simp]
theorem TraceNonincreasingCP.hatCompletionKraus_keep_fail_state {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) (u : Unit) (i : PUnit) (j : a) :
    hΦ.hatCompletionKraus (Sum.inr (Sum.inl u)) (Sum.inl i) (Sum.inr j) = 0 := by
  cases u
  cases i
  rfl

@[simp]
theorem TraceNonincreasingCP.hatCompletionKraus_keep_state_out {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) (u : Unit) (i : b) (j : Sum PUnit a) :
    hΦ.hatCompletionKraus (Sum.inr (Sum.inl u)) (Sum.inr i) j = 0 := by
  cases u
  cases j <;> rfl

@[simp]
theorem TraceNonincreasingCP.hatCompletionKraus_loss_fail_fail {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) (l : a) (i : PUnit) (j : PUnit) :
    hΦ.hatCompletionKraus (Sum.inr (Sum.inr l)) (Sum.inl i) (Sum.inl j) = 0 := by
  cases i
  cases j
  rfl

@[simp]
theorem TraceNonincreasingCP.hatCompletionKraus_loss_fail_state {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) (l : a) (i : PUnit) (j : a) :
    hΦ.hatCompletionKraus (Sum.inr (Sum.inr l)) (Sum.inl i) (Sum.inr j) =
      psdSqrt hΦ.lossEffect l j := by
  cases i
  rfl

@[simp]
theorem TraceNonincreasingCP.hatCompletionKraus_loss_state_out {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) (l : a) (i : b) (j : Sum PUnit a) :
    hΦ.hatCompletionKraus (Sum.inr (Sum.inr l)) (Sum.inr i) j = 0 := by
  cases j <;> rfl







































section BlockCompression

variable {ι : Type x} {β : Type w} [Fintype ι] [DecidableEq ι]
variable [Fintype β] [DecidableEq β]

/-- Compress a matrix on a classical-labelled system to the diagonal block
with label `i`.

This is the finite matrix-map version of applying the projection
`|i⟩⟨i| ⊗ I` and discarding the classical label. -/
def blockCompression (i : ι) : MatrixMap (Prod ι β) β where
  toFun X := fun x y => X (i, x) (i, y)
  map_add' X Y := by ext x y; rfl
  map_smul' c X := by ext x y; rfl

@[simp]
theorem blockCompression_apply (i : ι) (X : CMatrix (Prod ι β)) :
    blockCompression (β := β) i X = fun x y => X (i, x) (i, y) := rfl









end BlockCompression

section SumInrCompression

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Compress a hat-extension matrix to its original-state success block.

For matrices on `Sum PUnit α`, this drops the one-dimensional failure block and
keeps the `Sum.inr` block indexed by `α`. -/
def sumInrCompression : MatrixMap (Sum PUnit.{u + 1} α) α where
  toFun X := fun x y => X (Sum.inr x) (Sum.inr y)
  map_add' X Y := by ext x y; rfl
  map_smul' c X := by ext x y; rfl

@[simp]
theorem sumInrCompression_apply (X : CMatrix (Sum PUnit.{u + 1} α)) :
    (sumInrCompression (α := α)) X = fun x y => X (Sum.inr x) (Sum.inr y) :=
  rfl









end SumInrCompression

section SumInrBlockCompression

variable {extra : Type u} {α : Type v}
variable [Fintype extra] [DecidableEq extra] [Fintype α] [DecidableEq α]

/-- Compress a right-summand block from `Sum extra α` back to `α`.

This is the arbitrary-extra analogue of `sumInrCompression`, used for padding
arguments where the discarded summand is not just the one-dimensional
hat-extension failure branch. -/
def sumInrBlockCompression : MatrixMap (Sum extra α) α where
  toFun X := fun x y => X (Sum.inr x) (Sum.inr y)
  map_add' X Y := by ext x y; rfl
  map_smul' c X := by ext x y; rfl

@[simp]
theorem sumInrBlockCompression_apply (X : CMatrix (Sum extra α)) :
    (sumInrBlockCompression (extra := extra) (α := α)) X =
      fun x y => X (Sum.inr x) (Sum.inr y) :=
  rfl









end SumInrBlockCompression

section SumInrTraceDiscard

variable {r : Type u} {α : Type v} {β : Type w}
variable [Fintype r] [DecidableEq r] [Fintype α] [DecidableEq α]
variable [Fintype β] [DecidableEq β]







/-- Extract the success block from a hatted bipartite target and trace out the
second success subsystem. -/
def sumInrTraceDiscard :
    MatrixMap (Prod r (Sum PUnit.{max v w + 1} (Prod α β))) (Prod α r) where
  toFun X := fun x y =>
    ∑ k : β, X (x.2, Sum.inr (x.1, k)) (y.2, Sum.inr (y.1, k))
  map_add' X Y := by
    ext x y
    simp [Finset.sum_add_distrib]
  map_smul' c X := by
    ext x y
    simp [Finset.mul_sum]

@[simp]
theorem sumInrTraceDiscard_apply
    (X : CMatrix (Prod r (Sum PUnit.{max v w + 1} (Prod α β)))) :
    (sumInrTraceDiscard (r := r) (α := α) (β := β)) X =
      fun x y =>
        ∑ k : β, X (x.2, Sum.inr (x.1, k)) (y.2, Sum.inr (y.1, k)) := by
  rfl









end SumInrTraceDiscard











section ReferenceIsometryChannel

variable {r₁ : Type w} {r₂ : Type x}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

/-- The channel induced by an isometry on a finite reference system. -/
def ofReferenceIsometry (V : ReferenceIsometry r₁ r₂) : MatrixMap r₁ r₂ :=
  MatrixMap.ofKraus (fun _ : Unit => V.matrix)

@[simp]
theorem ofReferenceIsometry_apply (V : ReferenceIsometry r₁ r₂)
    (X : CMatrix r₁) :
    ofReferenceIsometry V X =
      V.matrix * X * Matrix.conjTranspose V.matrix := by
  simp [ofReferenceIsometry, MatrixMap.ofKraus]



theorem ofReferenceIsometry_isCompletelyPositive
    (V : ReferenceIsometry r₁ r₂) :
    IsCompletelyPositive (ofReferenceIsometry V) := by
  rw [ofReferenceIsometry, IsCompletelyPositive, choi_ofKraus]
  exact Matrix.posSemidef_sum Finset.univ (fun _ _ =>
    Matrix.posSemidef_vecMulVec_self_star
      (fun x : Prod r₁ r₂ => V.matrix x.2 x.1))

theorem ofReferenceIsometry_isTracePreserving
    (V : ReferenceIsometry r₁ r₂) :
    IsTracePreserving (ofReferenceIsometry V) := by
  intro X
  rw [ofReferenceIsometry_apply]
  exact V.trace_apply_block X









end ReferenceIsometryChannel

variable {κ : Type x} [Fintype κ]

/-- Scalar-output effect functional `X ↦ Tr(XE)`.

The Kraus form uses `sqrt(E)` so complete positivity is immediate when `E` is
positive semidefinite.  This is the finite matrix-map form of the extraction
functional used in CKR `extractpart` [ChristandlKoenigRenner2008Postselection,
christandl-koenig-renner-2008-postselection.tex:319-357]. -/
def traceEffectToUnit (E : CMatrix a) : MatrixMap a PUnit :=
  MatrixMap.ofKraus (fun k : a => fun (_ : PUnit) (i : a) => (psdSqrt E) k i)

 theorem traceEffectToUnit_krausAdjoint_one_of_posSemidef
    {E : CMatrix a} (hE : E.PosSemidef) :
    krausAdjoint (a := a) (b := PUnit)
      (fun k : a => fun (_ : PUnit) (i : a) => (psdSqrt E) k i)
      (1 : CMatrix PUnit) = E := by
  let K : a → Matrix PUnit a ℂ := fun k => fun (_ : PUnit) (i : a) =>
    (psdSqrt E) k i
  let S : CMatrix a := psdSqrt E
  have hSsq : S * S = E := by
    simpa [S] using psdSqrt_mul_self_of_posSemidef hE
  have hS : S.IsHermitian := by
    simpa [S] using psdSqrt_isHermitian E
  ext i j
  calc
    krausAdjoint K (1 : CMatrix PUnit) i j =
        ∑ k : a, star (S k i) * S k j := by
          simp [krausAdjoint, K, S, Matrix.sum_apply, Matrix.mul_apply]
    _ = ∑ k : a, S i k * S k j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hstar : star (S k i) = S i k := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS i) k
          simp [hstar]
    _ = (S * S) i j := by simp [Matrix.mul_apply]
    _ = E i j := by rw [hSsq]

theorem traceEffectToUnit_apply_of_posSemidef {E X : CMatrix a}
    (hE : E.PosSemidef) :
    traceEffectToUnit E X = fun _ _ : PUnit => (X * E).trace := by
  ext u v
  cases u
  cases v
  have hdual := ofKraus_trace_duality
    (a := a) (b := PUnit)
    (fun k : a => fun (_ : PUnit) (i : a) => (psdSqrt E) k i) X
    (1 : CMatrix PUnit)
  have hAdj := QIT.MatrixMap.traceEffectToUnit_krausAdjoint_one_of_posSemidef (a := a) hE
  rw [traceEffectToUnit]
  have hleft :
      (((MatrixMap.ofKraus
          (fun k : a => fun (_ : PUnit) (i : a) => (psdSqrt E) k i)) X) *
          (1 : CMatrix PUnit)).trace =
        ((MatrixMap.ofKraus
          (fun k : a => fun (_ : PUnit) (i : a) => (psdSqrt E) k i)) X).trace := by
    rw [Matrix.mul_one]
  rw [hleft] at hdual
  rw [hAdj] at hdual
  simpa [Matrix.trace] using hdual

/-- Effect functionals are trace-nonincreasing CP when `0 ≤ E ≤ 1`. -/
theorem traceEffectToUnit_traceNonincreasingCP {E : CMatrix a}
    (hEpos : E.PosSemidef) (hEle : E ≤ 1) :
    TraceNonincreasingCP (traceEffectToUnit E) where
  completelyPositive := by
    rw [traceEffectToUnit, IsCompletelyPositive, choi_ofKraus]
    exact Matrix.posSemidef_sum Finset.univ fun k _ =>
      Matrix.posSemidef_vecMulVec_self_star _
  traceNonincreasing := by
    intro X hX
    rw [traceEffectToUnit_apply_of_posSemidef hEpos]
    have hcomp : (1 - E).PosSemidef := by
      rwa [← Matrix.le_iff]
    have hnonneg := cMatrix_trace_mul_posSemidef_re_nonneg hX hcomp
    have hcalc :
        ((X * (1 - E)).trace).re = X.trace.re - ((X * E).trace).re := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one]
      simp
    have hle : ((X * E).trace).re ≤ X.trace.re := by
      linarith
    simpa [Matrix.trace] using hle

end MatrixMap

namespace ReferenceIsometry

variable {α : Type u} {β : Type v}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The basis permutation isometry induced by a finite equivalence. -/
def ofEquiv (e : α ≃ β) : ReferenceIsometry α β where
  matrix := fun y x => if y = e x then 1 else 0
  isometry := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.mul_apply, Matrix.conjTranspose]
    · have hji : j ≠ i := fun hji => h hji.symm
      simp [Matrix.mul_apply, Matrix.conjTranspose, h, hji]

end ReferenceIsometry

namespace Channel

variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype r] [DecidableEq r]















/-- The channel induced by a finite reference isometry. -/
def ofReferenceIsometry (V : ReferenceIsometry a b) : Channel a b where
  map := MatrixMap.ofReferenceIsometry V
  completelyPositive := MatrixMap.ofReferenceIsometry_isCompletelyPositive V
  tracePreserving := MatrixMap.ofReferenceIsometry_isTracePreserving V
  mapsPositive :=
    MatrixMap.isCompletelyPositive_mapsPositive (MatrixMap.ofReferenceIsometry V)
      (MatrixMap.ofReferenceIsometry_isCompletelyPositive V)

@[simp]
theorem ofReferenceIsometry_map (V : ReferenceIsometry a b) :
    (Channel.ofReferenceIsometry V).map = MatrixMap.ofReferenceIsometry V :=
  rfl



/-- Relabel a finite channel system along a basis equivalence. -/
def reindex (e : a ≃ b) : Channel a b where
  map := MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv e)
  completelyPositive :=
    MatrixMap.ofReferenceIsometry_isCompletelyPositive (ReferenceIsometry.ofEquiv e)
  tracePreserving :=
    MatrixMap.ofReferenceIsometry_isTracePreserving (ReferenceIsometry.ofEquiv e)
  mapsPositive :=
    MatrixMap.isCompletelyPositive_mapsPositive
      (MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv e))
      (MatrixMap.ofReferenceIsometry_isCompletelyPositive (ReferenceIsometry.ofEquiv e))

@[simp]
theorem reindex_applyState (e : a ≃ b) (ρ : State a) :
    (reindex e).applyState ρ = ρ.reindex e := by
  apply State.ext
  ext i j
  simp [Channel.applyState, reindex, MatrixMap.ofReferenceIsometry_apply,
    ReferenceIsometry.ofEquiv, State.reindex, Matrix.mul_apply]
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx
      have hne : i ≠ e x := by
        intro hi
        apply hx
        simp [hi]
      simp [hne]
    · simp
  · intro x _ hx
    have hne : j ≠ e x := by
      intro hj
      apply hx
      simp [hj]
    simp [hne]
  · simp

/-- Channel form of tracing out the second tensor factor. -/
def traceOutRight (a : Type u) (b : Type v)
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Channel (Prod a b) a where
  map := MatrixMap.partialTraceB a b
  completelyPositive :=
    (MatrixMap.partialTraceB_traceNonincreasingCP (a := a) (b := b)).completelyPositive
  tracePreserving := by
    intro X
    exact QIT.partialTraceB_trace (a := a) (b := b) X
  mapsPositive :=
    (MatrixMap.partialTraceB_traceNonincreasingCP (a := a) (b := b)).mapsPositive

/-- Channel form of tracing out the first tensor factor. -/
def traceOutLeft (a : Type u) (b : Type v)
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Channel (Prod a b) b where
  map := MatrixMap.partialTraceA a b
  completelyPositive :=
    (MatrixMap.partialTraceA_traceNonincreasingCP (a := a) (b := b)).completelyPositive
  tracePreserving := by
    intro X
    exact QIT.partialTraceA_trace (a := a) (b := b) X
  mapsPositive :=
    (MatrixMap.partialTraceA_traceNonincreasingCP (a := a) (b := b)).mapsPositive

@[simp]
theorem traceOutRight_applyState (ρ : State (Prod a b)) :
    (traceOutRight a b).applyState ρ = ρ.marginalA := by
  apply State.ext
  rfl

@[simp]
theorem traceOutLeft_applyState (ρ : State (Prod a b)) :
    (traceOutLeft a b).applyState ρ = ρ.marginalB := by
  apply State.ext
  rfl

@[simp]
theorem traceOutLeft_map (X : CMatrix (Prod a b)) :
    (traceOutLeft a b).map X = QIT.partialTraceA (a := a) (b := b) X :=
  rfl



/-- Channel form of discarding a finite system and retaining only its trace. -/
def traceToUnit (a : Type u) [Fintype a] [DecidableEq a] :
    Channel a PUnit.{u + 1} where
  map := MatrixMap.traceEffectToUnit (1 : CMatrix a)
  completelyPositive :=
    (MatrixMap.traceEffectToUnit_traceNonincreasingCP
      (a := a) Matrix.PosSemidef.one le_rfl).completelyPositive
  tracePreserving := by
    intro X
    rw [MatrixMap.traceEffectToUnit_apply_of_posSemidef Matrix.PosSemidef.one]
    rw [Matrix.mul_one]
    change (∑ _ : PUnit.{u + 1}, X.trace) = X.trace
    simp
  mapsPositive := by
    intro X hX
    exact (MatrixMap.traceEffectToUnit_traceNonincreasingCP
      (a := a) Matrix.PosSemidef.one le_rfl).mapsPositive X hX

/-- A replacer channel discards the input and prepares a fixed output state. -/
def replacer (τ : State b) : Channel a b :=
  (Channel.prepare (fun _ : PUnit.{u + 1} => τ)).comp (traceToUnit a)

@[simp]
theorem replacer_map (τ : State b) (X : CMatrix a) :
    (replacer (a := a) τ).map X = X.trace • τ.matrix := by
  ext i j
  simp [replacer, comp, traceToUnit, Channel.prepare_map,
    MatrixMap.traceEffectToUnit_apply_of_posSemidef Matrix.PosSemidef.one]

@[simp]
theorem replacer_applyState (τ : State b) (ρ : State a) :
    (replacer (a := a) τ).applyState ρ = τ := by
  apply State.ext
  simp [Channel.applyState, ρ.trace_eq_one]

















end Channel

end

namespace State







end State



end QIT



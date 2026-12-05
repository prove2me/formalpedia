-- Prove2me | solution 1 for QIT.State.sandwichedRenyiWeightedTraceFamily_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:34:41.745415+00:00
-- url     : https://prove2.me/submissions/3ba7ac52-10a0-48b3-9f76-168a745ace41

import Definitions.hex_65.hex_05.Def_QIT_Information_Renyi_RenyiDPI_HighAlpha
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_31.hex_d6.Thm_QIT_cMatrixPosDefComplexPower_affine_differentiable
import Theorems.hex_ea.hex_8b.Thm_QIT_cMatrixPosDefComplexPower_differentiable
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State

open RenyiDPI.Statement





































































private theorem matrixPath_mul_differentiable
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {M : ℂ → Matrix m n ℂ} {N : ℂ → Matrix n p ℂ}
    (hM : Differentiable ℂ M) (hN : Differentiable ℂ N) :
    Differentiable ℂ fun z : ℂ => M z * N z := by
  change Differentiable ℂ fun z : ℂ => fun i j => (M z * N z) i j
  exact differentiable_pi.2 fun i =>
    differentiable_pi.2 fun j => by
      simp only [Matrix.mul_apply]
      change Differentiable ℂ fun z : ℂ => ∑ k, M z i k * N z k j
      have hsum : Differentiable ℂ
          (∑ k, fun z : ℂ => M z i k * N z k j) :=
        Differentiable.sum (u := Finset.univ)
        (A := fun k z => M z i k * N z k j)
        (fun k _ =>
          (differentiable_pi.mp (differentiable_pi.mp hM i) k).mul
            (differentiable_pi.mp (differentiable_pi.mp hN k) j))
      convert hsum using 1
      ext z
      simp



private theorem matrixMap_ofKraus_path_differentiable
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    {Xpath : ℂ → CMatrix a} (hX : Differentiable ℂ Xpath) :
    Differentiable ℂ fun z : ℂ => MatrixMap.ofKraus K (Xpath z) := by
  change Differentiable ℂ fun z : ℂ => fun i j => (MatrixMap.ofKraus K (Xpath z)) i j
  apply differentiable_pi.2
  intro i
  apply differentiable_pi.2
  intro j
  unfold MatrixMap.ofKraus
  change Differentiable ℂ fun z : ℂ =>
    (∑ k, K k * Xpath z * Matrix.conjTranspose (K k)) i j
  simp only [Matrix.sum_apply]
  change Differentiable ℂ fun z : ℂ =>
    ∑ k, (K k * Xpath z * Matrix.conjTranspose (K k)) i j
  have hsum : Differentiable ℂ
      (∑ k, fun z : ℂ => (K k * Xpath z * Matrix.conjTranspose (K k)) i j) :=
    Differentiable.sum (u := Finset.univ)
    (A := fun k z => (K k * Xpath z * Matrix.conjTranspose (K k)) i j)
    (fun k _ => by
      have hterm : Differentiable ℂ fun z : ℂ =>
          K k * Xpath z * Matrix.conjTranspose (K k) :=
        matrixPath_mul_differentiable
          (matrixPath_mul_differentiable (differentiable_const (c := K k)) hX)
          (differentiable_const (c := Matrix.conjTranspose (K k)))
      exact differentiable_pi.mp (differentiable_pi.mp hterm i) j)
  convert hsum using 1
  ext z
  simp

private theorem matrix_trace_path_differentiable
    {n : Type*} [Fintype n] {M : ℂ → CMatrix n}
    (hM : Differentiable ℂ M) :
    Differentiable ℂ fun z : ℂ => (M z).trace := by
  unfold Matrix.trace
  change Differentiable ℂ fun z : ℂ => ∑ i, M z i i
  have hsum : Differentiable ℂ (∑ i, fun z : ℂ => M z i i) :=
    Differentiable.sum (u := Finset.univ)
    (A := fun i z => M z i i)
    (fun i _ => differentiable_pi.mp (differentiable_pi.mp hM i) i)
  convert hsum using 1
  ext z
  simp









































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness













































































































































































end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

open QIT
open QIT.State

open RenyiDPI.Statement

theorem solution
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (Apath : ℂ → CMatrix a) (Bpath : ℂ → CMatrix b)
    (hApath : Differentiable ℂ Apath) (hBpath : Differentiable ℂ Bpath) :
    Differentiable ℂ
      (sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K Apath Bpath) := by
  let Tfun : ℂ → CMatrix b := fun z => cMatrixPosDefComplexPower τ.matrix hτ z
  let Sfun : ℂ → CMatrix a := fun z => cMatrixPosDefComplexPower σ.matrix hσ (-z)
  have hT : Differentiable ℂ Tfun := by
    simpa [Tfun] using cMatrixPosDefComplexPower_differentiable hτ
  have hS : Differentiable ℂ Sfun := by
    have hraw := cMatrixPosDefComplexPower_affine_differentiable hσ (-1 : ℂ) 0
    convert hraw using 2
    ext z i
    simp [Sfun]
  have hinner : Differentiable ℂ fun z : ℂ => Sfun z * Apath z * Sfun z :=
    matrixPath_mul_differentiable (matrixPath_mul_differentiable hS hApath) hS
  have hkraus :
      Differentiable ℂ fun z : ℂ =>
        MatrixMap.ofKraus K (Sfun z * Apath z * Sfun z) :=
    matrixMap_ofKraus_path_differentiable K hinner
  have hweighted : Differentiable ℂ fun z : ℂ =>
      Tfun z * MatrixMap.ofKraus K (Sfun z * Apath z * Sfun z) * Tfun z :=
    matrixPath_mul_differentiable (matrixPath_mul_differentiable hT hkraus) hT
  have hpair : Differentiable ℂ fun z : ℂ =>
      (Tfun z * MatrixMap.ofKraus K (Sfun z * Apath z * Sfun z) * Tfun z) *
        Bpath z :=
    matrixPath_mul_differentiable hweighted hBpath
  have htrace : Differentiable ℂ fun z : ℂ =>
      ((Tfun z * MatrixMap.ofKraus K (Sfun z * Apath z * Sfun z) * Tfun z) *
        Bpath z).trace :=
    matrix_trace_path_differentiable hpair
  simpa [sandwichedRenyiWeightedTraceFamily, sandwichedRenyiWeightedMapComplex,
    Tfun, Sfun] using htrace

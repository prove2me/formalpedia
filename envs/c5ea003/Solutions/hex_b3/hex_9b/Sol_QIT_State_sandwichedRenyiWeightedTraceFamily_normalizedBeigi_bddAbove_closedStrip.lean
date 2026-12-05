-- Prove2me | solution 1 for QIT.State.sandwichedRenyiWeightedTraceFamily_normalizedBeigi_bddAbove_closedStrip
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:36:29.455726+00:00
-- url     : https://prove2.me/submissions/7fa24104-976e-46e1-a6b6-320b81892ece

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
import Theorems.hex_ed.hex_bf.Thm_QIT_State_cMatrixPosDefComplexPower_l2OperatorNorm_eq_re
import Theorems.hex_df.hex_eb.Thm_QIT_State_sandwichedRenyiBeigiDualPath_bddAbove_closedStrip
import Theorems.hex_7e.hex_33.Thm_QIT_State_sandwichedRenyiBeigiNormalizedInputPath_bddAbove_closedStrip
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





















































































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator

private theorem bddAbove_norm_mul_of_bddAbove
    {ι R : Type*} [SeminormedRing R] {s : Set ι} {f g : ι → R}
    (hf : BddAbove ((norm ∘ f) '' s))
    (hg : BddAbove ((norm ∘ g) '' s)) :
    BddAbove ((norm ∘ fun x => f x * g x) '' s) := by
  rcases hf with ⟨Cf, hCf⟩
  rcases hg with ⟨Cg, hCg⟩
  refine ⟨max (Cf * Cg) 0, ?_⟩
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  have hf_le : ‖f x‖ ≤ Cf := hCf ⟨x, hx, rfl⟩
  have hg_le : ‖g x‖ ≤ Cg := hCg ⟨x, hx, rfl⟩
  have hf_nonneg : 0 ≤ Cf := (norm_nonneg (f x)).trans hf_le
  have hprod : ‖f x‖ * ‖g x‖ ≤ Cf * Cg :=
    mul_le_mul hf_le hg_le (norm_nonneg (g x)) hf_nonneg
  calc
    ‖f x * g x‖ ≤ ‖f x‖ * ‖g x‖ := norm_mul_le _ _
    _ ≤ Cf * Cg := hprod
    _ ≤ max (Cf * Cg) 0 := le_max_left _ _



private theorem bddAbove_norm_linearMap_of_bddAbove
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Set ι} {f : ι → E} (L : E →ₗ[ℂ] F)
    (hf : BddAbove ((norm ∘ f) '' s)) :
    BddAbove ((norm ∘ fun x => L (f x)) '' s) := by
  rcases hf with ⟨C, hC⟩
  let C' : ℝ := max C 0
  let Lc : E →L[ℂ] F := LinearMap.toContinuousLinearMap L
  refine ⟨‖Lc‖ * C', ?_⟩
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  have hf_le_C : ‖f x‖ ≤ C := hC ⟨x, hx, rfl⟩
  have hf_le : ‖f x‖ ≤ C' := hf_le_C.trans (le_max_left C 0)
  have hL : ‖L (f x)‖ ≤ ‖Lc‖ * ‖f x‖ := by
    simpa [Lc, LinearMap.coe_toContinuousLinearMap] using Lc.le_opNorm (f x)
  exact hL.trans (mul_le_mul_of_nonneg_left hf_le (norm_nonneg Lc))



private theorem cMatrixPosDefComplexPower_l2OperatorNorm_bddAbove_of_affine_re_mem_Icc
    {A : CMatrix a} (hA : A.PosDef) (m c l u : ℝ) :
    BddAbove ((norm ∘
      (fun z : ℂ => cMatrixPosDefComplexPower A hA (((m : ℂ) * z + (c : ℂ))))) ''
      (Complex.re ⁻¹' Set.Icc l u)) := by
  let g : ℝ → ℝ := fun t =>
    ‖cMatrixPosDefComplexPower A hA (((m * t + c : ℝ) : ℂ))‖
  have hgcont : Continuous g := by
    have hcpow : Continuous fun t : ℝ =>
        cMatrixPosDefComplexPower A hA (((m * t + c : ℝ) : ℂ)) := by
      have hd := cMatrixPosDefComplexPower_differentiable hA
      exact hd.continuous.comp (by fun_prop)
    simpa [g] using hcpow.norm
  have hbddg : BddAbove (g '' Set.Icc l u) :=
    isCompact_Icc.bddAbove_image hgcont.continuousOn
  rcases hbddg with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro y hy
  rcases hy with ⟨z, hz, rfl⟩
  have harg_re : (((m : ℂ) * z + (c : ℂ))).re = m * z.re + c := by
    simp [Complex.mul_re]
  have hnorm :=
    cMatrixPosDefComplexPower_l2OperatorNorm_eq_re hA (((m : ℂ) * z + (c : ℂ)))
  calc
    ‖cMatrixPosDefComplexPower A hA (((m : ℂ) * z + (c : ℂ)))‖ =
        g z.re := by
          rw [hnorm]
          simp [g, harg_re]
    _ ≤ C := hC ⟨z.re, hz, rfl⟩







private theorem cMatrixPosDefComplexPower_bddAbove_neg_half_closedStrip
    {A : CMatrix a} (hA : A.PosDef) :
    BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (-(w / 2))) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  change BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (-(w / 2))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1))
  let m : ℝ := -(1 / 2)
  have hraw :
      BddAbove ((norm ∘ fun w : ℂ =>
        cMatrixPosDefComplexPower A hA (((m : ℂ) * w + (0 : ℂ)))) ''
        (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1)) :=
    cMatrixPosDefComplexPower_l2OperatorNorm_bddAbove_of_affine_re_mem_Icc
      (A := A) hA (m := m) (c := 0) (l := 0) (u := 1)
  rcases hraw with ⟨D, hD⟩
  refine ⟨D, ?_⟩
  intro y hy
  rcases hy with ⟨w, hw, rfl⟩
  have harg : -(w / 2) = ((m : ℂ) * w + (0 : ℂ)) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    calc
      -(w / 2) = -((1 / 2 : ℂ) * w) := by ring
      _ = ((m : ℂ) * w + (0 : ℂ)) := by
            simp [m, hhalf, neg_mul]
  have hle := hD ⟨w, hw, rfl⟩
  simpa [Function.comp_def, harg] using hle

private theorem cMatrixPosDefComplexPower_bddAbove_pos_half_closedStrip
    {A : CMatrix a} (hA : A.PosDef) :
    BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (w / 2)) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  change BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (w / 2)) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1))
  let m : ℝ := 1 / 2
  have hraw : BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (((m : ℂ) * w + (0 : ℂ)))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1)) :=
    cMatrixPosDefComplexPower_l2OperatorNorm_bddAbove_of_affine_re_mem_Icc
      (A := A) hA (m := m) (c := 0) (l := 0) (u := 1)
  rcases hraw with ⟨D, hD⟩
  refine ⟨D, ?_⟩
  intro y hy
  rcases hy with ⟨w, hw, rfl⟩
  have harg : w / 2 = ((m : ℂ) * w + (0 : ℂ)) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    calc
      w / 2 = (1 / 2 : ℂ) * w := by ring
      _ = ((m : ℂ) * w + (0 : ℂ)) := by
            simp [m, hhalf]
  have hle := hD ⟨w, hw, rfl⟩
  simpa [Function.comp_def, harg] using hle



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





















































































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint







open scoped Matrix.Norms.L2Operator

theorem solution
    (σ : State a) (hσ : σ.matrix.PosDef)
    (τ : State b) (hτ : τ.matrix.PosDef)
    {κ : Type*} [Fintype κ] (K : κ → Matrix b a ℂ)
    (A : CMatrix a) (hA : A.PosDef)
    (B : CMatrix b) (hB : B.PosDef)
    (α q C : ℝ) :
    BddAbove
      ((norm ∘
        (fun w : ℂ =>
          sandwichedRenyiWeightedTraceFamily σ hσ τ hτ K
            (sandwichedRenyiBeigiNormalizedInputPath A hA α C)
            (sandwichedRenyiBeigiDualPath B hB q) (-(w / 2)))) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  let s : Set ℂ := Complex.HadamardThreeLines.verticalClosedStrip 0 1
  let Tpath : ℂ → CMatrix b := fun w =>
    cMatrixPosDefComplexPower τ.matrix hτ (-(w / 2))
  let Spath : ℂ → CMatrix a := fun w =>
    cMatrixPosDefComplexPower σ.matrix hσ (w / 2)
  let Apath : ℂ → CMatrix a := fun w =>
    sandwichedRenyiBeigiNormalizedInputPath A hA α C (-(w / 2))
  let Bpath : ℂ → CMatrix b := fun w =>
    sandwichedRenyiBeigiDualPath B hB q (-(w / 2))
  have hT : BddAbove ((norm ∘ Tpath) '' s) := by
    simpa [s, Tpath] using
      cMatrixPosDefComplexPower_bddAbove_neg_half_closedStrip hτ
  have hS : BddAbove ((norm ∘ Spath) '' s) := by
    simpa [s, Spath] using
      cMatrixPosDefComplexPower_bddAbove_pos_half_closedStrip hσ
  have hApath : BddAbove ((norm ∘ Apath) '' s) := by
    simpa [s, Apath] using
      sandwichedRenyiBeigiNormalizedInputPath_bddAbove_closedStrip hA α C
  have hBpath : BddAbove ((norm ∘ Bpath) '' s) := by
    simpa [s, Bpath] using
      sandwichedRenyiBeigiDualPath_bddAbove_closedStrip hB q
  have hSA : BddAbove ((norm ∘ fun w : ℂ => Spath w * Apath w) '' s) :=
    bddAbove_norm_mul_of_bddAbove hS hApath
  have hSAS : BddAbove ((norm ∘ fun w : ℂ => Spath w * Apath w * Spath w) '' s) :=
    bddAbove_norm_mul_of_bddAbove hSA hS
  have hK : BddAbove
      ((norm ∘ fun w : ℂ => MatrixMap.ofKraus K (Spath w * Apath w * Spath w)) ''
        s) :=
    bddAbove_norm_linearMap_of_bddAbove (MatrixMap.ofKraus K) hSAS
  have hTK : BddAbove
      ((norm ∘ fun w : ℂ => Tpath w *
        MatrixMap.ofKraus K (Spath w * Apath w * Spath w)) '' s) :=
    bddAbove_norm_mul_of_bddAbove hT hK
  have hTKT : BddAbove
      ((norm ∘ fun w : ℂ => Tpath w *
        MatrixMap.ofKraus K (Spath w * Apath w * Spath w) * Tpath w) '' s) :=
    bddAbove_norm_mul_of_bddAbove hTK hT
  have hPair : BddAbove
      ((norm ∘ fun w : ℂ =>
        (Tpath w * MatrixMap.ofKraus K (Spath w * Apath w * Spath w) *
          Tpath w) * Bpath w) '' s) :=
    bddAbove_norm_mul_of_bddAbove hTKT hBpath
  have hTrace : BddAbove
      ((norm ∘ fun w : ℂ =>
        (Matrix.traceLinearMap b ℂ ℂ)
          ((Tpath w * MatrixMap.ofKraus K (Spath w * Apath w * Spath w) *
            Tpath w) * Bpath w)) '' s) :=
    bddAbove_norm_linearMap_of_bddAbove (Matrix.traceLinearMap b ℂ ℂ) hPair
  simpa [s, Tpath, Spath, Apath, Bpath,
    sandwichedRenyiWeightedTraceFamily, sandwichedRenyiWeightedMapComplex,
    Matrix.mul_assoc] using hTrace

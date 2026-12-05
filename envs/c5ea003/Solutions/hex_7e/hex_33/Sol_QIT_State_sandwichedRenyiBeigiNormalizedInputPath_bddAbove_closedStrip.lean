-- Prove2me | solution 1 for QIT.State.sandwichedRenyiBeigiNormalizedInputPath_bddAbove_closedStrip
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:35:48.837719+00:00
-- url     : https://prove2.me/submissions/96dd7485-f426-4a9f-830f-25bcdca5eb29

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



private theorem bddAbove_norm_smul_of_bddAbove
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set ι} {c : ι → ℂ} {f : ι → E}
    (hc : BddAbove ((norm ∘ c) '' s))
    (hf : BddAbove ((norm ∘ f) '' s)) :
    BddAbove ((norm ∘ fun x => c x • f x) '' s) := by
  rcases hc with ⟨Cc, hCc⟩
  rcases hf with ⟨Cf, hCf⟩
  refine ⟨max (Cc * Cf) 0, ?_⟩
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  have hc_le : ‖c x‖ ≤ Cc := hCc ⟨x, hx, rfl⟩
  have hf_le : ‖f x‖ ≤ Cf := hCf ⟨x, hx, rfl⟩
  have hc_nonneg : 0 ≤ Cc := (norm_nonneg (c x)).trans hc_le
  have hprod : ‖c x‖ * ‖f x‖ ≤ Cc * Cf :=
    mul_le_mul hc_le hf_le (norm_nonneg (f x)) hc_nonneg
  calc
    ‖c x • f x‖ = ‖c x‖ * ‖f x‖ := norm_smul _ _
    _ ≤ Cc * Cf := hprod
    _ ≤ max (Cc * Cf) 0 := le_max_left _ _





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

private theorem complex_exp_affine_norm_bddAbove_of_re_mem_Icc
    (m c C l u : ℝ) :
    BddAbove ((norm ∘
      (fun z : ℂ =>
        Complex.exp (((1 : ℂ) - ((m : ℂ) * z + (c : ℂ))) *
          ((Real.log C : ℝ) : ℂ)))) ''
      (Complex.re ⁻¹' Set.Icc l u)) := by
  let g : ℝ → ℝ := fun t =>
    ‖Complex.exp (((1 : ℂ) - (((m * t + c : ℝ) : ℂ))) *
      ((Real.log C : ℝ) : ℂ))‖
  have hgcont : Continuous g := by
    simpa [g] using
      ((Complex.continuous_exp.comp (by fun_prop : Continuous fun t : ℝ =>
        ((1 : ℂ) - (((m * t + c : ℝ) : ℂ))) *
          ((Real.log C : ℝ) : ℂ))).norm)
  have hbddg : BddAbove (g '' Set.Icc l u) :=
    isCompact_Icc.bddAbove_image hgcont.continuousOn
  rcases hbddg with ⟨D, hD⟩
  refine ⟨D, ?_⟩
  intro y hy
  rcases hy with ⟨z, hz, rfl⟩
  have harg_re : (((m : ℂ) * z + (c : ℂ))).re = m * z.re + c := by
    simp [Complex.mul_re]
  have hnorm :
      ‖Complex.exp (((1 : ℂ) - ((m : ℂ) * z + (c : ℂ))) *
          ((Real.log C : ℝ) : ℂ))‖ =
        g z.re := by
    simp [g, harg_re, Complex.norm_exp, Complex.mul_re]
  calc
    ‖Complex.exp (((1 : ℂ) - ((m : ℂ) * z + (c : ℂ))) *
        ((Real.log C : ℝ) : ℂ))‖ = g z.re := hnorm
    _ ≤ D := hD ⟨z.re, hz, rfl⟩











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
    {A : CMatrix a} (hA : A.PosDef) (α C : ℝ) :
    BddAbove ((norm ∘ fun w : ℂ =>
      sandwichedRenyiBeigiNormalizedInputPath A hA α C (-(w / 2))) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  change BddAbove ((norm ∘ fun w : ℂ =>
      sandwichedRenyiBeigiNormalizedInputPath A hA α C (-(w / 2))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1))
  have hscalar : BddAbove ((norm ∘ fun w : ℂ =>
      Complex.exp (((1 : ℂ) - (((-α : ℝ) : ℂ) * w + (α : ℂ))) *
        ((Real.log C : ℝ) : ℂ))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1)) :=
    complex_exp_affine_norm_bddAbove_of_re_mem_Icc (-α) α C 0 1
  have hpow : BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower A hA (((-α : ℝ) : ℂ) * w + (α : ℂ))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1)) :=
    cMatrixPosDefComplexPower_l2OperatorNorm_bddAbove_of_affine_re_mem_Icc
      hA (-α) α 0 1
  have h := bddAbove_norm_smul_of_bddAbove
    (s := Complex.re ⁻¹' Set.Icc (0 : ℝ) 1) hscalar hpow
  convert h using 6
  ext w
  simp [sandwichedRenyiBeigiNormalizedInputPath]
  ring_nf

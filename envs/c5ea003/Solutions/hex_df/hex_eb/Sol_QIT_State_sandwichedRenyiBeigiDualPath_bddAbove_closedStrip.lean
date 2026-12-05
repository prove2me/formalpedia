-- Prove2me | solution 1 for QIT.State.sandwichedRenyiBeigiDualPath_bddAbove_closedStrip
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:35:48.912003+00:00
-- url     : https://prove2.me/submissions/d4eed82d-abf5-40bc-97a2-790e56f07011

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
    {B : CMatrix b} (hB : B.PosDef) (q : ℝ) :
    BddAbove ((norm ∘ fun w : ℂ =>
      sandwichedRenyiBeigiDualPath B hB q (-(w / 2))) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
  change BddAbove ((norm ∘ fun w : ℂ =>
      sandwichedRenyiBeigiDualPath B hB q (-(w / 2))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1))
  have hraw : BddAbove ((norm ∘ fun w : ℂ =>
      cMatrixPosDefComplexPower B hB (((q : ℂ) * w + (0 : ℂ)))) ''
      (Complex.re ⁻¹' Set.Icc (0 : ℝ) 1)) :=
    cMatrixPosDefComplexPower_l2OperatorNorm_bddAbove_of_affine_re_mem_Icc
      hB q 0 0 1
  rcases hraw with ⟨D, hD⟩
  refine ⟨D, ?_⟩
  intro y hy
  rcases hy with ⟨w, hw, rfl⟩
  have harg : -(2 * (q : ℂ) * (-(w / 2))) = (q : ℂ) * w + 0 := by
    ring_nf
  have hle := hD ⟨w, hw, rfl⟩
  unfold sandwichedRenyiBeigiDualPath
  change ‖cMatrixPosDefComplexPower B hB (-(2 * (q : ℂ) * (-(w / 2))))‖ ≤ D
  rw [harg]
  simpa [Function.comp_def] using hle

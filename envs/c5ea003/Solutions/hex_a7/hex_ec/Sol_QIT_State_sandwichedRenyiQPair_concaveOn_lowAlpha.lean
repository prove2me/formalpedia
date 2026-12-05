-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQPair_concaveOn_lowAlpha
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:53:42.273131+00:00
-- url     : https://prove2.me/submissions/6d014d85-7815-411c-9911-526e4730b598

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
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
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_d4.hex_10.Thm_QIT_State_sandwichedRenyiQ_jointConcave_lowAlpha
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Frank--Lieb variational representation

Epstein/Frank--Lieb variational objectives and value-set machinery for the
low-alpha sandwiched Renyi route.
-/


open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]






















omit [Fintype a] [DecidableEq a] in
/-- The local complex-scalar matrix convex-combination notation agrees with
the ambient real vector-space convex combination. -/
theorem cMatrixConvexCombination_eq_real_smul
    (t : ℝ) (A B : CMatrix a) :
    cMatrixConvexCombination t A B = t • A + (1 - t) • B := by
  ext i j
  simp [cMatrixConvexCombination]

























































end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/

section

open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



namespace State

open RenyiDPI.Statement

















































































































































































































































omit [Fintype a] [DecidableEq a] in
theorem sandwichedRenyiQPSDDomain_convex :
    Convex ℝ (sandwichedRenyiQPSDDomain (a := a)) := by
  intro x hx y hy s t hs ht hst
  constructor
  · have hρ :
        (s • x.1 + t • y.1 : CMatrix a).PosSemidef :=
      Matrix.PosSemidef.add
        (Matrix.PosSemidef.smul hx.1 hs)
        (Matrix.PosSemidef.smul hy.1 ht)
    simpa [sandwichedRenyiQPSDDomain] using hρ
  · have hσ :
        (s • x.2 + t • y.2 : CMatrix a).PosSemidef :=
      Matrix.PosSemidef.add
        (Matrix.PosSemidef.smul hx.2 hs)
        (Matrix.PosSemidef.smul hy.2 ht)
    simpa [sandwichedRenyiQPSDDomain] using hσ









































































end State

end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



open QIT
open QIT.State

open RenyiDPI.Statement

theorem solution
    [Nonempty a] {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    ConcaveOn ℝ (sandwichedRenyiQPSDDomain (a := a))
      (sandwichedRenyiQPair (a := a) α) := by
  refine ⟨sandwichedRenyiQPSDDomain_convex (a := a), ?_⟩
  intro x hx y hy s t hs ht hst
  have ht_eq : t = 1 - s := by linarith
  subst t
  have hs_le : s ≤ 1 := by linarith
  have hmixρ :
      (s • x.1 + (1 - s) • y.1 : CMatrix a).PosSemidef :=
    Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul hx.1 hs)
      (Matrix.PosSemidef.smul hy.1 (sub_nonneg.mpr hs_le))
  have hmixσ :
      (s • x.2 + (1 - s) • y.2 : CMatrix a).PosSemidef :=
    Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul hx.2 hs)
      (Matrix.PosSemidef.smul hy.2 (sub_nonneg.mpr hs_le))
  have hconc :=
    sandwichedRenyiQ_jointConcave_lowAlpha
      (a := a) (ρ₁ := x.1) (ρ₂ := y.1) (σ₁ := x.2) (σ₂ := y.2)
      hx.1 hy.1 hx.2 hy.2 hα_half hα_lt_one hs hs_le
  simpa [sandwichedRenyiQPair, sandwichedRenyiQPSDDomain, hx.1, hx.2,
    hy.1, hy.2, hmixρ, hmixσ, cMatrixConvexCombination_eq_real_smul,
    smul_eq_mul, Complex.real_smul, add_comm, add_left_comm, add_assoc] using hconc

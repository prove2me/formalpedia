-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_dataProcessing_channel_reference_half_of_trace_pos
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:49:16.017595+00:00
-- url     : https://prove2.me/submissions/aa266f5d-3d9f-472b-a77d-9b9af03297f4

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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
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
import Theorems.hex_cf.hex_28.Thm_QIT_State_sandwichedRenyiInner_psdTracePower_half_eq_fidelity
import Theorems.hex_b5.hex_ab.Thm_QIT_State_sandwichedRenyiQ_real_smul_reference_half
import Theorems.hex_35.hex_8f.Thm_QIT_State_squaredFidelity_le_applyState_squaredFidelity
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# Finite-dimensional states

Density states are positive semidefinite complex matrices with trace one.
Product states are represented by Kronecker products, matching tensor-product
state notation in the source material [Tomamichel2015FiniteResources,
prelim.tex:38-43], product-state usage in [Wilde2011Qst,
qit-notes.tex:7294-7299], and IID factorization in [Wilde2011Qst,
qit-notes.tex:1888-1920].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section



namespace State

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]



/-- A normalized finite-dimensional state has a nonempty index type. -/
theorem nonempty (rho : State a) : Nonempty a := by
  classical
  by_contra h
  haveI : IsEmpty a := not_nonempty_iff.mp h
  have htrace := rho.trace_eq_one
  simp [Matrix.trace] at htrace































/-! The identity tensor matrix is a state-level building block used by
conditional entropy definitions. -/



















variable [Fintype c] [DecidableEq c]

































end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/












/-!
# Trace distance

The trace norm (Schatten 1-norm) ‖M‖₁ = Tr √(Mᴴ M), trace distance,
and normalized trace distance API for finite-dimensional matrices and density
states. The source gate is registered under
`m5-trace-norm-definition-and-singular-values` and
`m5-trace-distance-definition-and-bounds`.

This module intentionally records only locally provable facts. Spectral trace
norm formulas, triangle inequalities, state upper bounds, and Fuchs-van de
Graaf remain downstream proof obligations.
-/

section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Matrix

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]







/-- The trace norm is nonnegative. -/
theorem traceNorm_nonneg (M : CMatrix a) : 0 ≤ traceNorm M := by
  rw [traceNorm]
  have h : 0 ≤ (psdSqrt (Matrix.conjTranspose M * M)).trace :=
    Matrix.PosSemidef.trace_nonneg (psdSqrt_pos (Matrix.conjTranspose M * M))
  have hre := (Complex.nonneg_iff.mp h).1
  simpa using hre































namespace State





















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
# Quantum fidelity

Root fidelity in the closed form F(ρ,σ) = ‖√ρ √σ‖₁, using the local
`State.sqrtMatrix` and the trace norm from `QIT.States.TraceNorm.Distance`. This module
also records the squared-fidelity convention F(ρ,σ)^2 used by the
Wilde/Tomamichel Uhlmann route. The squared API is only a convention layer; it
does not prove Uhlmann's theorem, Fuchs-van de Graaf, monotonicity, symmetry, or
spectral trace-norm facts.
-/

section

open scoped ComplexOrder MatrixOrder

open Matrix

namespace QIT

universe u

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]





/-- Fidelity is nonnegative at the current trace-norm/root-fidelity layer. -/
theorem State.fidelity_nonneg (ρ σ : State a) : 0 ≤ ρ.fidelity σ :=
  traceNorm_nonneg (ρ.sqrtMatrix * σ.sqrtMatrix)













end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Quantum Renyi divergences

Petz and sandwiched Renyi divergences defined via `CFC.rpow`, plus their
tensor-power additivity under `State.prod` (Kronecker product). This is the
FQAEP engine layer — the Renyi family is the workhorse of the finite-N AEP
and one-shot decoupling bounds.

The definitions expose positive-definite input witnesses and order-domain
witnesses `0 < α`, `α ≠ 1` as API preconditions. The witnesses are not
computationally used by `CFC.rpow`, but they keep downstream theorem
statements aligned with the mathematical domain.
-/

section

open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

















namespace Classical



end Classical

namespace State



































































/-- The matrix-level `Q` functional specializes to the existing
`sandwichedRenyiInner` power trace on normalized states. -/
theorem sandwichedRenyiQ_eq_psdTracePower_inner
    (ρ σ : State a) (α : ℝ) :
    sandwichedRenyiQ ρ.matrix σ.matrix ρ.pos σ.pos α =
      psdTracePower (sandwichedRenyiInner ρ σ α)
        (sandwichedRenyiInner_posSemidef ρ σ α) α := by
  unfold sandwichedRenyiQ sandwichedRenyiInner psdTracePower
  rfl

























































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
# Frank--Lieb DPI assembly

Low- and high-alpha PSD-reference sandwiched Renyi data-processing assembly,
including the source-facing extended-real theorem.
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















/-! ### Source regularization surface for singular PSD references -/

theorem solution
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (htr : 0 < σ.trace.re) :
    sandwichedRenyiQ ρ.matrix σ ρ.pos hσ (1 / 2 : ℝ) ≤
      sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
        (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) (1 / 2 : ℝ) := by
  classical
  letI : Nonempty a := ρ.nonempty
  let lambda : ℝ := (σ.trace.re)⁻¹
  have hlambda_pos : 0 < lambda := inv_pos.mpr htr
  let σ₀ : State a := stateOfPSDReference σ hσ htr
  have hmap :
      (Φ.applyState σ₀).matrix = lambda • Φ.map σ := by
    change Φ.map (lambda • σ : CMatrix a) = lambda • Φ.map σ
    change Φ.map (((lambda : ℝ) : ℂ) • σ) =
      (((lambda : ℝ) : ℂ) • Φ.map σ)
    simp [lambda]
  have hin_scale :
      sandwichedRenyiQ ρ.matrix σ₀.matrix ρ.pos σ₀.pos (1 / 2 : ℝ) =
        lambda ^ (1 / 2 : ℝ) *
          sandwichedRenyiQ ρ.matrix σ ρ.pos hσ (1 / 2 : ℝ) := by
    simpa [σ₀, lambda, stateOfPSDReference] using
      sandwichedRenyiQ_real_smul_reference_half ρ hσ hlambda_pos
  have hout_scale :
      sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.applyState σ₀).matrix
          (Φ.applyState ρ).pos (Φ.applyState σ₀).pos (1 / 2 : ℝ) =
        lambda ^ (1 / 2 : ℝ) *
          sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
            (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) (1 / 2 : ℝ) := by
    simpa [hmap, sandwichedRenyiQ] using
      sandwichedRenyiQ_real_smul_reference_half
        (Φ.applyState ρ) (Φ.mapsPositive σ hσ) hlambda_pos
  have hfid_sq := State.squaredFidelity_le_applyState_squaredFidelity Φ ρ σ₀
  have hfid :
      ρ.fidelity σ₀ ≤ (Φ.applyState ρ).fidelity (Φ.applyState σ₀) := by
    rw [State.squaredFidelity_eq_fidelity_sq,
      State.squaredFidelity_eq_fidelity_sq] at hfid_sq
    exact (sq_le_sq₀ (State.fidelity_nonneg ρ σ₀)
      (State.fidelity_nonneg (Φ.applyState ρ) (Φ.applyState σ₀))).mp hfid_sq
  have hQ_state :
      sandwichedRenyiQ ρ.matrix σ₀.matrix ρ.pos σ₀.pos (1 / 2 : ℝ) ≤
        sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.applyState σ₀).matrix
          (Φ.applyState ρ).pos (Φ.applyState σ₀).pos (1 / 2 : ℝ) := by
    rw [sandwichedRenyiQ_eq_psdTracePower_inner,
      sandwichedRenyiInner_psdTracePower_half_eq_fidelity,
      sandwichedRenyiQ_eq_psdTracePower_inner,
      sandwichedRenyiInner_psdTracePower_half_eq_fidelity]
    exact hfid
  have hscaled :
      lambda ^ (1 / 2 : ℝ) *
          sandwichedRenyiQ ρ.matrix σ ρ.pos hσ (1 / 2 : ℝ) ≤
        lambda ^ (1 / 2 : ℝ) *
          sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
            (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) (1 / 2 : ℝ) := by
    calc
      lambda ^ (1 / 2 : ℝ) *
          sandwichedRenyiQ ρ.matrix σ ρ.pos hσ (1 / 2 : ℝ) =
          sandwichedRenyiQ ρ.matrix σ₀.matrix ρ.pos σ₀.pos (1 / 2 : ℝ) := hin_scale.symm
      _ ≤ sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.applyState σ₀).matrix
          (Φ.applyState ρ).pos (Φ.applyState σ₀).pos (1 / 2 : ℝ) := hQ_state
      _ = lambda ^ (1 / 2 : ℝ) *
          sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
            (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) (1 / 2 : ℝ) := hout_scale
  exact le_of_mul_le_mul_left hscaled
    (Real.rpow_pos_of_pos hlambda_pos (1 / 2 : ℝ))

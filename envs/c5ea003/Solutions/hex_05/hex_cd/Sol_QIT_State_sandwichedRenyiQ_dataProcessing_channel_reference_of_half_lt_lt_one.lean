-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_dataProcessing_channel_reference_of_half_lt_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:57:45.039345+00:00
-- url     : https://prove2.me/submissions/6cd92304-e7de-4760-89d7-a48228a26f00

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
import Theorems.hex_40.hex_a8.Thm_QIT_State_sandwichedRenyiQ_isometry_conj
import Theorems.hex_3b.hex_97.Thm_QIT_State_sandwichedRenyiQ_marginalA_ge_of_half_lt_lt_one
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
# Frank--Lieb DPI assembly

Low- and high-alpha PSD-reference sandwiched Renyi data-processing assembly,
including the source-facing extended-real theorem.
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









/-- Tracing the environment of the matrix-level Stinespring lift recovers the
Kraus map. -/
theorem partialTraceB_stinespringLiftMatrix
    {b : Type v} {κ : Type w} [Fintype b] [DecidableEq b]
    [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (X : CMatrix a) :
    partialTraceB (stinespringLiftMatrix K hTP X) = MatrixMap.ofKraus K X := by
  simpa [stinespringLiftMatrix] using
    MatrixMap.partialTraceB_krausStinespringIsometry K hTP X

/-- Stinespring isometry invariance of the PSD-friendly low-`α` `Q`
functional for a normalized state and an arbitrary PSD matrix reference.

This is the matrix-reference version of `sandwichedRenyiQ_stinespringLiftState`
and is the source-facing handoff needed before a full PSD-reference divergence
interface is introduced. -/
theorem sandwichedRenyiQ_stinespringLiftMatrix_reference
    {b : Type v} {κ : Type w} [Fintype b] [DecidableEq b]
    [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) {α : ℝ}
    (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    sandwichedRenyiQ
        (stinespringLiftState K hTP ρ).matrix
        (stinespringLiftMatrix K hTP σ)
        (stinespringLiftState K hTP ρ).pos
        (stinespringLiftMatrix_posSemidef K hTP hσ) α =
      sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α := by
  let V := MatrixMap.krausStinespringIsometry K hTP
  have hα_pos : 0 < α := by linarith
  have hs_pos : 0 < (1 - α) / (2 * α) := by
    exact div_pos (sub_pos.mpr hα_lt_one) (mul_pos two_pos hα_pos)
  simpa [stinespringLiftState, stinespringLiftMatrix, V] using
    sandwichedRenyiQ_isometry_conj
      (V := V.matrix) V.isometry ρ.pos hσ α hs_pos hα_pos



/-! ### Source regularization surface for singular PSD references -/





















































































































































































































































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
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/

section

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









/-- The output marginal of the Stinespring lift is the Kraus-map output. -/
theorem stinespringLiftState_marginalA_matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (ρ : State a) :
    ((stinespringLiftState K hTP ρ).marginalA).matrix =
      MatrixMap.ofKraus K ρ.matrix := by
  simpa [stinespringLiftState, State.marginalA] using
    MatrixMap.partialTraceB_krausStinespringIsometry K hTP ρ.matrix

/-- The output marginal of the Stinespring lift is the corresponding channel
output whenever the channel is represented by the same Kraus family. -/
theorem stinespringLiftState_marginalA_eq_applyState {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : κ → Matrix b a ℂ) (Φ : Channel a b)
    (hK : Φ.map = MatrixMap.ofKraus K)
    (hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K))
    (ρ : State a) :
    (stinespringLiftState K hTP ρ).marginalA = Φ.applyState ρ := by
  apply State.ext
  rw [stinespringLiftState_marginalA_matrix K hTP ρ]
  simp [Channel.applyState, hK]









































































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness













































































































































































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

theorem solution
    {b : Type v} [Fintype b] [DecidableEq b]
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (Φ : Channel a b)
    (α : ℝ) (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α ≤
      sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
        (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) α := by
  classical
  obtain ⟨K, hK⟩ :=
    MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive
  have hTP : MatrixMap.IsTracePreserving (MatrixMap.ofKraus K) := by
    rw [← hK]
    exact Φ.tracePreserving
  let ρL := stinespringLiftState K hTP ρ
  let σL : CMatrix (Prod b (a × b)) := stinespringLiftMatrix K hTP σ
  letI : Nonempty a := ρ.nonempty
  letI : Nonempty b := (Φ.applyState ρ).nonempty
  have hσL : σL.PosSemidef := by
    simpa [σL] using stinespringLiftMatrix_posSemidef K hTP hσ
  have hPT :
      sandwichedRenyiQ ρL.matrix σL ρL.pos hσL α ≤
        sandwichedRenyiQ (partialTraceB ρL.matrix) (partialTraceB σL)
          (partialTraceB_posSemidef ρL.pos) (partialTraceB_posSemidef hσL) α := by
    exact sandwichedRenyiQ_marginalA_ge_of_half_lt_lt_one
      (a := b) (b := a × b) (hρ := ρL.pos) (hσ := hσL)
      hα_half hα_lt_one
  have hIso :
      sandwichedRenyiQ ρL.matrix σL ρL.pos hσL α =
        sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α := by
    simpa [ρL, σL] using
      sandwichedRenyiQ_stinespringLiftMatrix_reference
        K hTP ρ hσ hα_half hα_lt_one
  have hρout : partialTraceB ρL.matrix = (Φ.applyState ρ).matrix := by
    have hstate := stinespringLiftState_marginalA_eq_applyState K Φ hK hTP ρ
    have hm := congrArg State.matrix hstate
    simpa [ρL, State.marginalA] using hm
  have hσout : partialTraceB σL = Φ.map σ := by
    simpa [σL, hK] using partialTraceB_stinespringLiftMatrix K hTP σ
  calc
    sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α =
        sandwichedRenyiQ ρL.matrix σL ρL.pos hσL α := hIso.symm
    _ ≤ sandwichedRenyiQ (partialTraceB ρL.matrix) (partialTraceB σL)
        (partialTraceB_posSemidef ρL.pos) (partialTraceB_posSemidef hσL) α := hPT
    _ = sandwichedRenyiQ (Φ.applyState ρ).matrix (Φ.map σ)
        (Φ.applyState ρ).pos (Φ.mapsPositive σ hσ) α := by
      simp [sandwichedRenyiQ, hρout, hσout]

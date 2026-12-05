-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_localRightUnitary_weightedAverage_ge
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:55:49.170312+00:00
-- url     : https://prove2.me/submissions/5942e51d-25e4-4059-8838-46c103553e39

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
import Theorems.hex_58.hex_58.Thm_QIT_State_sandwichedRenyiQ_finset_weightedAverage_ge_average_lowAlpha
import Theorems.hex_4b.hex_6e.Thm_QIT_State_sandwichedRenyiQ_unitary_conj
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/
















/-!
# Sandwiched Renyi DPI domain support

Finite/PSD domain APIs, interpolation kernels, MatrixMap support, classical
finite-channel power inequalities, and dual-parameter algebra.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

section ComplexInterpolation











end ComplexInterpolation



































namespace MatrixMap

section L2OperatorEndpoint

open scoped Matrix.Norms.L2Operator





















end L2OperatorEndpoint





















end MatrixMap

section ClassicalPower

variable {ι : Type*} [Fintype ι]















end ClassicalPower

namespace Classical









end Classical

namespace State























/-- The low-`α` `Q` functional is invariant under unitary conjugation on the
right tensor factor. -/
theorem sandwichedRenyiQ_localRightUnitary_conj
    {ρ σ : CMatrix (Prod a b)}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (U : Matrix.unitaryGroup b ℂ) (α : ℝ)
    (hs_nonneg : 0 ≤ (1 - α) / (2 * α)) (hα_nonneg : 0 ≤ α) :
    sandwichedRenyiQ
        ((localRightUnitary (a := a) U : CMatrix (Prod a b)) * ρ *
          star (localRightUnitary (a := a) U : CMatrix (Prod a b)))
        ((localRightUnitary (a := a) U : CMatrix (Prod a b)) * σ *
          star (localRightUnitary (a := a) U : CMatrix (Prod a b)))
        (by
          simpa using
            posSemidef_unitary_conj hρ (localRightUnitary (a := a) U)⁻¹)
        (by
          simpa using
            posSemidef_unitary_conj hσ (localRightUnitary (a := a) U)⁻¹)
        α =
      sandwichedRenyiQ ρ σ hρ hσ α :=
  sandwichedRenyiQ_unitary_conj hρ hσ (localRightUnitary (a := a) U)
    α hs_nonneg hα_nonneg

end State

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











































































































































































































































theorem sandwichedRenyiQPair_eq {ρ σ : CMatrix a}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (α : ℝ) :
    sandwichedRenyiQPair (a := a) α (ρ, σ) =
      sandwichedRenyiQ ρ σ hρ hσ α := by
  classical
  simp [sandwichedRenyiQPair, hρ, hσ]















































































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
    {b : Type v} [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (U : ι → Matrix.unitaryGroup b ℂ)
    {ρ σ : CMatrix (Prod a b)}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i)
    (hw_sum : ∑ i ∈ s, w i = 1) :
    sandwichedRenyiQ ρ σ hρ hσ α ≤
      sandwichedRenyiQ
        (∑ i ∈ s, (w i : ℂ) •
          ((localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * ρ *
            star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b))))
        (∑ i ∈ s, (w i : ℂ) •
          ((localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * σ *
            star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b))))
        (cMatrix_finset_weightedSum_posSemidef s w
          (fun i =>
            (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * ρ *
              star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))
          (by
            intro i _
            simpa using
              posSemidef_unitary_conj hρ (localRightUnitary (a := a) (U i))⁻¹)
          hw_nonneg)
        (cMatrix_finset_weightedSum_posSemidef s w
          (fun i =>
            (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * σ *
              star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))
          (by
            intro i _
            simpa using
              posSemidef_unitary_conj hσ (localRightUnitary (a := a) (U i))⁻¹)
          hw_nonneg)
        α := by
  classical
  let ρU : ι → CMatrix (Prod a b) := fun i =>
    (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * ρ *
      star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b))
  let σU : ι → CMatrix (Prod a b) := fun i =>
    (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * σ *
      star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b))
  have hρU : ∀ i ∈ s, (ρU i).PosSemidef := by
    intro i hi
    simpa [ρU] using
      posSemidef_unitary_conj hρ (localRightUnitary (a := a) (U i))⁻¹
  have hσU : ∀ i ∈ s, (σU i).PosSemidef := by
    intro i hi
    simpa [σU] using
      posSemidef_unitary_conj hσ (localRightUnitary (a := a) (U i))⁻¹
  have hα_pos : 0 < α := by linarith
  have hα_nonneg : 0 ≤ α := le_of_lt hα_pos
  have hs_nonneg : 0 ≤ (1 - α) / (2 * α) := by
    have hnum : 0 ≤ 1 - α := le_of_lt (sub_pos.mpr hα_lt_one)
    have hden : 0 ≤ 2 * α := by positivity
    exact div_nonneg hnum hden
  have hterm :
      ∀ i ∈ s,
        sandwichedRenyiQPair (a := Prod a b) α (ρU i, σU i) =
          sandwichedRenyiQ ρ σ hρ hσ α := by
    intro i hi
    calc
      sandwichedRenyiQPair (a := Prod a b) α (ρU i, σU i) =
          sandwichedRenyiQ (ρU i) (σU i) (hρU i hi) (hσU i hi) α := by
            rw [sandwichedRenyiQPair_eq]
      _ = sandwichedRenyiQ ρ σ hρ hσ α := by
            simpa [ρU, σU] using
              sandwichedRenyiQ_localRightUnitary_conj hρ hσ (U i) α
                hs_nonneg hα_nonneg
  have havg :
      ∑ i ∈ s, w i * sandwichedRenyiQPair (a := Prod a b) α (ρU i, σU i) =
        sandwichedRenyiQ ρ σ hρ hσ α := by
    calc
      ∑ i ∈ s, w i * sandwichedRenyiQPair (a := Prod a b) α (ρU i, σU i) =
          (∑ i ∈ s, w i) * sandwichedRenyiQ ρ σ hρ hσ α := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (by
              intro i hi
              rw [hterm i hi])
      _ = sandwichedRenyiQ ρ σ hρ hσ α := by
            rw [hw_sum, one_mul]
  have hjensen :=
    sandwichedRenyiQ_finset_weightedAverage_ge_average_lowAlpha
      (a := Prod a b) s w ρU σU hρU hσU hα_half hα_lt_one
      hw_nonneg hw_sum
  calc
    sandwichedRenyiQ ρ σ hρ hσ α =
        ∑ i ∈ s, w i * sandwichedRenyiQPair (a := Prod a b) α (ρU i, σU i) := havg.symm
    _ ≤ sandwichedRenyiQ
        (∑ i ∈ s, (w i : ℂ) • ρU i)
        (∑ i ∈ s, (w i : ℂ) • σU i)
        (cMatrix_finset_weightedSum_posSemidef s w ρU hρU hw_nonneg)
        (cMatrix_finset_weightedSum_posSemidef s w σU hσU hw_nonneg)
        α := hjensen
    _ = sandwichedRenyiQ
        (∑ i ∈ s, (w i : ℂ) •
          ((localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * ρ *
            star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b))))
        (∑ i ∈ s, (w i : ℂ) •
          ((localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * σ *
            star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b))))
        (cMatrix_finset_weightedSum_posSemidef s w
          (fun i =>
            (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * ρ *
              star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))
          (by
            intro i hi
            simpa using
              posSemidef_unitary_conj hρ (localRightUnitary (a := a) (U i))⁻¹)
          hw_nonneg)
        (cMatrix_finset_weightedSum_posSemidef s w
          (fun i =>
            (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * σ *
              star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))
          (by
            intro i hi
            simpa using
              posSemidef_unitary_conj hσ (localRightUnitary (a := a) (U i))⁻¹)
          hw_nonneg)
        α := by
          simp [ρU, σU]

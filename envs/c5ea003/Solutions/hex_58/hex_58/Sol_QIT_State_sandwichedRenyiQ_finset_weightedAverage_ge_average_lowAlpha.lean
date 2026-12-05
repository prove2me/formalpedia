-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_finset_weightedAverage_ge_average_lowAlpha
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:54:28.98105+00:00
-- url     : https://prove2.me/submissions/80aa2507-6540-4792-b5c2-29a59ea6e599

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
import Theorems.hex_a7.hex_ec.Thm_QIT_State_sandwichedRenyiQPair_concaveOn_lowAlpha
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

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











omit [Fintype a] [DecidableEq a] in
theorem finset_weightedPair_sum_fst
    {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (ρ σ : ι → CMatrix a) :
    (∑ i ∈ s, w i • ((ρ i, σ i) : CMatrix a × CMatrix a)).1 =
      ∑ i ∈ s, (w i : ℂ) • ρ i := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp
  | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his]
      rw [Prod.fst_add, Prod.smul_fst, ih]
      change w i • ρ i + (∑ x ∈ s, (w x : ℂ) • ρ x) =
        (w i : ℂ) • ρ i + ∑ x ∈ s, (w x : ℂ) • ρ x
      simp

omit [Fintype a] [DecidableEq a] in
theorem finset_weightedPair_sum_snd
    {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (ρ σ : ι → CMatrix a) :
    (∑ i ∈ s, w i • ((ρ i, σ i) : CMatrix a × CMatrix a)).2 =
      ∑ i ∈ s, (w i : ℂ) • σ i := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp
  | insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his]
      rw [Prod.snd_add, Prod.smul_snd, ih]
      change w i • σ i + (∑ x ∈ s, (w x : ℂ) • σ x) =
        (w i : ℂ) • σ i + ∑ x ∈ s, (w x : ℂ) • σ x
      simp

































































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
    [Nonempty a] {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (ρ σ : ι → CMatrix a)
    (hρ : ∀ i ∈ s, (ρ i).PosSemidef)
    (hσ : ∀ i ∈ s, (σ i).PosSemidef)
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i)
    (hw_sum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i *
        sandwichedRenyiQPair (a := a) α (ρ i, σ i) ≤
      sandwichedRenyiQ
        (∑ i ∈ s, (w i : ℂ) • ρ i)
        (∑ i ∈ s, (w i : ℂ) • σ i)
        (cMatrix_finset_weightedSum_posSemidef s w ρ hρ hw_nonneg)
        (cMatrix_finset_weightedSum_posSemidef s w σ hσ hw_nonneg)
        α := by
  classical
  let p : ι → CMatrix a × CMatrix a := fun i => (ρ i, σ i)
  have hmem : ∀ i ∈ s, p i ∈ sandwichedRenyiQPSDDomain (a := a) := by
    intro i hi
    exact ⟨hρ i hi, hσ i hi⟩
  have hjensen :=
    (sandwichedRenyiQPair_concaveOn_lowAlpha
      (a := a) hα_half hα_lt_one).le_map_sum
      (t := s) (w := w) (p := p) hw_nonneg hw_sum hmem
  have hsum_fst :
      (∑ i ∈ s, w i • p i).1 = ∑ i ∈ s, (w i : ℂ) • ρ i := by
    simpa [p] using finset_weightedPair_sum_fst (a := a) s w ρ σ
  have hsum_snd :
      (∑ i ∈ s, w i • p i).2 = ∑ i ∈ s, (w i : ℂ) • σ i := by
    simpa [p] using finset_weightedPair_sum_snd (a := a) s w ρ σ
  have hsum_mem :
      (∑ i ∈ s, w i • p i) ∈ sandwichedRenyiQPSDDomain (a := a) := by
    constructor
    · rw [hsum_fst]
      exact
        cMatrix_finset_weightedSum_posSemidef s w ρ hρ hw_nonneg
    · rw [hsum_snd]
      exact
        cMatrix_finset_weightedSum_posSemidef s w σ hσ hw_nonneg
  have hright :
      sandwichedRenyiQPair (a := a) α (∑ i ∈ s, w i • p i) =
        sandwichedRenyiQ
          (∑ i ∈ s, (w i : ℂ) • ρ i)
          (∑ i ∈ s, (w i : ℂ) • σ i)
          (cMatrix_finset_weightedSum_posSemidef s w ρ hρ hw_nonneg)
          (cMatrix_finset_weightedSum_posSemidef s w σ hσ hw_nonneg)
          α := by
    rw [sandwichedRenyiQPair_eq hsum_mem.1 hsum_mem.2]
    unfold sandwichedRenyiQ
    rw [hsum_fst, hsum_snd]
  simpa [p, hright, smul_eq_mul]
    using (by simpa [hright, smul_eq_mul] using hjensen)

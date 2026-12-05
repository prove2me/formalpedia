-- Prove2me | solution 1 for QIT.epsteinDualObjective_le_epsteinTraceTerm
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:48:53.737951+00:00
-- url     : https://prove2.me/submissions/9aedb906-a0d4-4a1b-bc16-7d64c788bc60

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
import Theorems.hex_5f.hex_27.Thm_QIT_posSemidef_trace_mul_rpow_le_psdSchattenPNorm_mul_trace_rpow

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




















































/-- The inner Epstein matrix `K† σ^c K` is PSD for PSD `σ`. -/
theorem epsteinTraceTerm_inner_posSemidef
    (K : CMatrix a) {σ : CMatrix a} (hσ : σ.PosSemidef) (c : ℝ) :
    (star K * CFC.rpow σ c * K).PosSemidef := by
  have hσc : (CFC.rpow σ c).PosSemidef :=
    cMatrix_rpow_posSemidef (A := σ) (s := c) hσ
  exact Matrix.PosSemidef.conjTranspose_mul_mul_same hσc K

/-- Epstein's trace functional is nonnegative on PSD inputs. -/
theorem epsteinTraceTerm_nonneg
    (K : CMatrix a) {σ : CMatrix a} (hσ : σ.PosSemidef) (c : ℝ) :
    0 ≤ epsteinTraceTerm K σ c := by
  have hinner : (star K * CFC.rpow σ c * K).PosSemidef :=
    epsteinTraceTerm_inner_posSemidef K hσ c
  have hpow :
      (CFC.rpow (star K * CFC.rpow σ c * K) (1 / c)).PosSemidef :=
    cMatrix_rpow_posSemidef
      (A := star K * CFC.rpow σ c * K) (s := 1 / c) hinner
  simpa [epsteinTraceTerm] using (Matrix.PosSemidef.trace_nonneg hpow).1



omit [Fintype a] [DecidableEq a] in
private theorem epstein_young_scalar_bound
    {A S c : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hc_pos : 0 < c) (hc_lt_one : c < 1) :
    (1 / c) * (A ^ c * S ^ (1 - c)) - ((1 - c) / c) * S ≤ A := by
  have hc_le : 0 ≤ c := le_of_lt hc_pos
  have hone_sub_nonneg : 0 ≤ 1 - c := sub_nonneg.mpr hc_lt_one.le
  have hweights : c + (1 - c) = (1 : ℝ) := by ring
  have hgeom :
      A ^ c * S ^ (1 - c) ≤ c * A + (1 - c) * S :=
    Real.geom_mean_le_arith_mean2_weighted hc_le hone_sub_nonneg hA hS hweights
  have hinv_nonneg : 0 ≤ 1 / c := div_nonneg zero_le_one hc_pos.le
  calc
    (1 / c) * (A ^ c * S ^ (1 - c)) - ((1 - c) / c) * S
        ≤ (1 / c) * (c * A + (1 - c) * S) - ((1 - c) / c) * S :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left hgeom hinv_nonneg) _
    _ = A := by
          field_simp [hc_pos.ne']
          ring





















end

end QIT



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

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

theorem solution
    (K : CMatrix a) {σ X : CMatrix a}
    (hσ : σ.PosSemidef) (hX : X.PosSemidef)
    {c : ℝ} (hc_pos : 0 < c) (hc_lt_one : c < 1) :
    epsteinDualObjective K σ X c ≤ epsteinTraceTerm K σ c := by
  let M : CMatrix a := star K * CFC.rpow σ c * K
  let A : ℝ := epsteinTraceTerm K σ c
  let S : ℝ := X.trace.re
  let T : ℝ := ((M * CFC.rpow X (1 - c)).trace).re
  have hM : M.PosSemidef := by
    simpa [M] using epsteinTraceTerm_inner_posSemidef K hσ c
  have hA_nonneg : 0 ≤ A := by
    simpa [A] using epsteinTraceTerm_nonneg K hσ c
  have hS_nonneg : 0 ≤ S := by
    simpa [S] using (Matrix.PosSemidef.trace_nonneg hX).1
  have htrace_holder :
      T ≤ psdSchattenPNorm M hM ⟨1 / c, one_div_pos.mpr hc_pos⟩ *
        S ^ (1 - c) := by
    simpa [T, S] using
      posSemidef_trace_mul_rpow_le_psdSchattenPNorm_mul_trace_rpow
        (M := M) (X := X) hM hX hc_pos hc_lt_one
  have hnorm :
      psdSchattenPNorm M hM ⟨1 / c, one_div_pos.mpr hc_pos⟩ = A ^ c := by
    have hpower_eq : psdTracePower M hM (1 / c) = A := by
      change (CFC.rpow M (1 / c)).trace.re = A
      rfl
    have hinv : 1 / (1 / c) = c := by
      field_simp [hc_pos.ne']
    rw [psdSchattenPNorm, Internal.psdSchattenExpression, hpower_eq, hinv]
    rfl
  have htrace_bound : T ≤ A ^ c * S ^ (1 - c) := by
    rw [hnorm] at htrace_holder
    exact htrace_holder
  have hinv_nonneg : 0 ≤ 1 / c := div_nonneg zero_le_one hc_pos.le
  have hscaled :
      (1 / c) * T - ((1 - c) / c) * S ≤
        (1 / c) * (A ^ c * S ^ (1 - c)) - ((1 - c) / c) * S :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left htrace_bound hinv_nonneg) _
  have hyoung :
      (1 / c) * (A ^ c * S ^ (1 - c)) - ((1 - c) / c) * S ≤ A :=
    epstein_young_scalar_bound hA_nonneg hS_nonneg hc_pos hc_lt_one
  have hmain :
      (1 / c) * T - ((1 - c) / c) * S ≤ A := hscaled.trans hyoung
  simpa [epsteinDualObjective, A, S, T, M] using hmain

-- Prove2me | solution 1 for QIT.State.tendstoUniformlyOn_rpow_one_add_sub_self_div_mul_log_Icc
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:32:44.203629+00:00
-- url     : https://prove2.me/submissions/0eeb157c-eae1-4bae-aba5-b035ca76ed51

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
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
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Theorems.hex_40.hex_4b.Thm_QIT_State_abs_rpow_one_add_sub_self_div_le_neg_mul_log_of_Icc

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/













/-!
# Sandwiched Renyi alpha-to-one trace-log bridge

High-alpha curve, source-limit PSD-reference relative entropy, and trace-log
endpoint bridge declarations for sandwiched Renyi.
-/



open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator UniformConvergence

open QIT

universe u v





open QIT
open QIT.State

variable {a : Type u} [Fintype a] [DecidableEq a]

theorem solution
    {M : Real} (hM : 0 ≤ M) :
    TendstoUniformlyOn
      (fun p : Real => fun x : Real => (x ^ (1 + p) - x) / p)
      (fun x : Real => x * Real.log x)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (Set.Icc (0 : Real) M) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hmul_tendsto :
      Filter.Tendsto (fun x : Real => x * Real.log x)
        (nhds (0 : Real)) (nhds (0 : Real)) := by
    simpa [Real.log_zero] using (Real.continuous_mul_log.tendsto (0 : Real))
  have hsmall_eventually :
      ∀ᶠ x : Real in nhds (0 : Real),
        dist (x * Real.log x) (0 : Real) < ε / 3 := by
    exact hmul_tendsto (Metric.ball_mem_nhds _ hε3)
  rw [Metric.eventually_nhds_iff] at hsmall_eventually
  rcases hsmall_eventually with ⟨δ0, hδ0pos, hδ0small⟩
  let δ : Real := min (δ0 / 2) 1
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (half_pos hδ0pos) zero_lt_one
  have hδle1 : δ ≤ 1 := by
    dsimp [δ]
    exact min_le_right _ _
  have hδltδ0 : δ < δ0 := by
    calc
      δ ≤ δ0 / 2 := by
        dsimp [δ]
        exact min_le_left _ _
      _ < δ0 := by linarith
  have hawayBase :
      TendstoUniformlyOn
        (fun p : Real => fun x : Real => p⁻¹ * (x ^ p - 1))
        Real.log
        (nhdsWithin (0 : Real) (Set.Ioi 0))
        (Set.Icc δ M) := by
    have hloc := Real.tendstoLocallyUniformlyOn_rpow_sub_one_log
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi] at hloc
    exact hloc (Set.Icc δ M)
      (by
        intro x hx
        exact lt_of_lt_of_le hδpos hx.1)
      isCompact_Icc
  rw [Metric.tendstoUniformlyOn_iff] at hawayBase
  have hMplus_pos : 0 < M + 1 := by linarith
  have hηpos : 0 < ε / (M + 1) := div_pos hε hMplus_pos
  have hawayε := hawayBase (ε / (M + 1)) hηpos
  filter_upwards [self_mem_nhdsWithin, hawayε] with p hp hpaway x hx
  by_cases hxsmall : x < δ
  · have hx0 : 0 ≤ x := hx.1
    have hxleδ : x ≤ δ := le_of_lt hxsmall
    have hxle1 : x ≤ 1 := hxleδ.trans hδle1
    have hxball : dist x (0 : Real) < δ0 := by
      rw [Real.dist_eq]
      have habs : |x - 0| = x := by
        simp [abs_of_nonneg hx0]
      rw [habs]
      exact lt_of_le_of_lt hxleδ hδltδ0
    have hxlog_small : |x * Real.log x| < ε / 3 := by
      have := hδ0small hxball
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg] using this
    have hg_bound :
        |(x ^ (1 + p) - x) / p| ≤ -(x * Real.log x) :=
      abs_rpow_one_add_sub_self_div_le_neg_mul_log_of_Icc hp hx0 hxle1
    have hxlog_abs : |x * Real.log x| = -(x * Real.log x) :=
      abs_of_nonpos (Real.mul_log_nonpos hx0 hxle1)
    rw [Real.dist_eq]
    have htri :
        |x * Real.log x - (x ^ (1 + p) - x) / p| ≤
          |x * Real.log x| + |(x ^ (1 + p) - x) / p| := by
      calc
        |x * Real.log x - (x ^ (1 + p) - x) / p|
            = |x * Real.log x + -((x ^ (1 + p) - x) / p)| := by
                rw [sub_eq_add_neg]
        _ ≤ |x * Real.log x| + |-((x ^ (1 + p) - x) / p)| :=
            abs_add_le _ _
        _ = |x * Real.log x| + |(x ^ (1 + p) - x) / p| := by
            rw [abs_neg]
    have hsum_bound :
        |x * Real.log x| + |(x ^ (1 + p) - x) / p| <
          ε / 3 + ε / 3 := by
      rw [hxlog_abs] at hxlog_small ⊢
      exact add_lt_add hxlog_small (lt_of_le_of_lt hg_bound hxlog_small)
    have htwo : ε / 3 + ε / 3 < ε := by linarith
    exact lt_of_le_of_lt htri (hsum_bound.trans htwo)
  · have hxaway : x ∈ Set.Icc δ M := ⟨le_of_not_gt hxsmall, hx.2⟩
    have hpne : p ≠ 0 := ne_of_gt hp
    have hxpos : 0 < x := lt_of_lt_of_le hδpos hxaway.1
    have hx0 : 0 ≤ x := le_of_lt hxpos
    have hquot :
        (x ^ (1 + p) - x) / p = x * (p⁻¹ * (x ^ p - 1)) := by
      rw [Real.rpow_add hxpos 1 p, Real.rpow_one]
      field_simp [hpne]
    rw [hquot, Real.dist_eq]
    have hpaway_x := hpaway x hxaway
    rw [Real.dist_eq] at hpaway_x
    have hxabs_lt : |x| < M + 1 := by
      rw [abs_of_nonneg hx0]
      linarith [hxaway.2]
    have hfactor :
        |x * Real.log x - x * (p⁻¹ * (x ^ p - 1))| =
          |x| * |Real.log x - p⁻¹ * (x ^ p - 1)| := by
      rw [← mul_sub, abs_mul]
    rw [hfactor]
    have hle :
        |x| * |Real.log x - p⁻¹ * (x ^ p - 1)| ≤
          |x| * (ε / (M + 1)) :=
      mul_le_mul_of_nonneg_left hpaway_x.le (abs_nonneg x)
    have hlt :
        |x| * (ε / (M + 1)) < (M + 1) * (ε / (M + 1)) :=
      mul_lt_mul_of_pos_right hxabs_lt hηpos
    have hscale : (M + 1) * (ε / (M + 1)) = ε := by
      field_simp [(ne_of_gt hMplus_pos)]
    exact lt_of_le_of_lt hle (hlt.trans_eq hscale)

-- Prove2me | solution 1 for Nonadditivity.OneShotParameters.wide_parameters
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:05:31.286163+00:00
-- url     : https://prove2.me/submissions/2ad55bf1-297b-4ad6-ace5-25e0bbf881ca

import Definitions.hex_e1.hex_da.Def_CapacityGap_OneShotParameters
import Definitions.hex_c4.hex_0f.Def_CapacityGap_QualitativeWideParameters
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

open Nonadditivity
open Nonadditivity.OneShotParameters

theorem solution {p : ℕ} [Fact p.Prime] (q : QualitativeParameters.Bounds p)
    (big : 336 ≤ Real.log (p:ℝ)) :
    let W := QIT.log2 ((p:ℝ)/Nat.sqrt p)
    let g := 1/(2*(p:ℝ))
    0 < W ∧ g/2 ≤ q.l*W := by
  intro W g
  have hrate := q.rate
  rw [q.L_eq,q.theta_eq,q.root_eq] at hrate
  have wLarge : 1 ≤ W := by
    change 1 ≤ Real.log ((p:ℝ)/Nat.sqrt p)/Real.log 2
    apply (le_div_iff₀ (Real.log_pos one_lt_two)).mpr
    linarith only [hrate,big,Real.log_two_lt_d9]
  have pp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have gp : g ≤ 1/2 := by
    change 1/(2*(p:ℝ)) ≤ 1/2
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [pp]
  refine ⟨lt_of_lt_of_le zero_lt_one wLarge, ?_⟩
  have retain := mul_le_mul_of_nonneg_left wLarge (by linarith only [q.retention_lo] : 0 ≤ q.l)
  linarith only [retain,q.retention_lo,gp]

-- Prove2me | Definitions.hex_3f.hex_7c.Def_CapacityGap_QITState
-- name    : CapacityGap_QITState
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:04:29.783507+00:00
-- url     : https://prove2.me/theorems/3f7c8285-01ad-5898-b791-ce8795923e4c
-- title:
--   Entropy conversion between QIT states (bits) and the channel model (nats)
-- statement:
--   Entropy conversion between QIT states (bits) and the channel model (nats).
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/QITState.lean

import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_d5.hex_2c.Def_QIT_Information_Entropy_Entropy
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-! Entropy conversion between QIT states (bits) and the channel model (nats). -/
noncomputable section
namespace Nonadditivity.FlagEntropy
open Entropy

theorem shannon_bits_to_nats {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    (-(∑ i, QIT.xlog2 (p i))) * Real.log 2 = shannon p := by
  rw [neg_mul, Finset.sum_mul, shannon]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i = 0 <;>
    simp [QIT.xlog2, QIT.log2, h, (Real.log_pos one_lt_two).ne', mul_assoc, div_eq_mul_inv]

variable {d : Type*} [Fintype d] [DecidableEq d]

def toState (ρ : DensityMatrix d) : QIT.State d := ⟨ρ.matrix, ρ.positive, ρ.normalized⟩

theorem toState_entropy (ρ : DensityMatrix d) :
    (toState ρ).vonNeumann * Real.log 2 = ρ.vonNeumann :=
  shannon_bits_to_nats ρ.weights

end Nonadditivity.FlagEntropy



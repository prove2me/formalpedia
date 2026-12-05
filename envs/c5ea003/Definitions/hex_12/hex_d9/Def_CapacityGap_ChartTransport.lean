-- Prove2me | Definitions.hex_12.hex_d9.Def_CapacityGap_ChartTransport
-- name    : CapacityGap_ChartTransport
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:20.553437+00:00
-- url     : https://prove2.me/theorems/12d9dd8e-490c-5bc1-aca9-4ac6df49fa2e
-- title:
--   Positivity, normalization and entropy under a physical matrix chart
-- statement:
--   Positivity, normalization and entropy under a physical matrix chart.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ChartTransport.lean

import Definitions.hex_5f.hex_35.Def_CapacityGap_ChartFourier
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Positivity, normalization and entropy under a physical matrix chart. -/
noncomputable section
namespace Nonadditivity.ChartTransport
open Entropy
open scoped Matrix Classical MatrixOrder Matrix.Norms.L2Operator ComplexOrder
variable {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
variable (g : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix e e ℂ)

omit [DecidableEq e] in
theorem positive {a : Matrix d d ℂ} (h : a.PosSemidef) : (g a).PosSemidef := by
  obtain ⟨z,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [map_mul,map_star]
  exact Matrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg (g z))



theorem trace (a : Matrix d d ℂ) : (g a).trace=a.trace := Matrix.trace_map g.toAlgEquiv a



def state (a : DensityMatrix d) : DensityMatrix e :=
  ⟨g a.matrix,positive g a.positive,(trace g _).trans a.normalized⟩







end Nonadditivity.ChartTransport



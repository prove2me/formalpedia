-- Prove2me | Theorems.hex_fd.hex_e6.Thm_RMT_matrixOperatorNorm_tail_le_of_upperTriangle_subgaussian
-- name    : RMT.matrixOperatorNorm_tail_le_of_upperTriangle_subgaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:20.2316+00:00
-- url     : https://prove2.me/theorems/fde618db-d7a4-5a7a-bc5f-5172c4564c4f
-- title:
--   RMT: matrix Operator Norm tail le of upper Triangle subgaussian
-- statement:
--   The RMT construction uses the matrix Operator Norm tail le of upper Triangle subgaussian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2330-L2356
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2330-L2356

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]

theorem RMT.matrixOperatorNorm_tail_le_of_upperTriangle_subgaussian {n : ℕ} (hn : 0 < n)
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (hA_symm : ∀ ω, (randomMatrix A ω).IsSymm)
    (h_repr : ∀ ω x,
      inner ℝ ((randomMatrix A ω).toEuclideanLin x) x =
        ∑ p : UpperTriangleIndex n,
          upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω)
    (hK : 0 < K)
    (h_indep : iIndepFun (fun p : UpperTriangleIndex n => A p.val.1 p.val.2) μ)
    (hA_subG : ∀ p : UpperTriangleIndex n,
      HasSubgaussianMGF (A p.val.1 p.val.2) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (hu : 0 < u) :
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * 17 ^ n * exp (-u ^ 2 / (8 * K ^ 2)) := by sorry

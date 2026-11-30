-- Prove2me | Theorems.hex_e2.hex_73.Thm_RMT_inner_randomMatrix_eq_sum_upperTriangle
-- name    : RMT.inner_randomMatrix_eq_sum_upperTriangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:24.627937+00:00
-- url     : https://prove2.me/theorems/e2731dab-9c35-5a61-acb7-726dc763167f
-- title:
--   RMT: inner random Matrix eq sum upper Triangle
-- statement:
--   The RMT construction uses the inner random Matrix eq sum upper Triangle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1536-L1605
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1536-L1605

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
omit [MeasurableSpace Ω]

theorem RMT.inner_randomMatrix_eq_sum_upperTriangle {n : ℕ}
    (A : Fin n → Fin n → Ω → ℝ) (hsym : ∀ ω i j, A i j ω = A j i ω)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((randomMatrix A ω).toEuclideanLin x) x =
      ∑ p : UpperTriangleIndex n,
        upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω := by sorry

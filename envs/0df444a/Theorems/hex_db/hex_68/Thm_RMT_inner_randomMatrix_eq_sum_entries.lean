-- Prove2me | Theorems.hex_db.hex_68.Thm_RMT_inner_randomMatrix_eq_sum_entries
-- name    : RMT.inner_randomMatrix_eq_sum_entries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:54.068805+00:00
-- url     : https://prove2.me/theorems/db685741-dd71-55c0-88e7-e7dbcec17ef9
-- title:
--   RMT: inner random Matrix eq sum entries
-- statement:
--   The RMT construction uses the inner random Matrix eq sum entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1489-L1510
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1489-L1510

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

theorem RMT.inner_randomMatrix_eq_sum_entries {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ ((randomMatrix A ω).toEuclideanLin x) y =
      ∑ p : Fin m × Fin n, (x p.2 * y p.1) * A p.1 p.2 ω := by sorry

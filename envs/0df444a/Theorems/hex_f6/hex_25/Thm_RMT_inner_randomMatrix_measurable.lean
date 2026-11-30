-- Prove2me | Theorems.hex_f6.hex_25.Thm_RMT_inner_randomMatrix_measurable
-- name    : RMT.inner_randomMatrix_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:25.492152+00:00
-- url     : https://prove2.me/theorems/f6251bf5-3700-5b21-8b8d-f5127c418fab
-- title:
--   RMT: inner random Matrix measurable
-- statement:
--   The RMT construction uses the inner random Matrix measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1607-L1618
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1607-L1618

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

theorem RMT.inner_randomMatrix_measurable {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} (hA_meas : ∀ i j, Measurable (A i j))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    Measurable fun ω => inner ℝ ((randomMatrix A ω).toEuclideanLin x) y := by sorry

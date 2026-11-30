-- Prove2me | Theorems.hex_f6.hex_ae.Thm_RMT_cast_add_add_sq_le_sq_sqrt_add_sqrt_add
-- name    : RMT.cast_add_add_sq_le_sq_sqrt_add_sqrt_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:33:23.351158+00:00
-- url     : https://prove2.me/theorems/f6aea299-9aa3-5e73-a6b0-e46a85f5e9e9
-- title:
--   RMT: cast add add sq le sq sqrt add sqrt add
-- statement:
--   The RMT construction uses the cast add add sq le sq sqrt add sqrt add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4219-L4235
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L4219-L4235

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

theorem RMT.cast_add_add_sq_le_sq_sqrt_add_sqrt_add {m n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ((m + n : ℕ) : ℝ) + t ^ 2 ≤ (√(m : ℝ) + √(n : ℝ) + t) ^ 2 := by sorry

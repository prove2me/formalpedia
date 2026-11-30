-- Prove2me | Theorems.hex_f4.hex_e5.Thm_SubAddEnt_condExpFirstK_zero
-- name    : SubAddEnt.condExpFirstK_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:51:31.313864+00:00
-- url     : https://prove2.me/theorems/f4e5dc8d-1538-5c7b-9696-328c72015caf
-- title:
--   Sub Add Ent: cond Exp First K zero
-- statement:
--   E_0[f] = ∫ f dμ (unconditional expectation).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L129-L138
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L129-L138

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
omit [∀ i, IsProbabilityMeasure (μs i)]

theorem SubAddEnt.condExpFirstK_zero (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    condExpFirstK (μs := μs) 0 f x = ∫ z, f z ∂μˢ := by sorry

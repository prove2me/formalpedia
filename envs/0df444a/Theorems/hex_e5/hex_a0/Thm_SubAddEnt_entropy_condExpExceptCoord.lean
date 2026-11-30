-- Prove2me | Theorems.hex_e5.hex_a0.Thm_SubAddEnt_entropy_condExpExceptCoord
-- name    : SubAddEnt.entropy_condExpExceptCoord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:11.56312+00:00
-- url     : https://prove2.me/theorems/e5a0902e-7aed-5bd4-8232-3c02eb270379
-- title:
--   Sub Add Ent: entropy cond Exp Except Coord
-- statement:
--   Ent(E^{(i)}[f]) = ∫ E^{(i)}[f] · log(E^{(i)}[f]) dμ - (∫ f dμ) · log(∫ f dμ).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L64-L70
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Decomposition.lean#L64-L70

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

theorem SubAddEnt.entropy_condExpExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_int : Integrable f μˢ) :
    LogSobolev.entropy μˢ (condExpExceptCoord (μs := μs) i f) =
    integralCondExpMulLog (μs := μs) i f - (∫ x, f x ∂μˢ) * log (∫ x, f x ∂μˢ) := by sorry

-- Prove2me | Theorems.hex_f8.hex_e1.Thm_SubAddEnt_condExpFirstK_tower
-- name    : SubAddEnt.condExpFirstK_tower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:50.756887+00:00
-- url     : https://prove2.me/theorems/f8e1e0a4-2f53-55b9-ba7c-8f8b6e9915fe
-- title:
--   Sub Add Ent: cond Exp First K tower
-- statement:
--   Tower property (a.e. version): condExpFirstK k f =ᵐ condExpExceptCoord k (condExpFirstK (k+1) f)
--
--       E_k[f] = E^{(k)}[E_{k+1}[f]] almost everywhere.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L668-L710
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/SubAddEnt/Subadditivity.lean#L668-L710

import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators EReal
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs

theorem SubAddEnt.condExpFirstK_tower (k : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f) (_hf_nn : 0 ≤ᵐ[μˢ] f) (hf_int : Integrable f μˢ) :
    (fun x => condExpFirstK (μs := μs) k.castSucc f x) =ᵐ[μˢ]
    (fun x => condExpExceptCoord (μs := μs) k (condExpFirstK (μs := μs) k.succ f) x) := by sorry

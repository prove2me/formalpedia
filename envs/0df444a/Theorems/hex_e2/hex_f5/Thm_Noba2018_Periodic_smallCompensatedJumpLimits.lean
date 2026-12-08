-- Prove2me | Theorems.hex_e2.hex_f5.Thm_Noba2018_Periodic_smallCompensatedJumpLimits
-- name    : Noba2018.Periodic.smallCompensatedJumpLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:30:11.354087+00:00
-- url     : https://prove2.me/theorems/e2f5a316-a017-5adc-9324-d84d98c7a642
-- title:
--   small Compensated Jump Limits
-- statement:
--   small Compensated Jump Limits for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic
import Theorems.hex_75.hex_c3.Thm_Noba2018_Periodic_negativeCompensation

open MeasureTheory Set Filter Noba2018.Periodic
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Large-parameter limits of the actual small negative-jump compensation.
The linear normalization distinguishes finite from infinite first moment,
whereas the quadratic normalization always vanishes. -/

theorem Noba2018.Periodic.smallCompensatedJumpLimits (ν : Measure ℝ) (hν : ∀ᵐ z ∂ν, z < 0)
    (h₂ : Integrable (fun z : ℝ => z^2) ν) :
    let Q (s : ℝ) := ∫ z, (Real.exp (s*z)-1-s*z)/s^2 ∂ν
    let B (s : ℝ) := ∫ z, (Real.exp (s*z)-1-s*z)/s ∂ν
    let J := ∫⁻ z, ENNReal.ofReal |z| ∂ν
    Tendsto Q atTop (𝓝 0) ∧
    (J < ⊤ → Tendsto B atTop (𝓝 (∫ z, |z| ∂ν))) ∧
    (J = ⊤ → Tendsto B atTop atTop) := by sorry

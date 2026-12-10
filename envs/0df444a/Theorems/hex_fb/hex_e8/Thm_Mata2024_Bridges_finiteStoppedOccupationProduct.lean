-- Prove2me | Theorems.hex_fb.hex_e8.Thm_Mata2024_Bridges_finiteStoppedOccupationProduct
-- name    : Mata2024.Bridges.finiteStoppedOccupationProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:54:43.517193+00:00
-- url     : https://prove2.me/theorems/fbe87d73-790f-5d24-85a7-7089b9b56ed0
-- title:
--   FiniteStoppedOccupationProduct
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.finiteStoppedOccupationProduct {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω→WithTop ℝ≥0) (hmτ : Measurable (fun ω => (τ ω : ℝ≥0∞)))
    (X : ℝ≥0→Ω→ℝ) (V : Ω×ℝ→ℝ) (hmV : Measurable V)
    (hV : ∀ᵐ ω ∂P, ∀ t : ℝ, V (ω,t)=X t.toNNReal ω)
    (α C y : ℝ) (hα : 0 < α) (hC : 0≤C)
    (f : ℝ→ℝ) (hmf : Measurable f) (hf : ∀ x, ‖f x‖≤C) (u : ℝ≥0) :
    let Q := P.prod (volume.restrict (Ioc (0:ℝ) (u:ℝ)))
    let c (p : Ω×ℝ) := if (p.2.toNNReal : ℝ≥0∞) < (show ℝ≥0∞ from τ p.1) then
      Real.exp (-α*max 0 p.2) else 0
    occupation P α (fun t ω => y+X t ω) (fun ω => min (τ ω) (u:WithTop ℝ≥0)) f =
      ∫ p,c p*f (y+V p) ∂Q := by sorry

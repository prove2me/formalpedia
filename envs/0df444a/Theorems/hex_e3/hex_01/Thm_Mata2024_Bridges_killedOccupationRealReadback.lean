-- Prove2me | Theorems.hex_e3.hex_01.Thm_Mata2024_Bridges_killedOccupationRealReadback
-- name    : Mata2024.Bridges.killedOccupationRealReadback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:43:53.926942+00:00
-- url     : https://prove2.me/theorems/e3018e77-49eb-51bf-a4ba-f290d9a98f5f
-- title:
--   KilledOccupationRealReadback
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Classical
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.killedOccupationRealReadback {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (fun p : ℝ≥0×Ω => X p.1 p.2))
    (q C : ℝ) (hq : 0<q) (hC : 0≤C) (T : Ω→WithTop ℝ≥0) (hT : Measurable (fun ω => (T ω:ℝ≥0∞)))
    (U : Measure ℝ) [IsFiniteMeasure U]
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B=∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-q*(s:ℝ)))*
        P {ω | (s:WithTop ℝ≥0)<T ω ∧ X s ω∈B} ∂positiveTimeLebesgue)
    (H : ℝ→ℝ) (hH : Measurable H) (hHB : ∀ x, ‖H x‖≤C) :
    (∫ ω, ∫ t in Ici (0:ℝ),
      if (Real.toNNReal t:WithTop ℝ≥0) < T ω
      then Real.exp (-q*t)*H (X (Real.toNNReal t) ω) else 0
      ∂(volume : Measure ℝ) ∂P) = ∫ y,H y ∂U := by sorry

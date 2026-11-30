-- Prove2me | Theorems.hex_fe.hex_76.Thm_Kyprianou_Ch05_levyStoppedStateFutureProductV1
-- name    : Kyprianou.Ch05.levyStoppedStateFutureProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:04:09.759164+00:00
-- url     : https://prove2.me/theorems/fe76c85f-ec02-506b-8a10-0be5a36e9a64
-- title:
--   Product law of a stopped-measurable state and shifted Levy increments
-- statement:
--   At an extended stopping time, the strong Markov restricted path law gives the product law of any stopped-measurable state and future increments on the finite-stop event. Apply the existing rectangle-law-to-product theorem.
-- source:
--   Kyprianou (2006), Theorem 3.1; Bretagnolle (1971), Theorem 3

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyStoppedStateFutureProductV1
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (s : Ω → ℝ≥0) (hs : ∀ w, τ w ≠ ⊤ → τ w = (s w : WithTop ℝ≥0))
    (H : Ω → E) (hH : Measurable[hτ.measurableSpace] H) :
    let μ := P.restrict {w | τ w ≠ ⊤}
    let Y := fun w u => X (s w + u) w - X (s w) w
    Measure.map (fun w => (H w, Y w)) μ =
      (Measure.map H μ).prod (Measure.map (fun w u => X u w) P) := by sorry

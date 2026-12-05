-- Prove2me | Theorems.hex_e7.hex_1b.Thm_Kyprianou_Ch08_StageB_stoppedObservableAndFuturePathProduct
-- name    : Kyprianou.Ch08.StageB.stoppedObservableAndFuturePathProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:19:41.127082+00:00
-- url     : https://prove2.me/theorems/e71b7b99-dbc5-5dd2-a8c5-cec721a323a9
-- title:
--   Stopped observable and entire fresh increment path product law
-- statement:
--   On the finite stopping event in the completed natural filtration of a Lévy process, any measurable stopped observable is independent of the whole fresh increment path, whose marginal is the original raw path law.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch03
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- On finite stopping, an arbitrary stopped measurable observable
    and the full actual future increment path have product law. -/

theorem Kyprianou.Ch08.StageB.stoppedObservableAndFuturePathProduct {Ω E : Type} [m : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hNat : IsCompletedNaturalFiltration P X F)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (H : Ω → E) (hHm : Measurable H)
    (hH : ∀ A : Set E, MeasurableSet A → ∀ s : ℝ≥0,
      MeasurableSet[F s] (H ⁻¹' A ∩ {w | τ w ≤ (s : WithTop ℝ≥0)})) :
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let μ := P.restrict {w | τ w ≠ ⊤}
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w + t) w - X (r w) w
    μ.map (fun w => (H w,Y w)) =
      (μ.map H).prod (P.map (fun w t => X t w)) := by sorry

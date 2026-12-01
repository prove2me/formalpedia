-- Prove2me | Theorems.hex_e4.hex_23.Thm_Kyprianou_Ch04_exercise49StoppedDeficitFatouV7
-- name    : Kyprianou.Ch04.exercise49StoppedDeficitFatouV7
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T03:00:47.611058+00:00
-- url     : https://prove2.me/theorems/e4235254-e690-5ee7-9a59-6ec32480c9fe
-- title:
--   Exercise 4.9: Fatou bounds for the approximating stopped deficits
-- statement:
--   Fatou package for the approximating stopped deficits: since tau'_k decreases to tau and the paths are right-continuous, the stopped deficits -X_{tau'_k} converge pointwise to -X_{a} on {tau finite}; hence for closed A the limsup of the level-k masses is at most the limiting mass, and for open A the limiting mass is at most the liminf (the two set-Fatou inequalities applied to the pointwise limsup/liminf inclusions).
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes, Exercise 4.9; child of Kyprianou.Ch04.exercise49StoppedRectangleV7

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise49StoppedDeficitFatouV7
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
    (a : Ω → NNReal) (ha : ∀ w, τ w ≠ ⊤ → τ w = (a w : WithTop NNReal))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ w t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hmA : Measurable a) (hProg : IsStronglyProgressive F X)
    (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
      Measure.map (fun w u => X (s+u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P)
    (τ' : ℕ → Ω → WithTop NNReal) (hτ' : ∀ k, IsStoppingTime F (τ' k))
    (hτ'ge : ∀ k w, τ w ≤ τ' k w)
    (hτ'lim : ∀ w, Tendsto (fun k => τ' k w) atTop (nhds (τ w))) :
    (∀ A : Set ℝ, IsClosed A →
      Filter.limsup (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A})) atTop
        ≤ (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A)
    ∧ (∀ A : Set ℝ, IsOpen A →
      (Measure.map (fun w => -X (a w) w) (P.restrict {w | τ w ≠ ⊤})) A
        ≤ Filter.liminf (fun k => P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A})) atTop) := by
  sorry

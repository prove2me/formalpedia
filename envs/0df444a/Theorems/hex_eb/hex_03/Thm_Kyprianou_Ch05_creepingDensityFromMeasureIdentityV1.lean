-- Prove2me | Theorems.hex_eb.hex_03.Thm_Kyprianou_Ch05_creepingDensityFromMeasureIdentityV1
-- name    : Kyprianou.Ch05.creepingDensityFromMeasureIdentityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:34:34.185895+00:00
-- url     : https://prove2.me/theorems/eb030f65-5f97-5bfd-b4fc-addd05380761
-- title:
--   creepingDensityFromMeasureIdentityV1
-- statement:
--   Given the measure identity and the conditional positivity-continuity theorem, zero drift forces zero creeping, while positive drift gives a nonzero density and hence conditional propagation. Rescale the density by the inverse drift.
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.9

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.creepingDensityFromMeasureIdentityV1
    (p : ℝ → ℝ) (V : Measure ℝ) (d : ℝ)
    (hV : V ≠ 0)
    (hNonneg : ∀ x : ℝ, 0 < x → 0 ≤ p x)
    (hMeas : Measurable (fun x : ℝ => if 0 < x then p x else 0))
    (hProp : (∃ x : ℝ, 0 < x ∧ 0 < p x) →
      ContinuousOn p (Ioi 0) ∧ ∀ x : ℝ, 0 < x → 0 < p x)
    (hId : ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (p x)) = ENNReal.ofReal d • V) :
    (d = 0 → ∀ x : ℝ, 0 < x → p x = 0) ∧
    (0 < d → ∃ u : ℝ → ℝ, ContinuousOn u (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 0 < u x) ∧
      V = ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal (u x)) ∧
      (∀ x : ℝ, 0 < x → p x = d*u x)) := by sorry

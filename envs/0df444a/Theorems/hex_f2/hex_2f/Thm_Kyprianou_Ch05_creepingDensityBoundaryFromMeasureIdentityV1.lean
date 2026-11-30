-- Prove2me | Theorems.hex_f2.hex_2f.Thm_Kyprianou_Ch05_creepingDensityBoundaryFromMeasureIdentityV1
-- name    : Kyprianou.Ch05.creepingDensityBoundaryFromMeasureIdentityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:48:06.766329+00:00
-- url     : https://prove2.me/theorems/f22fee42-7379-5b12-b550-8132986e7b8f
-- title:
--   Creeping density and right boundary limit from the occupation identity
-- statement:
--   Apply the existing occupation-measure density lemma. For positive drift the resulting density is positive, so the assumed positive-creeping propagation gives the limit of p. On positive levels u=p/d, and the right-hand limit is 1/d.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), supporting lemma

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.creepingDensityBoundaryFromMeasureIdentityV1
    (p : ℝ → ℝ) (V : Measure ℝ) (d : ℝ)
    (hV : V ≠ 0)
    (hNonneg : ∀ x : ℝ, 0 < x → 0 ≤ p x)
    (hMeas : Measurable (fun x : ℝ => if 0 < x then p x else 0))
    (hProp : (∃ x : ℝ, 0 < x ∧ 0 < p x) →
      ContinuousOn p (Ioi 0) ∧ (∀ x : ℝ, 0 < x → 0 < p x) ∧
      Tendsto p (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 1))
    (hId : ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (p x)) = ENNReal.ofReal d • V) :
    (d = 0 → ∀ x : ℝ, 0 < x → p x = 0) ∧
    (0 < d → ∃ u : ℝ → ℝ, ContinuousOn u (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 0 < u x) ∧
      V = ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal (u x)) ∧
      (∀ x : ℝ, 0 < x → p x = d * u x) ∧
      Tendsto u (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (1 / d))) := by sorry

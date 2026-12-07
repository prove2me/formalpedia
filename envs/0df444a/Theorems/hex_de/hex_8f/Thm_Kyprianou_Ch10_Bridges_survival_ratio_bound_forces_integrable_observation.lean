-- Prove2me | Theorems.hex_de.hex_8f.Thm_Kyprianou_Ch10_Bridges_survival_ratio_bound_forces_integrable_observation
-- name    : Kyprianou.Ch10.Bridges.survival_ratio_bound_forces_integrable_observation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:28:48.482327+00:00
-- url     : https://prove2.me/theorems/de8fd4eb-9481-5113-9f3e-3c1b6fa284ab
-- title:
--   A uniform survival-ratio bound forces the nonnegative stopped observation to be integrable
-- statement:
--   Normalize the two exponential deficits by the same inverse rate. Their pointwise limit is observation over initial population; Fatou transfers the uniform expectation bound to that observation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.survival_ratio_bound_forces_integrable_observation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Time) (hZ : Measurable Z) (x : Time) (hx : 0 < x)
    (Φ : Time → Time)
    (hΦ : Tendsto Φ (nhdsWithin (0 : Time) (Ioi 0)) (nhdsWithin (0 : Time) (Ioi 0)))
    (C : Mass) (hC : C ≠ ⊤)
    (hBound : ∀ᶠ q : Time in nhdsWithin (0 : Time) (Ioi 0),
      (∫⁻ w, ENNReal.ofReal ((1 - Real.exp (-((Φ q : ℝ) * (Z w : ℝ)))) /
        (1 - Real.exp (-((Φ q : ℝ) * (x : ℝ))))) ∂μ) ≤ C) :
    Integrable (fun w => (Z w : ℝ)) μ := by sorry

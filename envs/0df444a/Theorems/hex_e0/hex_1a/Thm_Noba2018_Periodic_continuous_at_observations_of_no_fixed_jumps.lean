-- Prove2me | Theorems.hex_e0.hex_1a.Thm_Noba2018_Periodic_continuous_at_observations_of_no_fixed_jumps
-- name    : Noba2018.Periodic.continuous_at_observations_of_no_fixed_jumps
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:01:39.491293+00:00
-- url     : https://prove2.me/theorems/e01a1bcd-73cb-57a0-b9d8-164502e70c19
-- title:
--   Independent observation times avoid Lévy jumps
-- statement:
--   When deterministic times have no jumps almost surely and the entire observation sequence is independent of the Lévy path, the Lévy path is continuous at all observation times almost surely.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_fc.hex_4b.Thm_Kyprianou_Ch08_StageB_cadlagCylinderJumpJointMeasurableV1

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- All observation times avoid jumps of the underlying Lévy process almost surely.
Work on the càdlàg cylinder path space to justify joint measurability, and use
the actual clock/path independence, rather than postulating a replacement clock. -/

theorem Noba2018.Periodic.continuous_at_observations_of_no_fixed_jumps {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hFixed : ∀ t : ℝ≥0, 0 < t → ∀ᵐ w ∂P,
      L.X t w - Function.leftLim (L.X · w) t = 0) :
    ∀ᵐ ω ∂P, ∀ n, ContinuousAt (fun t => L.X t ω) (T n ω) := by sorry

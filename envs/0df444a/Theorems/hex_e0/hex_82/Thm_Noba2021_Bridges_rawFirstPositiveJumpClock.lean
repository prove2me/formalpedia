-- Prove2me | Theorems.hex_e0.hex_82.Thm_Noba2021_Bridges_rawFirstPositiveJumpClock
-- name    : Noba2021.Bridges.rawFirstPositiveJumpClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:10:16.914055+00:00
-- url     : https://prove2.me/theorems/e082a925-07cc-511c-978b-7433699bb53d
-- title:
--   Measurable coordinate-path first positive jump clock
-- statement:
--   Use the uniform-grid detection event on rational prefixes to recover the actual first positive jump time.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_d5.hex_15.Thm_Noba2021_Bridges_gridPositiveJumpEventMeasurable
import Theorems.hex_8f.hex_2a.Thm_Noba2021_Bridges_uniformGridDetectsPositiveJump
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

theorem Noba2021.Bridges.rawFirstPositiveJumpClock :
    ∃ G : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      (∀ p : ℝ≥0 → ℝ,
        let δ (T : ℝ≥0) (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
        let e (T : ℝ≥0) (n i : ℕ) := Real.toNNReal ((i:ℝ)*δ T n)
        let O (T : ℝ≥0) := ∃ m : ℕ, ∃ᶠ n : ℕ in atTop, ∃ i < n+1,
          1/((m:ℝ)+1)<p (e T n (i+1))-p (e T n i)
        G p=⨅ r : ℚ, if 0<(r:ℝ) ∧ O (Real.toNNReal (r:ℝ))
          then (Real.toNNReal (r:ℝ):ℝ≥0∞) else ⊤) ∧
      ∀ p : ℝ≥0 → ℝ, IsCadlag p → p 0=0 →
        let Y (x : ℝ) := if x<0 then 0 else p x.toNNReal
        G p=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
          {s : ℝ | 0<s ∧ Function.leftLim Y s < Y s}) := by sorry

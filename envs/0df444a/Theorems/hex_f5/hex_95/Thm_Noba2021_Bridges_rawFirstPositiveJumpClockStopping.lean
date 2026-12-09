-- Prove2me | Theorems.hex_f5.hex_95.Thm_Noba2021_Bridges_rawFirstPositiveJumpClockStopping
-- name    : Noba2021.Bridges.rawFirstPositiveJumpClockStopping
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:13:17.388392+00:00
-- url     : https://prove2.me/theorems/f5957848-d322-59a5-9ea3-a65e62aab901
-- title:
--   The actual first positive jump is a coordinate-measurable stopping time
-- statement:
--   A strict-time event is the countable union of positive-jump grid events on earlier rational prefixes.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.rawFirstPositiveJumpClockStopping :
    ∃ G : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable G ∧
      (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
        (X : ℝ≥0 → Ω → ℝ), Adapted F X → IsStoppingTime F (fun ω => (G (fun t => X t ω):WithTop ℝ≥0))) ∧
      ∀ p : ℝ≥0 → ℝ, IsCadlag p → p 0=0 →
        let Y (x : ℝ) := if x<0 then 0 else p x.toNNReal
        G p=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
          {s : ℝ | 0<s ∧ Function.leftLim Y s < Y s}) := by sorry

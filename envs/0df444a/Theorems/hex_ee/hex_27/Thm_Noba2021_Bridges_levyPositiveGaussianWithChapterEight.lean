-- Prove2me | Theorems.hex_ee.hex_27.Thm_Noba2021_Bridges_levyPositiveGaussianWithChapterEight
-- name    : Noba2021.Bridges.levyPositiveGaussianWithChapterEight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:14:00.312414+00:00
-- url     : https://prove2.me/theorems/ee2764f2-9dbf-5d06-912e-02fcacf16578
-- title:
--   Chapter 8 compatible Lévy construction: Gaussian
-- statement:
--   Use the same genuine characteristic-exponent construction with the definition imported by Chapter 8.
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
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Complex
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levyPositiveGaussianWithChapterEight (T : ProbabilityTheory.LevyKhintchineTriple)
    (hpositive : 0 < T.gaussianVariance) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
        IsProbabilityMeasure μ ∧ IsLevyProcess X μ ∧
        (∀ t, Measurable (X t)) ∧
        ∀ (t : ℝ≥0) (ξ : ℝ),
          charFun (μ.map (X t)) ξ =
            Complex.exp ((((t : ℝ) : ℂ)) * Kyprianou.Ch01.levyTripleExponent T ξ) := by sorry

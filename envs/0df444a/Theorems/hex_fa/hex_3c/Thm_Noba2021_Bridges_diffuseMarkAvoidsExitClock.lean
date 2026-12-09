-- Prove2me | Theorems.hex_fa.hex_3c.Thm_Noba2021_Bridges_diffuseMarkAvoidsExitClock
-- name    : Noba2021.Bridges.diffuseMarkAvoidsExitClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:14:30.693633+00:00
-- url     : https://prove2.me/theorems/fa3c5333-b21b-50e2-8e4f-9d43bfd783b0
-- title:
--   DiffuseMarkAvoidsExitClock
-- statement:
--   Transfer the exact path or clock property in the first-mark renewal.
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
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.diffuseMarkAvoidsExitClock {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] [IsProbabilityMeasure μ]
    (T J : Ξ → ℝ) (hT : AEMeasurable T R) (hJ : AEMeasurable J R)
    (hLaw : R.map (fun ω => (T ω,J ω))=ρ.prod μ)
    (C : Ω → ℝ) (hC : Measurable C) :
    ∀ᵐ p ∂P.prod R,T p.2≠C p.1 := by sorry

-- Prove2me | Theorems.hex_fc.hex_c9.Thm_Kyprianou_Ch10_LampertiRepair_levy_existence_from_expanded_triplet_exponent
-- name    : Kyprianou.Ch10.LampertiRepair.levy_existence_from_expanded_triplet_exponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:42:41.646971+00:00
-- url     : https://prove2.me/theorems/fcc92996-eca6-5521-8339-c52c7a673381
-- title:
--   The genuine Lévy–Khintchine existence theorem in the explicit exponent convention
-- statement:
--   Use the actual existence theorem and state its exponent expression explicitly so independent Chapter 1 import variants do not collide.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.levy_existence_from_expanded_triplet_exponent (T : LevyKhintchineTriple) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
        IsProbabilityMeasure P ∧ IsLevyProcess X P ∧ (∀ t, Measurable (X t)) ∧
        ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X t)) ξ =
          Complex.exp (((t : ℝ) : ℂ) *
            (Complex.I * ((T.drift * ξ : ℝ) : ℂ) -
              (((T.gaussianVariance : ℝ) * ξ ^ 2 / 2 : ℝ) : ℂ) +
              ∫ y, ProbabilityTheory.levyCompensatedIntegrand ξ y ∂T.levyMeasure)) := by sorry

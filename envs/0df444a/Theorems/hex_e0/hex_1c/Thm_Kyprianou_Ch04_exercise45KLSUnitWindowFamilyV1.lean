-- Prove2me | Theorems.hex_e0.hex_1c.Thm_Kyprianou_Ch04_exercise45KLSUnitWindowFamilyV1
-- name    : Kyprianou.Ch04.exercise45KLSUnitWindowFamilyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:37:19.107743+00:00
-- url     : https://prove2.me/theorems/e01c07db-b8d7-50e0-81bd-4e7dfddcc409
-- title:
--   All countably many closed-cutoff windows have simultaneous simple unit atom representations
-- statement:
--   All countably many closed-cutoff windows have simultaneous simple unit atom representations
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- All countably many closed-cutoff Poisson windows admit simple unit atoms. -/
theorem Kyprianou.Ch04.exercise45KLSUnitWindowFamilyV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν) (e : ℕ → ℝ)
    (he : ∀ n, 0 < e n) (H : ℕ) :
    ∀ᵐ w ∂P, ∃ F : ℕ → Finset (ℝ × ℝ), ∀ n,
      (N.N w).restrict (Ioc (0:ℝ) (H:ℝ) ×ˢ {x : ℝ | e n ≤ |x|}) =
        ∑ p ∈ F n, Measure.dirac p ∧
      (∀ p, p ∈ F n ↔
        p ∈ Ioc (0:ℝ) (H:ℝ) ×ˢ {x : ℝ | e n ≤ |x|} ∧ N.N w {p} = 1) ∧
      (∀ p ∈ F n, ∀ q ∈ F n, p.1 = q.1 → p = q) := by
  sorry

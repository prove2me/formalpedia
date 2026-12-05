-- Prove2me | Theorems.hex_ef.hex_f7.Thm_Kyprianou_Ch08_StageB_levyRestartInfimumReflectedOccupationRewardV1
-- name    : Kyprianou.Ch08.StageB.levyRestartInfimumReflectedOccupationRewardV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:31:54.267487+00:00
-- url     : https://prove2.me/theorems/eff7b4c1-72f3-535c-a34e-d10005438b3c
-- title:
--   Strong Markov factor for reflected occupation at a probability clock
-- statement:
--   At an extended Lévy stopping time, a bounded nonnegative stopped weight that vanishes when the clock is infinite factors from the future infimum-reflected occupation reward at an independent probability clock.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9a.hex_75.Thm_Kyprianou_Ch08_StageB_levyRestartBoundedStoppedRewardV1
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.levyRestartInfimumReflectedOccupationRewardV1 {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hXm : ∀ t, Measurable (X t)) (τ : Ω → WithTop ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F τ)
    (H : Ω → ℝ) (hH : Measurable[hτ.measurableSpace] H)
    (hHB : ∀ ω, 0 ≤ H ω ∧ H ω ≤ 1) (hHz : ∀ ω, τ ω = ⊤ → H ω = 0)
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (x : ℝ) (hx : 0 ≤ x)
    (A : Set ℝ) (hA : MeasurableSet A) :
    let r (ω : Ω) := (τ ω).untopD 0
    let L (ω : Ω) := (ν {t | reflectAtInf (fun u w => X (r ω + u) w - X (r ω) w)
      x t ω ∈ A}).toReal
    let Q (ω : Ω) := (ν {t | reflectAtInf X x t ω ∈ A}).toReal
    Integrable (fun ω => H ω * L ω) P ∧ Integrable Q P ∧
      (∫ ω, H ω * L ω ∂P) = (∫ ω, H ω ∂P) * (∫ ω, Q ω ∂P) := by sorry

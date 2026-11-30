-- Prove2me | Theorems.hex_fd.hex_c2.Thm_Kyprianou_Ch04_exercise45OrderedTailRectWitnessV1
-- name    : Kyprianou.Ch04.exercise45OrderedTailRectWitnessV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:40:53.059203+00:00
-- url     : https://prove2.me/theorems/fdc2e56c-3932-5b78-94a8-6556366e601e
-- title:
--   exercise45OrderedTailRectWitnessV1
-- statement:
--   Construct the rectangular martingale witness on ordered cutoff and time grids.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise45OrderedTailRectWitnessV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ (b : ℝ), 0 < b → b < 1 → ∀ (T : NNReal)
      (r : ℕ → ℝ) (s : ℕ → NNReal) (k l : ℕ),
      (∀ i, 0 < r i ∧ r i < b) → Antitone r → (∀ j, s j ≤ T) → Monotone s →
      ∃ (F G : Filtration ℕ inferInstance) (M : ℕ → ℕ → Ω → ℝ),
        (∀ i ≤ k, Martingale (M i) F P) ∧
        Martingale (fun i => M i l) G P ∧
        (∀ᵐ w ∂P, ∀ i ≤ k, ∀ j ≤ l, A (r i) (s j) w-A b (s j) w = M i j w) ∧
        (∫⁻ w, (‖M k l w‖₊ : ENNReal)^2 ∂P) ≤
          ENNReal.ofReal ((T : ℝ) *
            (∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal) := by
  sorry

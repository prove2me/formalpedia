-- Prove2me | Theorems.hex_e5.hex_3a.Thm_Kyprianou_Ch10_Draft_exercise_10_2_iii_dual_two_sided_exit
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_iii_dual_two_sided_exit
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T23:18:01.878431+00:00
-- url     : https://prove2.me/theorems/e53a2955-7db4-575a-9101-70527fd22384
-- title:
--   Dual two-sided exit formula for spectrally positive Levy processes
-- statement:
--   Dual two-sided exit formula for a spectrally positive Levy process, in the Chapter 10 framework: for a process with Laplace exponent psi, no killing, a nonnegative right slope at zero, and the non-degeneracy hypothesis that psi(theta) > 0 for some theta > 0, and a continuous zero scale function W, the probability under the original law started from x that the process first exceeds z before first falling below y equals 1 - W(z - x)/W(z - y), for 0 <= y < x < z. This is the dual of the classical two-sided exit formula: spectral positivity makes downward passage creep, so the exit probability is governed by the scale function evaluated at the upward distances. It is the missing lemma for the repaired Exercise 10.2(iii): combined with optional stopping of the martingale X_t/x at the exit time, it gives the h-transformed two-point formula 1 - (y/x)(W(z-x)/W(z-y)) of the repaired part (iii). In the Feller model (psi = theta^2/2, W(y) = 2y) at x = 1, y = 0.5, z = 2 it gives 1/3, matching Brownian gambler's ruin (x - y)/(z - y).
-- source:
--   Kyprianou (2006), Chapter 8, Theorem 8.1 dual; missing lemma for the repaired Exercise 10.2(iii) (Kyprianou.Ch10.Draft.exercise_10_2_iii_repaired, c72b53e0), per part-iii/VERDICT.md (ruling-track 3).

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_2_iii_dual_two_sided_exit :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
        Levy.HasLevyLaw X →
        HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
        T.killing = 0 →
        (∃ slope : EReal,
          HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
        (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
        ∀ (x : Time), 0 < x →
          ∀ (W : Time → ℝ),
            Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W →
            Continuous W →
            ∀ (y z : ℝ), 0 ≤ y → y < (x : ℝ) → (x : ℝ) < z →
              (X.law (x : ℝ)) {ω | Kyprianou.Ch10.StageDExercises.firstAbove X z ω <
                Kyprianou.Ch10.StageDExercises.firstBelow X y ω} =
                ENNReal.ofReal (1 -
                  (W (Real.toNNReal ((z : ℝ) - (x : ℝ))) /
                    W (Real.toNNReal (z - y))))
  := by
  sorry

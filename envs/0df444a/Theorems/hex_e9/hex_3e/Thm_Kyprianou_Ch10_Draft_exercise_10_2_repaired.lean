-- Prove2me | Theorems.hex_e9.hex_3e.Thm_Kyprianou_Ch10_Draft_exercise_10_2_repaired
-- name    : Kyprianou.Ch10.Draft.exercise_10_2_repaired
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T23:01:24.611405+00:00
-- url     : https://prove2.me/theorems/e93e5cd2-351c-5de4-809f-129ee7c8e4b1
-- title:
--   Exercise 10.2 repaired: all three parts under a non-degeneracy hypothesis
-- statement:
--   Repaired restatement of Exercise 10.2 (Kyprianou, Chapter 10): the three parts of the exercise — (i) the q-resolvent identity for a spectrally positive Levy process conditioned to stay positive, (ii) the potential identity, and (iii) the two-point exit formula and transience of the conditioned process — as one conjunction under shared hypotheses. The original card (Kyprianou.Ch10.Draft.exercise_10_2) is Disproved: with the zero mechanism psi = 0 the scale condition IsZeroScaleFunction is vacuous, so W = 0 is admitted while the potential of the whole state space is infinite, and the conditioned path stays constant instead of tending to infinity. The repair inserts exactly one hypothesis after the slope hypothesis, otherwise verbatim: there exists theta > 0 with 0 < psi(theta). This excludes the zero mechanism, and by the Levy-Khintchine trichotomy it forces psi(theta) > 0 for every theta > 0, so the scale function W is pinned at every theta by Laplace uniqueness and the right inverse Phi(q) is finite for every q > 0. Part (iii) carries two further repairs: the two-point formula uses W(z - x) in place of W(x - y), i.e. 1 - (y/x)(W(z-x)/W(z-y)), and W is required to be continuous, so the scale function is pinned pointwise and not only almost everywhere. The repaired statement holds in the genuine Feller model: part (i) at x = q = 1 gives 0.426798527014 on both sides, part (ii) at x = 1, B = [0,2] gives 11/3 on both sides, and part (iii) at x = 1, y = 0.5, z = 2 gives 2/3, matching the Bessel(3) scale function.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.2; repaired twin of the Disproved card Kyprianou.Ch10.Draft.exercise_10_2 (cf26e66d), per the repair design in REPAIR_DESIGN.md (ruling-track 3, step 1). Parts repaired as Kyprianou.Ch10.Draft.exercise_10_2_i_repaired (09644532), _ii_repaired (33d3f9bb), _iii_repaired (c72b53e0).

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_2_repaired :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
        Levy.HasLevyLaw X →
        HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T →
        T.killing = 0 →
        (∃ slope : EReal,
          HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
        (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
        (∀ (x q : Time), 0 < x → 0 < q →
          ∀ (C : Conditioning.CandidateLaw Ω) (kill : Ω → Mass)
            (f : Time → Time),
            Kyprianou.Ch10.StageDExercises.IsLevyConditioning X x C →
            Killing.HasExponentialKilling (X.law (x : ℝ)) kill q →
            IndependentKilling X kill →
            Continuous f → HasCompactSupport f →
              (∫⁻ t in Set.Ici (0 : ℝ),
                ENNReal.ofReal (Real.exp (-((q : ℝ) * t))) *
                (∫⁻ ω, (f (Real.toNNReal (X.path (Real.toNNReal t) ω)) : Mass) ∂ C.tilted) ∂
                  (volume : Measure ℝ)) =
              ENNReal.ofReal
                ((Progeny.rightInverse (Mechanism.psi T) q).toReal /
                  ((q : ℝ) * (x : ℝ))) *
              (∫⁻ y in Set.Ioc (0 : ℝ) (x : ℝ),
                ENNReal.ofReal
                  (Real.exp (-((Progeny.rightInverse (Mechanism.psi T) q).toReal * y))) *
                (∫⁻ z : Mass,
                  (f (Real.toNNReal ((x : ℝ) + z.toReal - y)) : Mass) *
                  ENNReal.ofReal ((x : ℝ) + z.toReal - y) ∂
                  (X.law (x : ℝ)).map (Kyprianou.Ch10.StageDExercises.runningSup X x kill)) ∂
                    (volume : Measure ℝ))) ∧
        (∀ x : Time, 0 < x →
          ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
            Kyprianou.Ch10.StageDExercises.IsLevyConditioning X x C →
            Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W →
            ∀ B : Set ℝ, MeasurableSet B →
              (∫⁻ t in Set.Ici (0 : ℝ),
                C.tilted {ω | X.path (Real.toNNReal t) ω ∈ B} ∂
                  (volume : Measure ℝ)) =
              (∫⁻ y in B ∩ Set.Ici (0 : ℝ),
                ENNReal.ofReal ((y / (x : ℝ)) *
                  (W (Real.toNNReal y) -
                    (if y < (x : ℝ) then 0 else W (Real.toNNReal (y - (x : ℝ)))))) ∂
                  (volume : Measure ℝ))) ∧
        (CriticalMechanism (Mechanism.psi T) →
          ∀ (x : Time), 0 < x →
            ∀ (C : Conditioning.CandidateLaw Ω) (W : Time → ℝ),
              Kyprianou.Ch10.StageDExercises.IsLevyConditioning X x C →
              Kyprianou.Ch10.StageDExercises.IsZeroScaleFunction T W →
              Continuous W →
              (∀ (y z : ℝ), 0 ≤ y → y < (x : ℝ) → (x : ℝ) < z →
                C.tilted {ω | Kyprianou.Ch10.StageDExercises.firstAbove X z ω <
                  Kyprianou.Ch10.StageDExercises.firstBelow X y ω} =
                  ENNReal.ofReal (1 -
                    (y / (x : ℝ)) *
                      (W (Real.toNNReal ((z : ℝ) - (x : ℝ))) /
                        W (Real.toNNReal (z - y))))) ∧
              C.tilted {ω | Tendsto (fun t : Time => X.path t ω) atTop atTop} = 1)
  := by
  sorry

-- Prove2me | Theorems.hex_f1.hex_7b.Thm_Kyprianou_Ch10_LampertiRepair_lemma_10_14_conditioned_natural_histories_v2
-- name    : Kyprianou.Ch10.LampertiRepair.lemma_10_14_conditioned_natural_histories_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:18:20.980695+00:00
-- url     : https://prove2.me/theorems/f17b29f2-bd17-5b44-8e9f-e94543160d01
-- title:
--   Lemma 10.14: conditioned Lamperti correspondence on both natural histories
-- statement:
--   For the critical un-killed mechanism with the Grey condition, take the genuine finite-history conditioned laws of the Lévy driver and of the branching population. Use the right-continuous population version under its conditioned law. Then the reciprocal-clock forward time change on the conditioned driver has the full conditioned population path law, and the reverse occupation-clock time change on the conditioned population has the full conditioned driver path law, with the original strict negative passage convention.
-- source:
--   Kyprianou (2006), Chapter 10, Lemma 10.14.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning levyDensity levyNaturalPast populationDensity)
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.lemma_10_14_conditioned_natural_histories_v2 :
    ∀ (ΩX ΩY : Type) (mX : MeasurableSpace ΩX) (mY : MeasurableSpace ΩY),
      letI : MeasurableSpace ΩX := mX
      letI : MeasurableSpace ΩY := mY
      ∀ (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY)
        (T : Mechanism.Parameters) (XC : Time → Conditioning.CandidateLaw ΩX)
        (YC : Time → Conditioning.CandidateLaw ΩY),
      Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T →
  HasBranching Y → HasPathMarkov Y →
  HasCadlagPaths Y → HasIdentifiedMechanism Y T →
  CriticalMechanism (Mechanism.psi T) → T.killing = 0 →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
  (∀ x : Time, 0 < x →
    (XC x).original = X.law (x : ℝ) ∧
    (YC x).original = Y.law x ∧
    Conditioning.HasConditionedProbability (XC x) ∧
    Conditioning.HasConditionedProbability (YC x) ∧
    (∀ (t : Time) (A : Set ΩX), 0 < t →
      @MeasurableSet ΩX (Kyprianou.Ch10.StageDConditioning.levyNaturalPast X t) A →
      (XC x).tilted A =
        ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ)) ∧
    (∀ (t : Time) (A : Set ΩY), 0 < t →
      @MeasurableSet ΩY (naturalPast Y t) A →
      (YC x).tilted A =
        ∫⁻ ω in A, populationDensity Y 0 x t ω ∂ Y.law x)) →
  (∀ x : Time, 0 < x → ∀ᵐ w ∂(YC x).tilted, ∀ t : Time,
    ContinuousWithinAt (fun s => Y.process s w) (Ici t) t) →
  (∀ x : Time, 0 < x →
    (XC x).tilted.map
      (fun ω : ΩX => fun t : Time =>
        ENNReal.ofReal
          (X.path (Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)).toNNReal ω)) =
    (YC x).tilted.map (fun ω : ΩY => fun t : Time => Y.process t ω)) ∧
  (∀ x : Time, 0 < x →
    (YC x).tilted.map
      (fun ω : ΩY => fun t : Time =>
        encodeKilled (lampertiReverse Y ω t)) =
    (XC x).tilted.map
      (fun ω : ΩX => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path
          (Levy.firstStrictNegative X.path) t ω))) := by
  sorry

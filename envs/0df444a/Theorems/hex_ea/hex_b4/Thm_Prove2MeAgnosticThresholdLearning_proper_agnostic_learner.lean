-- Prove2me | Theorems.hex_ea.hex_b4.Thm_Prove2MeAgnosticThresholdLearning_proper_agnostic_learner
-- name    : Prove2MeAgnosticThresholdLearning.proper_agnostic_learner
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:57:41.47201+00:00
-- url     : https://prove2.me/theorems/eab42f2d-c4c2-51eb-9719-4137e040f444
-- title:
--   One proper learner with both distribution-independent bounds
-- statement:
--   For every sample size n≥1 there is a Borel Markov kernel returning a real threshold. For every labeled observation law D, the original paired-supersample conditional mutual information of its output is at most 300 nats. For every individual labeled sample its expected empirical loss is at most the comparator infimum over all real thresholds and the constant-zero rule, plus 512/√n. [Original source](https://proceedings.mlr.press/v125/steinke20b/steinke20b.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinke-zakynthinou-thresholds/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinke-zakynthinou-thresholds/LEAN_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/SteinkeZakynthinou.lean)
-- source:
--   Steinke and Zakynthinou, Reasoning About Generalization via Conditional Mutual Information, COLT 2020, §3, separately rewarded proper case of Conjecture 6, https://proceedings.mlr.press/v125/steinke20b/steinke20b.pdf

import Definitions.hex_52.hex_a7.Def_Prove2MeAgnosticThresholdLearning

open Prove2MeAgnosticThresholdLearning

open scoped BigOperators

theorem Prove2MeAgnosticThresholdLearning.proper_agnostic_learner (n : ℕ) (hn : 0 < n) :
    ∃ A : ProbabilityTheory.Kernel (Sample n) ℝ,
      ProbabilityTheory.IsMarkovKernel A ∧
      (∀ D : MeasureTheory.Measure Observation, MeasureTheory.IsProbabilityMeasure D →
        conditionalInformation A D ≤ 300) ∧
      ∀ z : Sample n, expectedLoss A z ≤
        sInf (Set.range (empiricalLoss z)) + 512 / Real.sqrt n := by sorry

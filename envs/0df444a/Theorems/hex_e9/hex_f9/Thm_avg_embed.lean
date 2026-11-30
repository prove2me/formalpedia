-- Prove2me | Theorems.hex_e9.hex_f9.Thm_avg_embed
-- name    : avg_embed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:50:14.594179+00:00
-- url     : https://prove2.me/theorems/e9f9f4b2-4bf3-5309-88e4-7146ceeea3a1
-- title:
--   avg embed: avg embed
-- statement:
--   The avg embed construction uses the avg embed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L759-L761
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L759-L761

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
set_option autoImplicit false
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}

theorem avg_embed (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (k : ℕ) (f : Fin k → Option (Fin d)) :
    avg R k (fun i => embed θ (f i)) = avgθ θ R k f := by sorry

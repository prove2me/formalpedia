-- Prove2me | Theorems.hex_fc.hex_cb.Thm_isENet_of_maximal
-- name    : isENet_of_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:49:24.315811+00:00
-- url     : https://prove2.me/theorems/fccb30eb-4588-5726-b928-711e31c886c8
-- title:
--   is ENet of maximal: is ENet of maximal
-- statement:
--   A maximal packing is a covering: if no point of `s` can be added to a packing `t`,
--       then `t` is an `eps`-net for `s`. Requires `eps ≥ 0` for the closed ball condition.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L121-L129
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L121-L129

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
noncomputable section
open Set Metric
open scoped BigOperators
open Classical
variable {A : Type*} [PseudoMetricSpace A]

theorem isENet_of_maximal {t : Finset A} {eps : ℝ} {s : Set A}
    (heps : 0 ≤ eps)
    (hmax : ∀ a ∈ s, a ∉ t → ∃ x ∈ t, dist a x ≤ eps) :
    IsENet t eps s := by sorry

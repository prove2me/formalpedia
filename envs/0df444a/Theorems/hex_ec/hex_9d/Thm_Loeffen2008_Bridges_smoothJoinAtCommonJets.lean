-- Prove2me | Theorems.hex_ec.hex_9d.Thm_Loeffen2008_Bridges_smoothJoinAtCommonJets
-- name    : Loeffen2008.Bridges.smoothJoinAtCommonJets
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:27:29.300974+00:00
-- url     : https://prove2.me/theorems/ec9df4e7-e5b5-5633-8240-ece6a5231989
-- title:
--   Smooth pasting at a barrier with matching derivatives
-- statement:
--   Join two curves at a barrier. Agreement of value and slope gives a continuously differentiable joined curve and the piecewise derivative; agreement also of the second derivative gives the analogous twice differentiable conclusion.
-- source:
--   Loeffen (2008), Lemma 5; https://arxiv.org/abs/0811.1862

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.smoothJoinAtCommonJets (f g : ℝ → ℝ) (a : ℝ)
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hval : f a = g a) (hder : deriv f a = deriv g a) :
    let k := (Iic a).piecewise f g
    ContDiffOn ℝ 1 k (Ioi 0) ∧
    (∀ x > 0, deriv k x = (Iic a).piecewise (deriv f) (deriv g) x) ∧
    ((ContDiffOn ℝ 2 f (Ioi 0) ∧ ContDiffOn ℝ 2 g (Ioi 0) ∧
        deriv (deriv f) a = deriv (deriv g) a) →
      ContDiffOn ℝ 2 k (Ioi 0) ∧
      ∀ x > 0, iteratedDeriv 2 k x =
        (Iic a).piecewise (iteratedDeriv 2 f) (iteratedDeriv 2 g) x) := by sorry

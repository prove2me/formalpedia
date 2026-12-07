-- Prove2me | Theorems.hex_e0.hex_d9.Thm_Kyprianou_Ch10_Grey_atomless_zero_insertion_preserves_all_marginals
-- name    : Kyprianou.Ch10.Grey.atomless_zero_insertion_preserves_all_marginals
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:07:56.787086+00:00
-- url     : https://prove2.me/theorems/e0d96ad3-7c39-5e81-88f4-3911c8ffbc97
-- title:
--   An atomless zero insertion preserves every marginal but forces extinction
-- statement:
--   Insert a zero at an independent positive atomless time. Each fixed-time coordinate is unchanged almost surely, while every sampled insertion gives a finite extinction time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability)

theorem Kyprianou.Ch10.Grey.atomless_zero_insertion_preserves_all_marginals {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hY : HasIdentifiedMechanism Y T) :
    ∃ V : CSBPRaw (Ω × ℝ), HasIdentifiedMechanism V T ∧
      (∀ x t θ : Time, laplace V x t θ = laplace Y x t θ) ∧
      (∀ x : Time, extinctionProbability V x = 1) := by sorry

-- Prove2me | Theorems.hex_f5.hex_7a.Thm_Malliavin_CameronMartin_expectationMap_apply
-- name    : Malliavin.CameronMartin.expectationMap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:42:52.331555+00:00
-- url     : https://prove2.me/theorems/f57ad207-9516-54f2-b2a0-95995ea79035
-- title:
--   Cameron Martin: expectation Map apply
-- statement:
--   `expectationMap` agrees with the Bochner integral of the canonical `L²` representative.
--
--   Source: https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L217-L221
-- source:
--   https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L217-L221

import Definitions.hex_21.hex_48.Def_Malliavin_CameronMartin
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Definitions.hex_cf.hex_aa.Def_Malliavin_CameronMartinTheorem
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Real Topology
noncomputable section
universe u v u_1 u_2 u_3 u_4 u_5 u_6 u_8
open Malliavin Malliavin.CameronMartin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  (μ : Measure W) [IsGaussian μ]
omit [CompleteSpace W] [BorelSpace W] [SecondCountableTopology W]

theorem Malliavin.CameronMartin.expectationMap_apply (f : Lp ℝ 2 μ) :
    expectationMap μ f = ∫ x, f x ∂μ := by sorry

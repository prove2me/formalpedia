-- Prove2me | Theorems.hex_f3.hex_8f.Thm_GaussianSobolevReal_smoothCutoffRReal_hasCompactSupport
-- name    : GaussianSobolevReal.smoothCutoffRReal_hasCompactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:47:17.771495+00:00
-- url     : https://prove2.me/theorems/f38f323d-53f7-5f72-a078-b2e9fe375000
-- title:
--   Gaussian Sobolev Real: smooth Cutoff RReal has Compact Support
-- statement:
--   The Gaussian Sobolev Real construction uses the smooth Cutoff RReal has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L457-L476
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L457-L476

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.smoothCutoffRReal_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (smoothCutoffRReal R) := by sorry

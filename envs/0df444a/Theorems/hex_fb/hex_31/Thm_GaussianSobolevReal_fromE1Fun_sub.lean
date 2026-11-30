-- Prove2me | Theorems.hex_fb.hex_31.Thm_GaussianSobolevReal_fromE1Fun_sub
-- name    : GaussianSobolevReal.fromE1Fun_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:17.01919+00:00
-- url     : https://prove2.me/theorems/fb31d1d4-0214-5b13-96d7-cab32129d585
-- title:
--   Gaussian Sobolev Real: from E1 Fun sub
-- statement:
--   fromE1Fun (g - h) = fromE1Fun g - fromE1Fun h
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L794-L797
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L794-L797

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure

theorem GaussianSobolevReal.fromE1Fun_sub (g h : GaussianSobolev.E 1 → ℝ) :
    fromE1Fun (g - h) = fromE1Fun g - fromE1Fun h := by sorry

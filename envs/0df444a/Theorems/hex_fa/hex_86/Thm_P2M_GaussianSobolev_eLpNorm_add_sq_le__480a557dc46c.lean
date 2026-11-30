-- Prove2me | Theorems.hex_fa.hex_86.Thm_P2M_GaussianSobolev_eLpNorm_add_sq_le__480a557dc46c
-- name    : P2M_GaussianSobolev_eLpNorm_add_sq_le__480a557dc46c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:18.772214+00:00
-- url     : https://prove2.me/theorems/fa86898b-4c25-5665-bad3-46a08e658654
-- title:
--   P2 M Gaussian Sobolev e Lp Norm add sq le  480a557dc46c: P2 M Gaussian Sobolev e Lp Norm add sq le  480a557dc46c
-- statement:
--   Triangle inequality for eLpNorm squared when p ≥ 1
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L78-L85
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L78-L85

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem P2M_GaussianSobolev_eLpNorm_add_sq_le__480a557dc46c (f g : E n → ℝ) (μ : Measure (E n))
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) 2 μ ^ 2 ≤ 2 * eLpNorm f 2 μ ^ 2 + 2 * eLpNorm g 2 μ ^ 2 := by sorry

alias «GaussianSobolev».«eLpNorm_add_sq_le'» := P2M_GaussianSobolev_eLpNorm_add_sq_le__480a557dc46c

-- Prove2me | Theorems.hex_dd.hex_81.Thm_Auto_aux_standardBumpComplexConvolution_coe
-- name    : Auto.aux_standardBumpComplexConvolution_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:47.045909+00:00
-- url     : https://prove2.me/theorems/dd81d5b4-efc1-41fb-8778-cbf4947e7c99
-- title:
--   Auto: aux standard Bump Complex Convolution coe
-- statement:
--   For `Auto.standardBumpProperties`, this transfers a real
--    convolution to its pointwise
--   complexification; it is used to identify the physical-side finite densities.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1580-L1598
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1580-L1598

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_standardBumpComplexConvolution_coe (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g)
    (hfnonneg : ∀ t, 0 ≤ f t) (hfle : ∀ t, f t ≤ 1) (x : ℝ) :
    ((fun t : ℝ => (f t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (fun t : ℝ => (g t : ℂ))) x =
      ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x : ℂ) := by sorry

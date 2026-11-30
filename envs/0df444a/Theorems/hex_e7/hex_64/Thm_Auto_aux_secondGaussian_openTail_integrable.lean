-- Prove2me | Theorems.hex_e7.hex_64.Thm_Auto_aux_secondGaussian_openTail_integrable
-- name    : Auto.aux_secondGaussian_openTail_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:09:36.364121+00:00
-- url     : https://prove2.me/theorems/e7640f39-e0a8-53b6-8f4c-7eed46ba75ce
-- title:
--   Auto: aux second Gaussian open Tail integrable
-- statement:
--   For `Auto.secondGaussianEstimate`, the open quadratic tail
--    is integrable.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13373-L13404
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13373-L13404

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

theorem Auto.aux_secondGaussian_openTail_integrable :
    Integrable (fun x : ℝ => if (1 / 2 : ℝ) < |x| then |x| ^ (-2 : ℝ) else 0) := by sorry

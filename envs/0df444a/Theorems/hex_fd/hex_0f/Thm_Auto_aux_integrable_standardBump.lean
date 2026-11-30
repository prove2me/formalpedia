-- Prove2me | Theorems.hex_fd.hex_0f.Thm_Auto_aux_integrable_standardBump
-- name    : Auto.aux_integrable_standardBump
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:44.081196+00:00
-- url     : https://prove2.me/theorems/fd0f7d8c-3471-5cb4-ae45-acc2cd505df4
-- title:
--   Auto: aux integrable standard Bump
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierShape`, this supplies integrability of the limiting standard bump
--   from its already-proved two-sinc majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2854-L2858
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2854-L2858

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

theorem Auto.aux_integrable_standardBump : Integrable standardBump := by sorry

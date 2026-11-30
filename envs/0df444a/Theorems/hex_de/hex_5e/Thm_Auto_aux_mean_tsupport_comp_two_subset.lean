-- Prove2me | Theorems.hex_de.hex_5e.Thm_Auto_aux_mean_tsupport_comp_two_subset
-- name    : Auto.aux_mean_tsupport_comp_two_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:56:34.631968+00:00
-- url     : https://prove2.me/theorems/de5e70f6-37ee-4e6a-b892-2996405580a5
-- title:
--   Auto: aux mean tsupport comp two subset
-- statement:
--   Pull the Fourier support `[-1,1]` back under the map `xi ↦ 2 xi`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15876-L15891
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L15876-L15891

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

theorem Auto.aux_mean_tsupport_comp_two_subset (phiHat : ℝ → ℂ)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) :
    tsupport (fun xi : ℝ => phiHat (2 * xi)) ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by sorry

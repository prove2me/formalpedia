-- Prove2me | Theorems.hex_f6.hex_5d.Thm_Auto_aux_gaussianBumpDecomposition_phiHat_continuous
-- name    : Auto.aux_gaussianBumpDecomposition_phiHat_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:41.205526+00:00
-- url     : https://prove2.me/theorems/f65d4970-98d1-5b80-b79f-25d6cdba5758
-- title:
--   Auto: aux gaussian Bump Decomposition phi Hat continuous
-- statement:
--   Auxiliary for gaussianBumpDecomposition: the Fourier transform of a W₀ function is
--   continuous.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14259-L14269
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L14259-L14269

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

theorem Auto.aux_gaussianBumpDecomposition_phiHat_continuous
    (phi phiHat : ℝ → ℂ) (hphi : MemW0 phi)
    (hphiHat : phiHat = FourierTransform.fourier phi) : Continuous phiHat := by sorry

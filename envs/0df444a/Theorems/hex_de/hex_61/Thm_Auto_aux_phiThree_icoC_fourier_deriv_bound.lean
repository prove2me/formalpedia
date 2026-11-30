-- Prove2me | Theorems.hex_de.hex_61.Thm_Auto_aux_phiThree_icoC_fourier_deriv_bound
-- name    : Auto.aux_phiThree.icoC_fourier_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:03:01.131009+00:00
-- url     : https://prove2.me/theorems/de61b2ba-1f20-589a-a644-d919e3d6beb6
-- title:
--   aux phi Three: ico C fourier deriv bound
-- statement:
--   The aux phi Three construction uses the ico C fourier deriv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2162-L2172
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L2162-L2172

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree

theorem Auto.aux_phiThree.icoC_fourier_deriv_bound (q : ℕ) (x : ℝ) :
    ‖iteratedDeriv q (FourierTransform.fourier icoC) x‖ ≤
      (2 * Real.pi) ^ q / (q + 1 : ℝ) := by sorry

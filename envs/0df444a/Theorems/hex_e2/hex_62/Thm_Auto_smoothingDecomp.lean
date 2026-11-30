-- Prove2me | Theorems.hex_e2.hex_62.Thm_Auto_smoothingDecomp
-- name    : Auto.smoothingDecomp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:39:34.485873+00:00
-- url     : https://prove2.me/theorems/e2627a8a-7fad-4ee3-b740-9d76e6839e47
-- title:
--   Auto: smoothing Decomp
-- statement:
--   **Lemma (Smoothing decomposition).**
--
--   The identity
--
--   $$
--   \mathbf{1}_{[0,1]} = \phi_0 + \sum_{k=-2}^\infty \varphi_{0,k}  + \sum_{k=-\infty}^{-1}
--   \varphi_{1,k}+ \sum_{k=-\infty}^{-1}\varphi_{2,k}.
--   $$
--
--   holds in the $L^2$ sense.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1803-L1854
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/SmoothingDecomposition.lean#L1803-L1854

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

theorem Auto.smoothingDecomp (b : windowBasedBumpFunctions) :
    aux_convergesInL2 (windowBasedBumpFunctions.smoothingPartialSum b)
      (aux_indicator (Set.Icc 0 1)) := by sorry

-- Prove2me | Theorems.hex_e5.hex_52.Thm_Auto_gaussDominationCase3
-- name    : Auto.gaussDominationCase3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:06:08.691404+00:00
-- url     : https://prove2.me/theorems/e552f47e-ac13-5f4b-b598-c5899b9cabb7
-- title:
--   Auto: gauss Domination Case3
-- statement:
--   **Proposition (Gaussian domination, intermediate case).**
--
--   The conclusion of Proposition `Auto.gaussianDominationCombined` holds in the case $\iota=(0,l)$,
--   $|l|\le\Delta_\gamma$, with the constant in (`Gaussian domination main estimate`) equal to
--
--   $$
--   C_{\text{Gaussian domination, intermediate case}}
--   =2^7e^{2\pi}
--   \tilde C_{\text{standard bump},0,2}
--   C_{\text{four scale Gaussian kernel estimate},2}
--   C_{\text{Kernel estimate for Gaussian domination}}
--   C_{\text{bump triangle},1,1,2,2}
--   C_{\text{two bump estimate},2,2}.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14131-L14136
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14131-L14136

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric

theorem Auto.gaussDominationCase3 {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) (ι : MultiplierIndex γ)
    (hzero : ι.1.1 = 0) (hvertical : ι.1.2.natAbs ≤ geometricDelta γ) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase3 := by sorry

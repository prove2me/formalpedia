-- Prove2me | Theorems.hex_fd.hex_c1.Thm_Auto_aux_fourierReal_sigmaMultiplier_negative
-- name    : Auto.aux_fourierReal_sigmaMultiplier_negative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:29:58.630259+00:00
-- url     : https://prove2.me/theorems/fdc11184-aeab-5a25-bfa1-2ab8077f16e5
-- title:
--   Auto: aux fourier Real sigma Multiplier negative
-- statement:
--   The Auto construction uses the aux fourier Real sigma Multiplier negative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4155-L4172
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4155-L4172

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_fourierReal_sigmaMultiplier_negative {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0) (u : ℝ) :
    aux_fourierReal (sigmaMultiplier γ ι i j) u =
      (Real.sqrt (Auto.gaussian
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1) * u) -
        Auto.gaussian
          ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ)) * u)) : ℂ) := by sorry

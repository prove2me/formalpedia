-- Prove2me | Theorems.hex_f9.hex_b5.Thm_Auto_aux_fourierReal_re_fourierInv_of_real_even
-- name    : Auto.aux_fourierReal_re_fourierInv_of_real_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:05:46.311842+00:00
-- url     : https://prove2.me/theorems/f9b58718-7014-5a58-bc61-8826f3325ac0
-- title:
--   Auto: aux fourier Real re fourier Inv of real even
-- statement:
--   The Auto construction uses the aux fourier Real re fourier Inv of real even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3742-L3785
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L3742-L3785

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

theorem Auto.aux_fourierReal_re_fourierInv_of_real_even
    (f : ℝ → ℂ) (hcont : Continuous f) (hint : Integrable f)
    (hinvint : Integrable (FourierTransformInv.fourierInv f))
    (hreal : ∀ xi : ℝ, ∃ r : ℝ, f xi = r)
    (heven : ∀ xi : ℝ, f (-xi) = f xi) (xi : ℝ) :
    aux_fourierReal (fun q => (FourierTransformInv.fourierInv f q).re) xi = f xi := by sorry

-- Prove2me | Theorems.hex_eb.hex_99.Thm_Auto_aux_lintegral_prod_enorm_le_eLpNorm_of_reciprocal_sum
-- name    : Auto.aux_lintegral_prod_enorm_le_eLpNorm_of_reciprocal_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:10:46.708031+00:00
-- url     : https://prove2.me/theorems/eb99d215-7fa3-524c-abf8-17c22504550a
-- title:
--   Auto: aux lintegral prod enorm le e Lp Norm of reciprocal sum
-- statement:
--   Auxiliary finite Holder inequality with individual natural exponents.  The
--   reciprocal-sum hypothesis is exactly the exponent bookkeeping needed for the
--   prism Brascamp--Lieb factors.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1979-L2016
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1979-L2016

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_lintegral_prod_enorm_le_eLpNorm_of_reciprocal_sum
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] (μ : Measure α)
    (f : ι → α → ℝ) (hf : ∀ i, AEMeasurable (f i) μ) (p : ι → ℕ)
    (hp : ∀ i, p i ≠ 0) (hsum : ∑ i, ((p i : ℝ)⁻¹) = 1) :
    ∫⁻ x, ∏ i, ‖f i x‖ₑ ∂μ ≤ ∏ i, eLpNorm (f i) (p i : ℝ≥0∞) μ := by sorry

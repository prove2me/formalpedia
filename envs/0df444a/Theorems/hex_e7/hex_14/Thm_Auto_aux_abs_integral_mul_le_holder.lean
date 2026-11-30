-- Prove2me | Theorems.hex_e7.hex_14.Thm_Auto_aux_abs_integral_mul_le_holder
-- name    : Auto.aux_abs_integral_mul_le_holder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:16:23.771046+00:00
-- url     : https://prove2.me/theorems/e714c550-a9a9-5e7b-bfe7-1818749e80ba
-- title:
--   Auto: aux abs integral mul le holder
-- statement:
--   Auxiliary real-valued Hölder estimate.  This is the Cauchy--Schwarz/Hölder
--   step used after the affine Fubini rearrangements in the cancellative kernel
--   arguments; it isolates the standard analytic inequality from those coordinate
--   calculations.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L115-L131
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L115-L131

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

theorem Auto.aux_abs_integral_mul_le_holder {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p q : ℝ} (hpq : p.HolderConjugate q) (f g : α → ℝ)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    |∫ x, f x * g x ∂μ| ≤
      (∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q) := by sorry

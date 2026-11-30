-- Prove2me | Theorems.hex_e7.hex_06.Thm_Auto_aux_measurable_doublyCancellativeCSOriginalIntegrand
-- name    : Auto.aux_measurable_doublyCancellativeCSOriginalIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:58.503662+00:00
-- url     : https://prove2.me/theorems/e706ec2a-15b4-452e-a071-2d26c59d3e89
-- title:
--   Auto: aux measurable doubly Cancellative CSOriginal Integrand
-- statement:
--   Measurability of the fully unintegrated original-coordinate integrand used
--   in the doubly-cancellative raw Fubini expansion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7269-L7317
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7269-L7317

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

theorem Auto.aux_measurable_doublyCancellativeCSOriginalIntegrand
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Measurable (aux_doublyCancellativeCSOriginalIntegrand n k hk hkn rho phi F) := by sorry

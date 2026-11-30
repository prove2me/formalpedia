-- Prove2me | Theorems.hex_e5.hex_f8.Thm_Auto_aux_memW0_singlyCancellativeExpandedKernel
-- name    : Auto.aux_memW0_singlyCancellativeExpandedKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:31.65808+00:00
-- url     : https://prove2.me/theorems/e5f83fac-8f63-5fca-b194-6802baca405e
-- title:
--   Auto: aux mem W0 singly Cancellative Expanded Kernel
-- statement:
--   The unintegrated singly-cancellative summand belongs to `W₀`.  This is the
--   tensor-product/shear input for its prism-integrand Fubini certificate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3225-L3245
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3225-L3245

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

theorem Auto.aux_memW0_singlyCancellativeExpandedKernel (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (aux_singlyCancellativeExpandedKernel k rho phi) := by sorry

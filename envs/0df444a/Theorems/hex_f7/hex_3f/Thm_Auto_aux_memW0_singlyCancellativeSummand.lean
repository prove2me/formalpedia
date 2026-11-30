-- Prove2me | Theorems.hex_f7.hex_3f.Thm_Auto_aux_memW0_singlyCancellativeSummand
-- name    : Auto.aux_memW0_singlyCancellativeSummand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:26.451942+00:00
-- url     : https://prove2.me/theorems/f73f5a6a-edfd-5ec4-8ca9-3a734c29e136
-- title:
--   Auto: aux mem W0 singly Cancellative Summand
-- statement:
--   Auxiliary `W₀` closure for one convolution summand.  It is the fibre-integral
--   part of the singly cancellative kernel construction.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3146-L3162
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3146-L3162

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

theorem Auto.aux_memW0_singlyCancellativeSummand (k : ℕ) (rho : KKernel k)
    (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (fun u : RealVector k × ℝ =>
      ∫ q : ℝ, rho (u.1, u.2 - q) * phi q) := by sorry

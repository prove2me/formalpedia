-- Prove2me | Theorems.hex_f2.hex_17.Thm_Auto_aux_monotonicityKernel_sub
-- name    : Auto.aux_monotonicityKernel_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:37.843631+00:00
-- url     : https://prove2.me/theorems/f2171c92-0ab9-4aaf-90f1-c9cc1a88e40a
-- title:
--   Auto: aux monotonicity Kernel sub
-- statement:
--   Auxiliary for Proposition `Auto.monotonicityK`, formalized as
--   `monotonicityK`.
--   It identifies the difference of the two monotonicity kernels with the kernel
--   of the pointwise difference.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9984-L10029
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9984-L10029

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

theorem Auto.aux_monotonicityKernel_sub (k : ℕ)
    (rho rhotilde : KKernel k) (hrho : MemW0 rho) (hrhotilde : MemW0 rhotilde)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    (fun u => monotonicityKernel k rhotilde phi u - monotonicityKernel k rho phi u) =
      monotonicityKernel k (fun x => rhotilde x - rho x) phi := by sorry

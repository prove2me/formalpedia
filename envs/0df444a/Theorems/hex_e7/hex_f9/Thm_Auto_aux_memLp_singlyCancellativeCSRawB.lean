-- Prove2me | Theorems.hex_e7.hex_f9.Thm_Auto_aux_memLp_singlyCancellativeCSRawB
-- name    : Auto.aux_memLp_singlyCancellativeCSRawB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:33.418289+00:00
-- url     : https://prove2.me/theorems/e7f92440-76df-4c53-9071-9e4250083b66
-- title:
--   Auto: aux mem Lp singly Cancellative CSRaw B
-- statement:
--   The B-side `L²` certificate for the weighted Cauchy--Schwarz application in
--   Proposition `Auto.singlyCancellativeKernel_memW0`.  It is used directly
--   by `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4711-L4775
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4711-L4775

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

theorem Auto.aux_memLp_singlyCancellativeCSRawB
    (n k J : ℕ) (hk : 1 ≤ k) (hkn : k < n)
    (rho : Fin J → KKernel k) (hrho : ∀ j, MemW0 (rho j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) (j : Fin J) :
    MemLp (fun p : aux_singlyCancellativeCSPairingSpace n k =>
      Real.sqrt |aux_singlyCancellativeCSRawR n k (rho j) p| *
        aux_singlyCancellativeCSRawB n k hk hkn.le F p) 2 volume := by sorry

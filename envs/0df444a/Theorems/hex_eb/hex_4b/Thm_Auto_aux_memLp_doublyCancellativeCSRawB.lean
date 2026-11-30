-- Prove2me | Theorems.hex_eb.hex_4b.Thm_Auto_aux_memLp_doublyCancellativeCSRawB
-- name    : Auto.aux_memLp_doublyCancellativeCSRawB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:11.649081+00:00
-- url     : https://prove2.me/theorems/eb4bd666-6860-4e4b-9e80-6469f8540e6a
-- title:
--   Auto: aux mem Lp doubly Cancellative CSRaw B
-- statement:
--   Auxiliary `L²` certificate for the B-factor in Proposition
--   `Auto.doublyCancellativeKernel_memW0`.  It transports the corresponding
--   raw A-factor certificate through the pairing swap, for use in the finite
--   Cauchy--Schwarz step.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7931-L7954
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7931-L7954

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

theorem Auto.aux_memLp_doublyCancellativeCSRawB
    (k : ℕ) (rho : KKernel (k + 1)) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    MemLp (fun p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) =>
      Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p| *
        aux_doublyCancellativeCSRawB k phi F p) 2 volume := by sorry

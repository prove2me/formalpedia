-- Prove2me | Theorems.hex_dc.hex_2a.Thm_Auto_aux_integrable_singlyCancellativeCSRawPairing
-- name    : Auto.aux_integrable_singlyCancellativeCSRawPairing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:27.040147+00:00
-- url     : https://prove2.me/theorems/dc2a0892-629e-4ad4-b132-38392e6a75b7
-- title:
--   Auto: aux integrable singly Cancellative CSRaw Pairing
-- statement:
--   Absolute integrability of the outer `R*A*B` pairing in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It supplies the integrability
--   input for the finite weighted Cauchy--Schwarz estimate in
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4063-L4075
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4063-L4075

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

theorem Auto.aux_integrable_singlyCancellativeCSRawPairing (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (rho : KKernel k) (hrho : MemW0 rho) (phi : ℝ → ℝ)
    (hphi : MemW0 phi) (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (fun p : aux_singlyCancellativeCSPairingSpace n k =>
      aux_singlyCancellativeCSRawR n k rho p *
        aux_singlyCancellativeCSRawA n k hk hkn phi F p *
          aux_singlyCancellativeCSRawB n k hk hkn F p) := by sorry

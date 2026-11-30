-- Prove2me | Theorems.hex_f0.hex_f6.Thm_Auto_aux_integrable_singlyCancellativeA2SourceIntegrand
-- name    : Auto.aux_integrable_singlyCancellativeA2SourceIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:37.810435+00:00
-- url     : https://prove2.me/theorems/f0f65581-a0ba-46ef-a39c-d5f974698700
-- title:
--   Auto: aux integrable singly Cancellative A2 Source Integrand
-- statement:
--   Auxiliary integrability of the grouped A² source integrand in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  This transports the already
--   integrable target expression back through the Haar-preserving grouped
--   coordinate equivalence, so that the raw A-square Fubini identity applies.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6760-L6780
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6760-L6780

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

theorem Auto.aux_integrable_singlyCancellativeA2SourceIntegrand
    (k d : ℕ) (hk : 1 ≤ k) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ) :
    Integrable (fun s : aux_singlyCancellativeA2GroupedSource k d =>
      aux_singlyCancellativeA2SourceKernelFactor k d rho phi s *
        aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s) := by sorry

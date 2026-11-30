-- Prove2me | Theorems.hex_f0.hex_39.Thm_Auto_aux_doublyCancellativeCSPairingSwap_apply
-- name    : Auto.aux_doublyCancellativeCSPairingSwap_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:07.240463+00:00
-- url     : https://prove2.me/theorems/f039d139-ec3c-4bdf-bc1d-80c33811f81b
-- title:
--   Auto: aux doubly Cancellative CSPairing Swap apply
-- statement:
--   The natural-pairing scalar swap has the expected coordinate formula. It is
--   used by `aux_doublyCancellativeCSRawB_eq_swappedRawA`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7693-L7711
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7693-L7711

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

theorem Auto.aux_doublyCancellativeCSPairingSwap_apply (k : ℕ)
    (y : RealVector (k + 1) × RealVector (k + 1)) (t : ℝ)
    (z : RealVector (k + 1 + 1 - (k + 1))) :
    aux_doublyCancellativeCSPairingSwap k (y, (t, z)) =
      (y, (coordinateSum z, fun _ : Fin (k + 1 + 1 - (k + 1)) => t)) := by sorry

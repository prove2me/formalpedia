-- Prove2me | Theorems.hex_f1.hex_1f.Thm_Auto_aux_doublyCancellativeCS_rawSourceIntegral_eq_rawPairing
-- name    : Auto.aux_doublyCancellativeCS_rawSourceIntegral_eq_rawPairing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:11.493635+00:00
-- url     : https://prove2.me/theorems/f11fec9c-69c1-4547-905c-e2d92c3925a4
-- title:
--   Auto: aux doubly Cancellative CS raw Source Integral eq raw Pairing
-- statement:
--   Auxiliary Haar-shear transport from the source-side raw integral to the exact
--   raw pairing of the two scalar brackets in the doubly-cancellative argument.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8891-L8922
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8891-L8922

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

theorem Auto.aux_doublyCancellativeCS_rawSourceIntegral_eq_rawPairing (k : ℕ)
    (rho : KKernel (k + 1)) (hrho : MemW0 rho) (phi : ℝ → ℝ)
    (hphi : MemW0 phi)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    (∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ,
      aux_doublyCancellativeCSRawSourceIntegrand k rho phi F p) =
      ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p *
          aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
            phi F p * aux_doublyCancellativeCSRawB k phi F p := by sorry

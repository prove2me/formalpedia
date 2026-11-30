-- Prove2me | Theorems.hex_e3.hex_fa.Thm_Auto_aux_doublyCancellativeCS_prismForm_eq_rawPairing
-- name    : Auto.aux_doublyCancellativeCS_prismForm_eq_rawPairing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:32:37.975178+00:00
-- url     : https://prove2.me/theorems/e3fa0afb-27c2-55b1-ac52-96cf8258cc24
-- title:
--   Auto: aux doubly Cancellative CS prism Form eq raw Pairing
-- statement:
--   Auxiliary complete raw pairing identity for the top-dimensional
--   doubly-cancellative Cauchy--Schwarz calculation. It is used to apply the
--   finite weighted Cauchy--Schwarz estimate to the exact manuscript integrand.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8929-L8962
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L8929-L8962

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

theorem Auto.aux_doublyCancellativeCS_prismForm_eq_rawPairing
    (k J : ℕ) (rho : Fin J → KKernel (k + 1))
    (phi : Fin J → ℝ → ℝ) (hrho : ∀ j, MemW0 (rho j))
    (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    prismBrascampLiebForm (k + 1 + 1) (k + 1) (by omega) (by omega)
      (doublyCancellativeKernel (k + 1 + 1) J rho phi) (fun i x => F i x) =
      ∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p *
          aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega)
            (phi j) F p * aux_doublyCancellativeCSRawB k (phi j) F p := by sorry

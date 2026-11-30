-- Prove2me | Theorems.hex_e2.hex_3f.Thm_Auto_aux_integrable_singlyCancellativeExpandedPrismIntegrand
-- name    : Auto.aux_integrable_singlyCancellativeExpandedPrismIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:42.318197+00:00
-- url     : https://prove2.me/theorems/e23fb38c-0f14-576f-8000-2f5742a51676
-- title:
--   Auto: aux integrable singly Cancellative Expanded Prism Integrand
-- statement:
--   Absolute integrability of the raw singly-cancellative prism integrand.  This
--   is the Fubini certificate used to expand the original prism form into its
--   individual convolution summands before applying Cauchy--Schwarz.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3252-L3342
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3252-L3342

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

theorem Auto.aux_integrable_singlyCancellativeExpandedPrismIntegrand
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : KKernel k) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    Integrable (fun p : ((RealVector k × ℝ) × ℝ) × RealVector n =>
      aux_singlyCancellativeExpandedKernel k rho phi p.1 *
        ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i)
            (aux_prismPullback n k hkn h i p.1.1.1 p.1.1.2 p.2)) := by sorry

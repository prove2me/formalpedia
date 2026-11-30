-- Prove2me | Theorems.hex_fb.hex_80.Thm_Auto_monotonicityK
-- name    : Auto.monotonicityK
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:34:31.872658+00:00
-- url     : https://prove2.me/theorems/fb80a76f-8577-505f-98c5-b3a01b209026
-- title:
--   Auto: monotonicity K
-- statement:
--   **Proposition (Monotonicity).**
--
--   In the situation of Proposition `Auto.positivityKernel_memW0`,
--
--   in particular, if $\rho\le \tilde{\rho}$ and
--
--   $$
--   K_\rho(u)=\int_\mathbb{R} \rho(u_{[k)}, u_{k+1}-q) \phi(u_{k}+q) \phi(q) \, dq
--   $$
--
--   then
--
--   $$
--   \Theta_{k+1}(K_\rho)(\mathbf{F}) \le \Theta_{k+1}(K_{\tilde{\rho}})(\mathbf{F})
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L10048-L10083
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L10048-L10083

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

theorem Auto.monotonicityK (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k + 1 ≤ n) (rho rhotilde : KKernel k)
    (hrho : MemW0 rho) (hrhotilde : MemW0 rhotilde)
    (_hrho_nonneg : ∀ u, 0 ≤ rho u) (hrho_le : ∀ u, rho u ≤ rhotilde u)
    (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (hF : F ∈ normalizedFunctionTuples n) :
    prismBrascampLiebForm n (k + 1) (by omega) hkn
      (monotonicityKernel k rho phi) (fun i x => F i x) ≤
      prismBrascampLiebForm n (k + 1) (by omega) hkn
        (monotonicityKernel k rhotilde phi) (fun i x => F i x) := by sorry

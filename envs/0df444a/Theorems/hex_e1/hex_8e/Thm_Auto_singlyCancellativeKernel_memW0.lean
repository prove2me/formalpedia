-- Prove2me | Theorems.hex_e1.hex_8e.Thm_Auto_singlyCancellativeKernel_memW0
-- name    : Auto.singlyCancellativeKernel_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:05.107918+00:00
-- url     : https://prove2.me/theorems/e18e1225-f97d-464e-95f1-d8609009cb70
-- title:
--   Auto: singly Cancellative Kernel mem W0
-- statement:
--   **Proposition (singly cancellative Cauchy-Schwarz).**
--
--   Let $J\ge 1$ and $1\le k<n$ be integers. For
--   $(\rho_j)_{j\in [J)}\subset W_0(\mathbb{R}^{k+1})$, and
--   $(\phi_j)_{j\in [J)}\subset W_0(\mathbb{R})$, define, for $u\in \mathbb{R}^{k+1}$,
--
--   $$
--       K(u)=\sum_{j\in[J)}\int_\mathbb{R} \rho_j(u_{[k)},u_k-q)\phi_j(q)\,dq\,.
--   $$
--
--   Then $K\in W_0(\mathbb{R}^{k+1})$ by Proposition `Auto.exists_brascamp_lieb_memW0`.
--   For $u\in \mathbb{R}^{k+2}$, define
--
--   $$
--       \tilde{K}(u)=\sum_{j\in[J)}\int_\mathbb{R}
--       |\rho_j|(u_{[k)},u_{k+1}-q)\phi_j(u_k+q)\phi_j(q)\,dq\, .
--   $$
--
--   Then $\tilde{K}\in W_0(\mathbb{R}^{k+2})$.
--   Moreover, for all $\mathbf{F}\in\mathfrak{F}$,
--
--   $$
--       |\Theta_k(K)(\mathbf{F})|^2
--       \le \Theta_{k+1}(\tilde{K})(\mathbf{F})\sum_{j\in[J)}\|\rho_j\|_1\, .
--   $$
--
--   See also `Auto.singlyCancellativeLift_memW0`,
--   `Auto.singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3203-L3210
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L3203-L3210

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

theorem Auto.singlyCancellativeKernel_memW0 (n k J : ℕ) (_hJ : 1 ≤ J) (_hk : 1 ≤ k)
    (_hkn : k < n) (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    MemW0 (singlyCancellativeKernel k J rho phi) := by sorry

-- Prove2me | Theorems.hex_f5.hex_e8.Thm_ChoresWMMS_multiscale_dual_bound
-- name    : ChoresWMMS.multiscale_dual_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:44:46.896128+00:00
-- url     : https://prove2.me/theorems/f5e847a0-6aab-58d8-ad08-399f95fe606d
-- title:
--   Multiscale dual bound $P\,(\frac{1+\ln\rho}{\rho}-\frac1r)\le(1+\ln\frac r\rho)W$ (Theorem 4.8)
-- statement:
--   This is Theorem 4.8 (multiscale fractional bound) of Nguyen, Elbassioni and Rothe, in its dual form, eq. (17) without the nonnegative endpoint term.
--
--   **Setting.** Agents $N$ have positive weights $w_j$. Chores $M$ have normalized costs $c_{ih}\ge0$ that satisfy the packing promise: for every agent $i$ there is an assignment $(B^i_j)_{j\in N}$ of all chores with $c_i(B^i_j)\le w_j$ for all $j$. Fix parameters $1<\rho<r$. Let $\lambda_i\ge0$ and $p_h\ge0$ be dual multipliers and prices with
--   $$
--   p_h\le\lambda_i\,c_{ih}\qquad\text{whenever } c_{ih}\le\rho\,w_i .
--   $$
--
--   **Statement.** With $P=\sum_hp_h$ and $W=\sum_i\lambda_iw_i$,
--   $$
--   P\Bigl(\frac{1+\ln\rho}{\rho}-\frac1r\Bigr)\ \le\ \Bigl(1+\ln\frac r\rho\Bigr)W .
--   $$
--
--   Equivalently $P\le\beta(\rho,r)\,W$ with $\beta(\rho,r)=\bigl(1+\ln\frac r\rho\bigr)\big/\bigl(\frac{1+\ln\rho}{\rho}-\frac1r\bigr)$. By LP duality (Lemma 4.3), the restricted assignment LP with eligibility threshold $\rho$ is therefore feasible with load budget $\beta(\rho,r)\,w_i$. Assignment rounding then adds at most $\rho w_i$, giving the universal $\alpha(\rho,r)=\rho+\beta(\rho,r)$ WMMS guarantee, with $\min\alpha=4.1242\ldots$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 4.1.5, Theorem 4.8 (Multiscale fractional bound), eqs. (16)-(17), p. 9.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem multiscale_dual_bound {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    (w : N → ℝ) (hw : ∀ i, 0 < w i) (c : N → M → ℝ) (hc : ∀ i h, 0 ≤ c i h)
    (hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ w j)
    (ρ r : ℝ) (hρ : 1 < ρ) (hρr : ρ < r) (lam : N → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (hdual : ∀ i h, c i h ≤ ρ * w i → p h ≤ lam i * c i h) :
    (∑ h, p h) * ((1 + Real.log ρ) / ρ - 1 / r)
      ≤ (1 + Real.log (r / ρ)) * ∑ i, lam i * w i := by sorry

end ChoresWMMS

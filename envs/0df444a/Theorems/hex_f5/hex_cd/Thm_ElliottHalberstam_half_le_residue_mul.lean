-- Prove2me | Theorems.hex_f5.hex_cd.Thm_ElliottHalberstam_half_le_residue_mul
-- name    : ElliottHalberstam.half_le_residue_mul
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:58:31.795932+00:00
-- url     : https://prove2.me/theorems/f5cdda21-fd64-5a55-b52f-23fbd8fbc570
-- title:
--   Estermann's inequality
-- statement:
--   Let $a : \mathbb{N} \to \mathbb{R}$ with $a \ge 0$, $a(1) \ge 1$ and abscissa of absolute convergence at most $1$. Suppose $L(a,s) = H(s) + \lambda/(s-1)$ for $\mathrm{Re}\,s > 1$ with $H$ entire, $\lambda \ge 0$, and $|H| \le B$ on the circle $|s - 2| = 3/2$. If $7/8 \le \beta < 1$ satisfies $\mathrm{Re}\,H(\beta) \le \lambda/(1-\beta)$, and $M \ge 1$ satisfies $4B(3/4)^M \le 1/2$, then
--   $$\frac12 \le \lambda\Big(\frac{1}{1-\beta} + M(2-\beta)^M\Big).$$
--
--   _Role:_ the core of Estermann's proof of Siegel's theorem: a non-negative Dirichlet series with a pole of small residue cannot be negative near $1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/EstermannCore.lean#L72-L195

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology Nat
open ElliottHalberstam

theorem ElliottHalberstam.half_le_residue_mul {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ha1 : 1 ≤ a 1)
    (habs : abscissaOfAbsConv (fun n ↦ (a n : ℂ)) ≤ 1)
    {H : ℂ → ℂ} (hH : Differentiable ℂ H) {lam : ℝ} (hlam : 0 ≤ lam)
    (hFH : ∀ s : ℂ, 1 < s.re → LSeries (fun n ↦ (a n : ℂ)) s = H s + lam / (s - 1))
    {B : ℝ} (hB : ∀ s ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖H s‖ ≤ B)
    {β : ℝ} (hβ : 7 / 8 ≤ β) (hβ1 : β < 1) (hneg : (H β).re ≤ lam / (1 - β))
    {M : ℕ} (hM : 1 ≤ M) (hBM : 4 * B * (3 / 4 : ℝ) ^ M ≤ 1 / 2) :
    1 / 2 ≤ lam * (1 / (1 - β) + M * (2 - β) ^ M) := by sorry

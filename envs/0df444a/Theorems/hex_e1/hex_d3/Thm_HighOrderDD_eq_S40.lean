-- Prove2me | Theorems.hex_e1.hex_d3.Thm_HighOrderDD_eq_S40
-- name    : HighOrderDD.eq_S40
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:25.149697+00:00
-- url     : https://prove2.me/theorems/e1d3f9ef-ba88-5c4b-b3fa-dc3abb3f7788
-- title:
--   Eq. (S40) (moment cancellation gives a $K$th-order low-frequency zero of $Y_\alpha$ and a $2K$th-order zero of $F_{\alpha\beta}$)
-- statement:
--   Let $y_\alpha,y_\beta$ be measurable with $|y_\alpha|,|y_\beta|\le1$ on $[0,1]$ (e.g. switching functions) whose moments vanish, $M_{\alpha,m}=M_{\beta,m}=0$ for $m=0,\dots,K-1$ (Eq. (S39)). Then for every $\omega\in\mathbb R$ and every $T\ge0$
--   $$|Y_\alpha(\omega,T)|\le\frac{T|\omega T|^K}{(K+1)!},\qquad|Y_\beta(\omega,T)|\le\frac{T|\omega T|^K}{(K+1)!},\qquad|F_{\alpha\beta}(\omega,T)|\le\frac{T^2|\omega T|^{2K}}{((K+1)!)^2}.$$
--   In particular $Y_\alpha(\omega,T)=O(T(\omega T)^K)$ and $F_{\alpha\beta}(\omega,T)=O(T^2(\omega T)^{2K})$ as $\omega T\to0$, uniformly in $T$ (Eq. (S40)).
--
--   Differences from the source:
--   - reading: Y_α(ω,T) = O(T(ωT)^K), F_αβ(ω,T) = O(T²(ωT)^{2K}) "in the low-frequency regime ωT ≪ 1" (no limit variable or uniformity stated) → O(·) as ωT → 0, uniformly in T; reason: the low-frequency regime is ωT ≪ 1; the Taylor argument (S38) is uniform in T
--   - generalization: O(·) bounds → explicit bounds T|ωT|^K/(K+1)! and T²|ωT|^{2K}/((K+1)!)² for all ω ∈ ℝ and T ≥ 0; reason: an explicit bound valid everywhere implies the O(·) statement of the reading
--   - generalization: y_α, y_β ±1-valued piecewise-constant switching functions → any measurable y_α, y_β with |y| ≤ 1 on [0,1]; reason: switching functions are such functions; the Taylor argument (S38) uses only the bound
--   - generalization: K ≥ 1, T > 0 → any K ∈ ℕ, any T ≥ 0; reason: K = 0 and T = 0 are additional instances (trivial bounds)
--   - encoding: Y_α(ω,T) = ∫_0^T y_α(t)e^{iωt} dt = T∫_0^1 y_α(τ)e^{iωTτ} dτ (S36) → the normalized form T∫_0^1 y(τ)e^{iωTτ} dτ; reason: the two forms are equal by τ = t/T
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, Supplemental Material, Eq. (S40), SM p. 5 (PDF 14)

import Mathlib
import Definitions.hex_a3.hex_56.Def_HighOrderDD_Switching
import Definitions.hex_7d.hex_d2.Def_HighOrderDD_Filter

set_option autoImplicit false

open Nat

namespace HighOrderDD

/-- **Eq. (S40)** (arXiv:2602.05343v2, Supplemental Material, SM p. 5). If the moments of the
switching functions `y_α`, `y_β` vanish up to order `K - 1` (Eq. (S39)), then for every frequency
`ω` and every time `T ≥ 0`, `|Y_α(ω, T)| ≤ T |ωT|^K / (K + 1)!` (and likewise for `Y_β`) and
`|F_{αβ}(ω, T)| ≤ T² |ωT|^{2K} / ((K + 1)!)²`; hence `Y_α(ω, T) = O(T (ωT)^K)` and
`F_{αβ}(ω, T) = O(T² (ωT)^{2K})` as `ωT → 0`, uniformly in `T`. -/
theorem eq_S40 (K : ℕ) (yα yβ : ℝ → ℝ) (hα : Measurable yα) (hβ : Measurable yβ)
    (hα1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |yα t| ≤ 1) (hβ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |yβ t| ≤ 1)
    (hmα : ∀ m < K, moment yα m = 0) (hmβ : ∀ m < K, moment yβ m = 0) :
    ∀ ω T : ℝ, 0 ≤ T →
      ‖controlAmp yα ω T‖ ≤ T * |ω * T| ^ K / (K + 1)! ∧
      ‖controlAmp yβ ω T‖ ≤ T * |ω * T| ^ K / (K + 1)! ∧
      ‖filterFn yα yβ ω T‖ ≤ T ^ 2 * |ω * T| ^ (2 * K) / ((K + 1)! : ℝ) ^ 2 := by sorry

end HighOrderDD

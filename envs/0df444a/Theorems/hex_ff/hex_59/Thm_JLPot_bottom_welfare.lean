-- Prove2me | Theorems.hex_ff.hex_59.Thm_JLPot_bottom_welfare
-- name    : JLPot.bottom_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:34.482851+00:00
-- url     : https://prove2.me/theorems/ff59f6a2-c584-5a4f-bbff-49e1607792d9
-- title:
--   Welfare decomposition at the bottom bid level
-- statement:
--   Notation as in the definition `JLPot_Framework`: bidder $j\in\{0,\dots,n\}$ has a (value, bid) law $\mu_j$ on $\mathbb R^2$, bidders are independent, $B_j$ is the bid CDF of bidder $j$, $G_j=\prod_{k\ne j}B_k$ its competing CDF, $F=\prod_k B_k$ the CDF of the highest bid $b^*$, $M=\max_j v_j$ the highest value and $\hat\gamma=\max\{0,\inf\{t:F(t)>0\}\}$.
--
--   Let `FPEq μ sel V` hold. Then
--
--   $$\sum_j \mathbb E_{(v,b)\sim\mu_j}\big[v\,G_j(b)\,\mathbf 1\{b>\hat\gamma\}\big]+\mathbb E\big[M\,\mathbf 1\{b^*\le\hat\gamma\}\big]\;\le\;\mathbb E[\text{welfare}].$$
--
--   The first term is the welfare collected when the highest bid exceeds $\hat\gamma$; the inequality says the allocation is efficient on the event $\{b^*\le\hat\gamma\}$ (all values vanish when every bid is negative, and a highest-value bidder bidding the bottom level wins).
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761 (main theorem, PoA = 1 - 1/e^2); Section 2 (bottom of the bid support)

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework

open MeasureTheory

namespace JLPot

theorem bottom_welfare {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ))
    (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (V : ℝ) (h : FPEq μ sel V) :
    (∑ j, ∫ p, (if lowBid μ < p.2 then p.1 * compCDF μ j p.2 else 0) ∂(μ j)) +
      ∫ x, (if maxBid x ≤ lowBid μ then maxVal x else 0) ∂(Measure.pi μ) ≤
      ∫ x, welfare sel x ∂(Measure.pi μ) := by sorry

end JLPot

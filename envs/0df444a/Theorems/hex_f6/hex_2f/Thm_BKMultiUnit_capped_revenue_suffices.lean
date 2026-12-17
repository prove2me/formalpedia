-- Prove2me | Theorems.hex_f6.hex_2f.Thm_BKMultiUnit_capped_revenue_suffices
-- name    : BKMultiUnit.capped_revenue_suffices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:55:44.960185+00:00
-- url     : https://prove2.me/theorems/f62f5aa2-0519-52ef-a4a6-fa8c4011d107
-- title:
--   Capped-price comparison suffices for the reserve revenue guarantee
-- statement:
--   Let $s\le m$, $0\le\Gamma\le1$, and $s\ge\Gamma m$. In a sample of $n$ bids let $K$ count the bids reaching reserve $r\ge0$. Let $W$ be the $(s+1)$-st price among $n+k$ bids. If
--   $$
--   \Gamma r\,\mathbb E[\min(m,K)]\le s\,\mathbb E[\min(r,W)],
--   $$
--   then the VCG auction selling $s$ units to $n+k$ bidders earns at least $\Gamma$ times the revenue of the $m$-unit reserve auction with $n$ bidders. Both mechanisms use independent samples of the same law. A negative reserve is interpreted with a payment floor of zero.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Definition 5.1, p. 25, Lemma 2.1, p. 9, and the revenue comparison in Proposition 5.1, Appendix E.2, pp. 48–50. The payment decomposition gives an alternative comparison above the reserve.

import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_5f.hex_e7.Def_BKMultiUnit_revOPTWith

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.capped_revenue_suffices (s m n k : ℕ) (hs : s ≤ m) (Γ r : ℝ) (hΓ : Γ ∈ Set.Icc (0:ℝ) 1)
    (halloc : Γ * (m:ℝ) ≤ s) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcap :
      ENNReal.ofReal Γ * (ENNReal.ofReal r *
        ∫⁻ v, ((min m (Finset.univ.filter (fun i : Fin n => r ≤ v i)).card:ℕ):ℝ≥0∞) ∂Measure.pi (fun _ => μ))
        ≤ (s:ℝ≥0∞) * ∫⁻ v, min (ENNReal.ofReal r) (kthHighest (s+1) v) ∂Measure.pi (fun _ : Fin (n+k) => μ)) :
    ENNReal.ofReal Γ * revOPTWith m n μ r ≤ revVCG s (n+k) μ := by sorry

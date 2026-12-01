-- Prove2me | Theorems.hex_df.hex_a6.Thm_RetailerLedMarketplaces_CapacityAllocation_cdf_quantile
-- name    : RetailerLedMarketplaces.CapacityAllocation.cdf_quantile
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:11:40.205018+00:00
-- url     : https://prove2.me/theorems/dfa6644e-6035-5d75-bf77-c876c91588d2
-- title:
--   Continuity of $G$ and the capacity quantile $v_K=G^{-1}(1-k)$
-- statement:
--   Let $\mu$ be a probability measure on $\mathbb R$ with a density with respect to Lebesgue measure and with $\mu((-\infty,c])=0$, and let $G(v)=\mu((-\infty,v])$ be its CDF. Then:
--
--   1. $\mu$ has no atoms, $G$ is continuous and nondecreasing with values in $[0,1]$, and $G(x)=0$ for $x\le c$;
--   2. for all $x\le y$,
--   $$\mu([x,\infty))=1-G(x),\qquad \mu([x,y))=G(y)-G(x).$$
--
--   For a capacity $k\in[0,1]$ let $v_K\in[c,+\infty]$ be the capacity quantile of display (3), $v_K=G^{-1}(1-k)$, taken as the largest $v\ge c$ with $G(v)\le 1-k$ when $0<k<1$, with $v_K=+\infty$ at $k=0$ and $v_K=c$ at $k=1$. Then
--
--   3. the upper tail $\{v\ge c:\ v\ge v_K\}$ has mass exactly $k$ (it is empty when $k=0$);
--   4. if $k>0$, $v_K$ is a real number $q\ge c$ with $G(q)=1-k$ and the upper tail is $[q,\infty)$;
--   5. if $k<1$, every $v\ge c$ with $G(v)\le 1-k$ satisfies $v\le v_K$.
--
--   These facts locate the lowest valuation $v_K$ the monopolist can enter when he spends all his capacity on the highest-valuation products, and supply the continuity of $G$ used to solve the threshold equations of Proposition 2.
--
--   **Formalization Note** The quantile is `capacityQuantile p d k : EReal` and the upper tail is `upperTail p`, both from the mission's `Allocation` definition file.
-- source:
--   Hervas-Drane and Shelegia, Retailer-Led Marketplaces, Management Science (2025), doi:10.1287/mnsc.2023.00315, Section 2 (product valuations distributed with CDF G and density g, p. 4) and display (3), v_K = G^{-1}(1-k), printed p. 7.

import Definitions.hex_29.hex_13.Def_RetailerLedMarketplaces_CapacityAllocation_Allocation

open MeasureTheory Set RetailerMarketplace.Entry
noncomputable section

namespace RetailerLedMarketplaces.CapacityAllocation

/-- Regularity of the valuation CDF `G` of a product law with a density, and the capacity
quantile `v_K = G⁻¹(1 - k)` of display (3): the upper tail above the quantile has mass `k`. -/
theorem cdf_quantile (p : Parameters) (d : ProductLaw p.c) :
    (∀ x : ℝ, d.measure {x} = 0) ∧
    Continuous (cdf d) ∧ Monotone (cdf d) ∧
    (∀ x : ℝ, 0 ≤ cdf d x ∧ cdf d x ≤ 1) ∧
    (∀ x : ℝ, x ≤ p.c → cdf d x = 0) ∧
    (∀ x : ℝ, d.measure (Ici x) = ENNReal.ofReal (1 - cdf d x)) ∧
    (∀ x y : ℝ, x ≤ y → d.measure (Ico x y) = ENNReal.ofReal (cdf d y - cdf d x)) ∧
    ∀ k ∈ Icc (0 : ℝ) 1,
      d.measure (upperTail p (capacityQuantile p d k)) = ENNReal.ofReal k ∧
      (k = 0 → capacityQuantile p d k = ⊤ ∧ upperTail p (capacityQuantile p d k) = ∅) ∧
      (k = 1 → capacityQuantile p d k = (p.c : EReal)) ∧
      (0 < k → ∃ q : ℝ, capacityQuantile p d k = (q : EReal) ∧ p.c ≤ q ∧ cdf d q = 1 - k ∧
        upperTail p (q : EReal) = Ici q) ∧
      (k < 1 → ∀ v : ℝ, p.c ≤ v → cdf d v ≤ 1 - k →
        (v : EReal) ≤ capacityQuantile p d k) := by sorry

end RetailerLedMarketplaces.CapacityAllocation

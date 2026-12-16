-- Prove2me | Theorems.hex_f1.hex_6a.Thm_PerishableInventory_clearing_cycles
-- name    : PerishableInventory.clearing_cycles
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:25.37958+00:00
-- url     : https://prove2.me/theorems/f16aefec-8787-5341-a144-3e1022328475
-- title:
--   Lemma 1 (clearing cycles)
-- statement:
--   Let daily demands $D_1,D_2,\dots$ be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge1$ and the costs $h>0$, $p>0$, $w\ge0$, and suppose the newsvendor target $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ is positive. Let $\alpha=\mathbb P(D\ge z^*)$, let $C^*$ be the unrestricted optimum, and let $C^*_{\rm cyc}$ be the infimum, over admissible policies whose available stock is at most $z^*$ in every period, of the expected total cost from an empty store through the first clearing demand, the first period with $D_t\ge z^*$. Then:
--
--   1. $C^*=\alpha\,C^*_{\rm cyc}$.
--   2. For every $\epsilon>0$ some stationary admissible policy with available stock in $[0,z^*]$ in every period has long-run average cost at most $C^*+\epsilon$, and also $\mathbb E\,g(Y_0)+wV\le C^*+\epsilon$, where $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$, $Y_0$ is its available stock in a period and $V$ its expected expiry per period.
--
--   This is Lemma 1 (Clearing Cycles) of Section 3.2, proved in Online Appendix A.3. It shows that stationary policies approach the optimal cost, so the paper's guarantees can be proved against a stationary policy with stock in $[0,z^*]$, whose stock and expiry have the same distribution in every period. It follows from the band and menu version (item `clearing_cycles_menu`, with $A=[0,z^*]$) and the newsvendor cap (item `newsvendor_cap`).
--
--   **Formalization Note** Demands are those of a demand environment `S`, numbered from $0$. $C^*$ is `optCost μ m h p w`, the infimum of `avgCost` over all demand environments for $\mu$ and all admissible policies on them. $C^*_{\rm cyc}$ is the infimum, over all demand environments and all policies whose available stock `stockAfterOrder` is at most $z^*$ at every date and sample point, of the lower Lebesgue integral of $\sum_{t<N}c_t$, where $c_t$ is `periodCost` and $N$ is `clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0`, the least $N\ge1$ with $D_{N-1}\ge z^*$, or $0$ if there is none, an event of probability zero. These values and $\alpha$, which is `μ (Set.Ici (nvTarget μ h p))`, lie in $[0,\infty]$. A stationary admissible policy is `StationaryPolicy μ m` from `perishable_inventory_stationary`: periods $t\in\mathbb Z$, demands with law $\mu$ that are independent of the information available when the order is placed, stock-by-age and target processes adapted to the filtration that follow the FIFO dynamics, and a joint law that is invariant under time shifts. Its long-run average cost is the $\limsup$ of $n^{-1}\,\mathbb E\sum_{t<n}c_t$ over the periods $0,\dots,n-1$, and $\mathbb E\,g(Y_0)+wV$, with $Y_0$ the stock `π.stock 0` and $V$ the mean expiry `π.meanExpiry`, enters through `ENNReal.ofReal`.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 3.2 (The Newsvendor Cap and Clearing Cycles), Lemma 1 (Clearing Cycles) and the paragraph before it, p. 9; proof in Online Appendix A.3, pp. ec4-ec5.

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem clearing_cycles (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) :
    optCost μ m h p w = μ (Set.Ici (nvTarget μ h p)) *
      ⨅ (S : DemandEnv μ) (π : Policy S)
        (_ : ∀ t ω, stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) t ≤ nvTarget μ h p),
        ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0),
          ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P ∧
    ∀ ε : ℝ, 0 < ε → ∃ π : StationaryPolicy μ m,
      (∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p) ∧
      limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n,
          ENNReal.ofReal (h * max 0 (π.stock (t : ℤ) ω - π.D (t : ℤ) ω) +
            p * max 0 (π.D (t : ℤ) ω - π.stock (t : ℤ) ω) + w * π.expiryAt (t : ℤ) ω) ∂π.P) atTop ≤
        optCost μ m h p w + ENNReal.ofReal ε ∧
      ENNReal.ofReal (∫ ω, mismatch μ h p (π.stock 0 ω) ∂π.P + w * π.meanExpiry) ≤
        optCost μ m h p w + ENNReal.ofReal ε := by sorry

end PerishableInventory

-- Prove2me | Theorems.hex_fc.hex_83.Thm_PerishableInventory_clearing_cycles_menu
-- name    : PerishableInventory.clearing_cycles_menu
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:23.964292+00:00
-- url     : https://prove2.me/theorems/fc8384e6-248e-5f00-a040-b521ec802d66
-- title:
--   Section 3.2, after Lemma 1: clearing cycles for an inventory band or a prescribed menu of targets
-- statement:
--   Let daily demands $D_1,D_2,\dots$ be i.i.d. with law $\mu$, nonnegative, with finite mean, let the shelf life be $m\ge1$ and the costs $h>0$, $p>0$, $w\ge0$, suppose the newsvendor target $z^*=\inf\{y\ge0:\mathbb P(D\le y)\ge p/(p+h)\}$ is positive, and let $\alpha=\mathbb P(D\ge z^*)$. Let $A\subseteq[0,z^*]$ be a nonempty measurable set of allowed targets, such as a finite menu or an inventory band $[a,b]$. Let $C^*_A$ be the infimum of the long-run average cost over all admissible policies whose targets lie in $A$, and $C^*_{\rm cyc}(A)$ the infimum, over the same policies, of the expected total cost from an empty store through the first clearing demand, the first period with $D_t\ge z^*$. Then:
--
--   1. $C^*_A=\alpha\,C^*_{\rm cyc}(A)$.
--   2. For every $\epsilon>0$ there is a stationary admissible policy whose targets lie in $A$ and whose available stock lies in $[0,z^*]$ in every period, with long-run average cost at most $C^*_A+\epsilon$ and with $\mathbb E\,g(Y_0)+wV\le C^*_A+\epsilon$, where $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$, $Y_0$ is its available stock in a period and $V$ its expected expiry per period.
--
--   An earlier version of the paper stated this after Lemma 1 (Clearing Cycles) in Section 3.2: the same conclusion holds for an inventory band or a prescribed menu in $[0,z^*]$, taking $C^*_{\rm cyc}$ over the corresponding policies. It combines the three steps of the proof of Lemma 1 (items `clearing_cycle_lower_bound`, `cycle_restart_stationary` and `stationary_policy_admissible`) with $\alpha>0$ from `clearing_cycle_facts`; the case $A=[0,z^*]$ gives Lemma 1 itself (item `clearing_cycles`).
--
--   **Formalization Note** Demands are those of a demand environment `S`, numbered from $0$. Both infima range over all demand environments for $\mu$ and all policies on them (`Policy S`) with every target in $A$ at every date and sample point; $C^*_A$ uses `avgCost`, and cycle costs are lower Lebesgue integrals of $\sum_{t<N}c_t$, where $c_t$ is `periodCost` and $N$ is `clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0`. These values and $\alpha$, which is `μ (Set.Ici (nvTarget μ h p))`, lie in $[0,\infty]$. A stationary admissible policy is `StationaryPolicy μ m` from `perishable_inventory_stationary` (periods $t\in\mathbb Z$, FIFO dynamics, and a joint law that is invariant under time shifts). Its long-run average cost is the $\limsup$ of $n^{-1}\,\mathbb E\sum_{t<n}c_t$ over the periods $0,\dots,n-1$, and $\mathbb E\,g(Y_0)+wV$, with $Y_0$ the stock `π.stock 0` and $V$ the mean expiry `π.meanExpiry`, enters through `ENNReal.ofReal`; it is the cost per period against which the paper's guarantees are proved.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 3.2, Lemma 1 (Clearing Cycles), p. 9, and its proof in Online Appendix A.3, pp. ec4-ec5; an earlier version of the paper stated, after Lemma 1, that the same conclusion holds for an inventory band or a prescribed menu in [0, z*].

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace PerishableInventory

theorem clearing_cycles_menu (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (hz : 0 < nvTarget μ h p) (A : Set ℝ)
    (hA : MeasurableSet A) (hAne : A.Nonempty) (hAz : A ⊆ Set.Icc 0 (nvTarget μ h p)) :
    (⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A), avgCost S m h p w π.y) =
      μ (Set.Ici (nvTarget μ h p)) *
        ⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A),
          ∫⁻ ω, ∑ t ∈ Finset.range (clearingLength (fun k => S.D k ω) (nvTarget μ h p) 0),
            ENNReal.ofReal (periodCost m h p w (fun k => S.D k ω) (fun k => π.y k ω) t) ∂S.P ∧
    ∀ ε : ℝ, 0 < ε → ∃ π : StationaryPolicy μ m,
      (∀ t ω, π.y t ω ∈ A ∧ 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p) ∧
      limsup (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∫⁻ ω, ∑ t ∈ Finset.range n,
          ENNReal.ofReal (h * max 0 (π.stock (t : ℤ) ω - π.D (t : ℤ) ω) +
            p * max 0 (π.D (t : ℤ) ω - π.stock (t : ℤ) ω) + w * π.expiryAt (t : ℤ) ω) ∂π.P) atTop ≤
        (⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A), avgCost S m h p w π.y) +
          ENNReal.ofReal ε ∧
      ENNReal.ofReal (∫ ω, mismatch μ h p (π.stock 0 ω) ∂π.P + w * π.meanExpiry) ≤
        (⨅ (S : DemandEnv μ) (π : Policy S) (_ : ∀ t ω, π.y t ω ∈ A), avgCost S m h p w π.y) +
          ENNReal.ofReal ε := by sorry

end PerishableInventory

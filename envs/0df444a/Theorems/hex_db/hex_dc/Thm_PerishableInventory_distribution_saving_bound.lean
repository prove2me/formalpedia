-- Prove2me | Theorems.hex_db.hex_dc.Thm_PerishableInventory_distribution_saving_bound
-- name    : PerishableInventory.distribution_saving_bound
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T18:51:22.57972+00:00
-- url     : https://prove2.me/theorems/dbdcad03-e5b4-50e5-8505-cff4e20dfe9b
-- title:
--   Proof of Theorem 1, Steps 2 to 4, for a stock distribution: the saving against the block target under a charge hypothesis
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), fix a block length $L\ge m$, let $k=L-m+1$, $H_L(u)=\mathbb E P_L(u)/k$, let $C_L^{\rm blk}(s)=g(s)+wH_L(s)$ be the block objective of eq. (8), let $s_L^{\rm blk}$ minimize it over $[0,z^*]$, $B_L=C_L^{\rm blk}(s_L^{\rm blk})$, and let $x_L\in(0,1)$ solve $\psi(x_L)=k/L$, where $\psi(x)=\mathrm e(1-x)x^{x/(1-x)}$. Let $\nu$ be a probability law on $[0,\infty)$ with $\int g\,d\nu<\infty$, and let $V\ge0$ and $\eta\ge0$. If for all $0\le s\le r\le z^*$
--
--   $$H_L(s)\,\nu([r,\infty))+H'_{L,+}(s)\int\min\{(y-s)^+,r-s\}\,\nu(dy)\le\frac LkV+\eta,$$
--
--   then
--
--   $$(1-x_L)\big(B_L-B\big)\le\int g\,d\nu+wV-B+\frac{wk}{L}\,\eta,$$
--
--   where $g(y)=h\,\mathbb E(y-D)^++p\,\mathbb E(D-y)^+$ and $B$ is the newsvendor cost. This is Steps 2 to 4 of the proof of Theorem 1 and eq. (9) in the source paper, stated for a stock distribution: there $\nu$ is the law of the stock $Y_0$ of a stationary policy, $V$ its expected expiry per period, $\eta=0$, and the hypothesis is Lemma B.1. With $\Delta_L=B_L-B>0$, $X=(B_L-g(y))^+/\Delta_L$ and $G(v)=\nu(X\ge v)$, the hypothesis at $s=s_L(u)$, $r=s_L(v)$ gives (B.6) with $Q=\frac w{\Delta_L}(\frac LkV+\eta)$, eq. (B.7) gives $\int_{x_L}^1G\le Q\,k/L$, and $B_L-\int g\,d\nu\le\Delta_L\int_0^1G$. In the time-averaged route to eq. (9), $\nu$ is the average of the laws of $Y_0,\dots,Y_{n-1}$ under any admissible policy and the hypothesis, with $\eta$ of order $L/n$, comes from the item `time_average_expiry_charge`.
--
--   **Formalization Note** $C_L^{\rm blk}$ is `blockObjective S m L h p w` for a demand environment `S`, and $H_L$ is passed as `H` with its defining equation on `S`; $H'_{L,+}(s)$ is `derivWithin H (Set.Ici s) s` and the error $\eta$ is `e`. The stock law $\nu$ is a probability measure on $\mathbb R$ with $\nu((-\infty,0))=0$ for which `mismatch μ h p` is integrable. The root $x_L$ is passed as a real $x$ with $0<x<1$ and $\mathrm e(1-x)x^{x/(1-x)}=k/L$. When $B_L\le B$ the claim holds because $g\ge B$ on all of $\mathbb R$, $V\ge0$ and $\eta\ge0$. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Online Appendix B.1, proof of Theorem 1 and eq. (9) (time-averaged variant), Steps 2 to 4, eqs. (B.6) and (B.7), pp. ec9-ec13.

import Mathlib
import Definitions.hex_72.hex_da.Def_perishable_inventory_calibration

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem distribution_saving_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) (L : ℕ) (hL : m ≤ L)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hψ : Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) = ((L - m + 1 : ℕ) : ℝ) / L)
    (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Icc 0 (nvTarget μ h p))
    (hmin : ∀ s ∈ Set.Icc 0 (nvTarget μ h p),
      blockObjective S m L h p w s₀ ≤ blockObjective S m L h p w s)
    (H : ℝ → ℝ)
    (hH : ∀ u : ℝ, H u =
      (∫ ω, packing m L (fun k => S.D k ω) (fun _ => u) ∂S.P) / ((L - m + 1 : ℕ) : ℝ))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Iio 0) = 0)
    (hgν : Integrable (fun y => mismatch μ h p y) ν) (V e : ℝ) (hV : 0 ≤ V) (he : 0 ≤ e)
    (hcharge : ∀ s r : ℝ, 0 ≤ s → s ≤ r → r ≤ nvTarget μ h p →
      H s * (ν (Set.Ici r)).toReal +
          derivWithin H (Set.Ici s) s * ∫ y, min (max 0 (y - s)) (r - s) ∂ν
        ≤ (L : ℝ) / ((L - m + 1 : ℕ) : ℝ) * V + e) :
    (1 - x) * (blockObjective S m L h p w s₀ - nvCost μ h p)
      ≤ ∫ y, mismatch μ h p y ∂ν + w * V - nvCost μ h p
        + w * ((L - m + 1 : ℕ) : ℝ) / L * e := by sorry

end PerishableInventory

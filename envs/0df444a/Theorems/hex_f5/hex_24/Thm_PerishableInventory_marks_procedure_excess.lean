-- Prove2me | Theorems.hex_f5.hex_24.Thm_PerishableInventory_marks_procedure_excess
-- name    : PerishableInventory.marks_procedure_excess
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-12-13T18:52:27.359694+00:00
-- url     : https://prove2.me/theorems/f5241c0f-d89e-5392-8116-dcb17380ca8f
-- title:
--   Proposition 2: the expected extra cost of the computed base stock is at most $(z^*-z_w^*)H_{\rm cal}/\sqrt{\widehat n}$
-- statement:
--   Under the assumptions of Theorem 1 (i.i.d. nonnegative daily demand with law $\mu$ and finite mean, shelf life $m\ge1$, costs $h>0$, $p>0$, $w\ge0$), let $z^*$ be the newsvendor target, $z_w^*=F^{-1}(p/(p+h+w))$, $H_{\rm cal}=\max\{p,h+w\}$, and let $\widehat s$ be the base stock returned by the procedure of Proposition 2 with $\widehat n$ iterations, run on the demands of a demand environment as simulated draws. Then
--
--   $$\mathbb E_{\rm train}\,C(\widehat s)\ \le\ C_1+\frac{(z^*-z_w^*)^+\,H_{\rm cal}}{\sqrt{\widehat n}},$$
--
--   where $C(s)$ is the long-run average cost of the base stock $s$ and $C_1$ the best base-stock cost. This is the calibration bound in the proof of Proposition 2 of the source paper: conditional on the current level, the slope estimate from one clearing cycle has mean equal to a subgradient of $C$ and absolute value at most $H_{\rm cal}$, a best fixed target lies in $[z_w^*,z^*]$, and projected subgradient steps with $\eta=(z^*-z_w^*)/(H_{\rm cal}\sqrt{\widehat n})$ give $\mathbb E\,C(\widehat s)-C_1\le(z^*-z_w^*)H_{\rm cal}/\sqrt{\widehat n}$. When $z^*\le z_w^*$ the procedure returns $z^*$, which is then a best fixed target.
--
--   **Formalization Note** The procedure is `markStock` from `perishable_inventory_marks`; the root $x$ of Theorem 1 enters only through $\widehat n$ = `markIterations h p w x`, and $z_w^*$ is `calibLow μ h p w`. The demand law $\mu$ is a probability measure on $\mathbb R$ with $\mu((-\infty,0))=0$ (nonnegative demand) and finite mean, and the costs satisfy $h>0$, $p>0$, $w\ge0$; these are the standing assumptions of Section 3 of the paper.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, arXiv:2612.23335 (https://arxiv.org/abs/2612.23335), Section 4.1, Proposition 2 and the procedure after it, p. 12; proof in Online Appendix B.2, Steps 1 and 2, pp. ec13-ec14.

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem marks_procedure_excess (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (S : DemandEnv μ) :
    ∫⁻ ω, avgCost S m h p w (fun _ _ => markStock μ m h p w x (fun i => S.D i ω)) ∂S.P
      ≤ menuCost μ m h p w 1 +
          ENNReal.ofReal (max 0 (nvTarget μ h p - calibLow μ h p w) * markBound h p w /
            Real.sqrt (markIterations h p w x)) := by sorry

end PerishableInventory

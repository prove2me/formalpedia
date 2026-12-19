-- Prove2me | Theorems.hex_f4.hex_87.Thm_AutobidInapprox_label_gadget_approx_second
-- name    : AutobidInapprox.label_gadget_approx_second
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:57:04.099046+00:00
-- url     : https://prove2.me/theorems/f4876eef-3062-5e35-bbd6-7c453b5dc689
-- title:
--   Lemma 3.6 under $\beta$-approximate equilibria: second highest multiplier $\le (M|\Sigma|+K)/((1-\beta)K)$
-- statement:
--   Remark 2.7 of the paper states that the Section 3 reduction carries over to approximate autobidding equilibria (Definition 2.5). This theorem carries out that remark for the key step of the label assignment gadget, Lemma 3.6, in the case where the gadget's maximum multiplier equals $M$.
--
--   Fix a finite label set $\Sigma$ and parameters $\eta>0$, $M\ge1$, $K>0$. The **label assignment gadget** (5) has one autobidder per label $\sigma\in\Sigma$ and $|\Sigma|+1$ items. Autobidder $\sigma$ values item $\sigma$ at $\eta M$, every other label item at $\eta$, and the extra item at $\eta K$.
--
--   Let $0\le\beta<1$, and let $(\boldsymbol m,\boldsymbol x)$ be a $\beta$-approximate autobidding equilibrium of the gadget. Then the second highest multiplier $m_{(2)}=\max_{\sigma\ne\sigma'}\min\{m_\sigma,m_{\sigma'}\}$ satisfies
--   $$(1-\beta)\,K\,m_{(2)}\le M|\Sigma|+K,\qquad\text{that is,}\qquad m_{(2)}\le\frac{M|\Sigma|+K}{(1-\beta)K}.$$
--   For $K\gg M|\Sigma|$ and small $\beta$ the right-hand side is close to $1$. So, just as for exact equilibria, at most one label can be activated with a large multiplier, and the gadget still encodes a (partial) label assignment.
--
--   **Formalization Note** The bound uses the aggregate approximate RoS constraint of all autobidders of the gadget. This allows the extra item to be split among several winners. The constant $M|\Sigma|+K$ is the total value of the gadget's items divided by $\eta$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.6 (p. 12, proof pp. 26-27, second case), valuation profile (5), Definition 2.5 and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Label assignment under approximate equilibria** (arXiv:2602.09110v1, Lemma 3.6, second case,
and Remark 2.7). In any `β`-approximate autobidding equilibrium (Definition 2.5) of the label
assignment gadget (5) with `η > 0`, `M ≥ 1`, `K > 0` and `β < 1`, the second highest multiplier
`m₂` satisfies `(1 − β) K m₂ ≤ M |Σ| + K`; so `m₂ ≤ (M|Σ| + K)/((1 − β) K) ≈ 1` when `K ≫ M|Σ|`. -/
theorem label_gadget_approx_second {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ : β < 1) (m : L → ℝ) (x : L → Option L → ℝ)
    (h : (labelGadget L η M K).IsApproxEquilibrium β m x) :
    (1 - β) * K * secondHighest m ≤ M * Fintype.card L + K := by
  sorry

end AutobidInapprox

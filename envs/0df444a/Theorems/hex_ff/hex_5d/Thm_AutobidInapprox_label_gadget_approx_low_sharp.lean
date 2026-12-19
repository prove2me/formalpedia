-- Prove2me | Theorems.hex_ff.hex_5d.Thm_AutobidInapprox_label_gadget_approx_low_sharp
-- name    : AutobidInapprox.label_gadget_approx_low_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:14:53.2287+00:00
-- url     : https://prove2.me/theorems/ff5dc51f-4f32-5753-afd2-0c6bf67cabdc
-- title:
--   Low label multipliers can reach $1/(1-\beta)$ under $\beta$-approximate equilibria
-- statement:
--   This result quantifies how far the "low" side of the label-gadget dichotomy can drift under **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). For exact equilibria, Lemma 3.6 shows that every label multiplier is either close to $1$ or equal to $M$. The [approximate dichotomy](p2m:theorem/6a2802ac-99b2-5ab6-b0f6-277b520ddb63) replaces this by $m_\sigma\le1+\epsilon'$ or $m_\sigma\ge(1-\beta)M$.
--
--   Consider the label assignment gadget (equation (5), Table 1) with two labels $\sigma\in\{0,1\}$ and scale $\eta=1$. Autobidder $\sigma$ values the shared item at $K$, its own item at $M$, and the other label's item at $1$. Let $0\le\beta<1$, $M\ge1$, $K>0$, and assume
--
--   $$
--   \frac K2+M\ \le\ (1-\beta)\,M\Big(\frac K2+1\Big).
--   $$
--
--   Set
--
--   $$
--   t=\frac{K/2+M}{(1-\beta)(K/2+1)}.
--   $$
--
--   Then the common multiplier $m_0=m_1=t$ is part of a $\beta$-approximate autobidding equilibrium of the gadget, and
--
--   $$
--   t\ \ge\ \frac1{1-\beta}.
--   $$
--
--   Consequently, a low threshold $1+\epsilon'$ in the approximate dichotomy must satisfy $1+\epsilon'\ge1/(1-\beta)$, which matches the hypothesis $(1-\beta)^2(|\Sigma|+K)(1+\epsilon')\ge M|\Sigma|+K$ of the approximate dichotomy up to one factor of $1-\beta$. The RoS slack of Definition 2.5 lets every label autobidder pace up to $1/(1-\beta)$ times its exact-equilibrium multiplier.
--
--   **Formalization Note** In the equilibrium, the shared item is split equally and each label autobidder wins its own item. The RoS constraint holds with equality.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.6 and its proof (pp. 12-13), equation (5) and Table 1 (p. 12); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **How large a "low" label multiplier can be under approximate equilibria** (arXiv:2602.09110v1,
Lemma 3.6 and its proof, pp. 12-13, Table 1; Definition 2.5 and Remark 2.7). For the label
assignment gadget with two labels, `η = 1`, `0 ≤ β < 1`, `M ≥ 1`, `K > 0` and
`K/2 + M ≤ (1 − β) M (K/2 + 1)`, the common multiplier
`t = (K/2 + M)/((1 − β)(K/2 + 1))` for both labels is part of a `β`-approximate autobidding
equilibrium, and `t ≥ 1/(1 − β)`. Hence the "low" side of the approximate dichotomy
(`m_σ ≤ 1 + ε'`, `label_gadget_dichotomy_approx`) can only hold if `1 + ε' ≥ 1/(1 − β)`. -/
theorem label_gadget_approx_low_sharp (β M K : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hM : 1 ≤ M)
    (hK : 0 < K) (hKM : K / 2 + M ≤ (1 - β) * M * (K / 2 + 1)) :
    (∃ x : Fin 2 → Option (Fin 2) → ℝ, (labelGadget (Fin 2) 1 M K).IsApproxEquilibrium β
        (fun _ => (K / 2 + M) / ((1 - β) * (K / 2 + 1))) x) ∧
      1 / (1 - β) ≤ (K / 2 + M) / ((1 - β) * (K / 2 + 1)) := by
  sorry

end AutobidInapprox

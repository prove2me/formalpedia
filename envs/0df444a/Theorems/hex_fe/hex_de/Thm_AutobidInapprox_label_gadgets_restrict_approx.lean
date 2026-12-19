-- Prove2me | Theorems.hex_fe.hex_de.Thm_AutobidInapprox_label_gadgets_restrict_approx
-- name    : AutobidInapprox.label_gadgets_restrict_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:03:00.798179+00:00
-- url     : https://prove2.me/theorems/fede6cd7-07ae-5631-92f4-7174021e1368
-- title:
--   Side-by-side label gadgets restrict to $\beta$-approximate equilibria of each gadget (Lemma 3.7 under Def. 2.5)
-- statement:
--   This is the conservative-extension step (Lemma 3.7) for **approximate** autobidding equilibria (Definition 2.5), specialized to several label assignment gadgets placed side by side, as in the reductions of Sections 3.3 and 4.1.
--
--   Let $\Sigma$ be a finite set of labels, $d\in\mathbb N$, and $\eta>0$, $M\ge1$, $K>0$, $\beta<1$. The instance $\mathcal G_d$ consists of $d$ copies of the label assignment gadget (5). Its autobidders are pairs $(k,\sigma)$ and its items are pairs $(k,j)$, with $k\in[d]$, $\sigma\in\Sigma$, $j\in\{1,\dots,|\Sigma|+1\}$. Autobidder $(k,\sigma)$ values item $(k,j)$ exactly as autobidder $\sigma$ values item $j$ in (5), and values items of the other gadgets at $0$.
--
--   If $(m,x)$ is a $\beta$-approximate autobidding equilibrium of $\mathcal G_d$, then for every gadget $k$ the restriction
--
--   $$
--   \sigma\mapsto m_{(k,\sigma)},\qquad (\sigma,j)\mapsto x_{(k,\sigma),(k,j)}
--   $$
--
--   is a $\beta$-approximate autobidding equilibrium of the single gadget (5).
--
--   So every soundness property of the label assignment gadget under Definition 2.5 holds gadget by gadget in $\mathcal G_d$. In particular, [Lemma 3.6 for approximate equilibria](p2m:theorem/c61dabcb-d77a-5a89-9402-60e7327863d3) applies to each copy. This is the approximate counterpart of how the paper applies Lemma 3.7 to the label assignment gadgets.
--
--   **Formalization Note** The side-by-side instance is `labelGadgets d L η M K`. The two preconditions of the [approximate conservative extension lemma](p2m:theorem/cea108f4-f871-5a7f-8578-b0bc2f1e1e29) are derived from the near-top condition: a bidder bids $0$ on another gadget's items, where that gadget's own bidders bid positively.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.7 (p. 13, proof p. 27) applied to the label assignment gadgets (5) of Sections 3.3 (p. 14) and 4.1 (p. 19); Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Each label gadget of a side-by-side family is a conservative extension, for approximate
equilibria** (arXiv:2602.09110v1, Lemma 3.7 applied to the label assignment gadgets of Sections 3.3
and 4.1, with Definition 2.5 per Remark 2.7). If `(m, x)` is a `β`-approximate autobidding
equilibrium of `d` label assignment gadgets side by side (`η > 0`, `M ≥ 1`, `K > 0`, `β < 1`), then
for every gadget `k`, the restriction `σ ↦ m (k, σ)`, `(σ, j) ↦ x (k, σ) (k, j)` is a
`β`-approximate autobidding equilibrium of the single label assignment gadget (5). -/
theorem label_gadgets_restrict_approx (d : ℕ) {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ : β < 1) (m : Fin d × L → ℝ)
    (x : Fin d × L → Fin d × Option L → ℝ)
    (h : (labelGadgets d L η M K).IsApproxEquilibrium β m x) (k : Fin d) :
    (labelGadget L η M K).IsApproxEquilibrium β (fun σ => m (k, σ))
      (fun σ j => x (k, σ) (k, j)) := by
  sorry

end AutobidInapprox

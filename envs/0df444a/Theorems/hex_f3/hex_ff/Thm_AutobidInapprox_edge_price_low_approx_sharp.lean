-- Prove2me | Theorems.hex_f3.hex_ff.Thm_AutobidInapprox_edge_price_low_approx_sharp
-- name    : AutobidInapprox.edge_price_low_approx_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:40:10.181068+00:00
-- url     : https://prove2.me/theorems/f3ff632d-8a77-5c27-8831-825db48b052b
-- title:
--   Edge payment $(1+\epsilon)/M$ is attained when all labels are low
-- statement:
--   This shows that the upper bound in the third part of the [edge-price lemma under approximate equilibria](p2m:theorem/153962b8-eb3e-5a2d-b5f9-360d5a521cd7) is attained. That part says that if every label autobidder of an edge satisfies $m_{e,\sigma}\le1+\delta$, then in every $\beta$-approximate equilibrium (Definition 2.5, Remark 2.7) the edge autobidder pays at most $(1+\delta)/M$ for its edge item. In the paper this is the "at most $(1+\epsilon)/M$ otherwise" of the revenue bound (7).
--
--   Let $\epsilon>0$ and $\beta\ge0$ with $\beta(1+\epsilon)\le\epsilon$, and let $M>1+\epsilon$ with $M\ge1/(1-\beta)^2$. Assume also
--
--   $$
--   (1+\epsilon)\Big(1-\frac{1+\beta}M\Big)\le\frac{1+\beta}{(1-\beta)^2}-\frac{1+\epsilon}M .
--   $$
--
--   Consider the instance with three autobidders and two items, maximum multiplier $M$, no reserve prices, and values
--
--   | | edge item | incumbent item |
--   |---|---|---|
--   | edge autobidder $E$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent autobidder | $0$ | $1$ |
--   | label autobidder $c$ | $1/M$ | $0$ |
--
--   It contains an edge gadget (Tables 4 and 5) with one label autobidder. Then there is a $\beta$-approximate autobidding equilibrium with $m_c=1+\epsilon$ in which the edge autobidder wins the whole edge item and pays exactly
--
--   $$
--   x_{E,e}\,p_e=\frac{1+\epsilon}M .
--   $$
--
--   Together with the [lower-bound example](p2m:theorem/0c1e04a2-8e95-5d87-b02d-df7dd8aae600), where the payment is exactly $1-\beta$, both bounds of the edge-price lemma are attained.
--
--   **Formalization Note** This is the equilibrium of the [tightness example for Lemma 3.13, second case](p2m:theorem/c2f9a6f0-69b9-510a-9b65-81b8292ef363), with multipliers $(Mp/(1+\epsilon),p^2,1+\epsilon)$ where $p=1/(1-\beta)$. Here it is read off at the edge item.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Table 4 and revenue bound (7) (pp. 14-15); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **The edge-price upper bound `(1 + δ)/M` is attained** (arXiv:2602.09110v1, Table 4 and revenue
bound (7), pp. 14-15: "at most (1 + ε)/M otherwise"; Definition 2.5 and Remark 2.7).
`edge_price_approx` shows that the edge autobidder pays at most `(1 + δ)/M` for its edge item when
every label autobidder has `m_{e,σ} ≤ 1 + δ`. With `δ = ε` this is attained: under the hypotheses below
there is an instance with three autobidders and two items containing an edge gadget (edge autobidder
`0`, incumbent autobidder `1`, one label autobidder `2` with `m_2 = 1 + ε`, edge item `0`, incumbent
item `1`) and a `β`-approximate autobidding equilibrium in which the edge autobidder wins the whole
edge item and pays exactly `(1 + ε)/M` for it. -/
theorem edge_price_low_approx_sharp (ε β M : ℝ) (hε : 0 < ε) (hβ0 : 0 ≤ β)
    (hβ : β * (1 + ε) ≤ ε) (hM : 1 + ε < M) (hM2 : 1 / (1 - β) ^ 2 ≤ M)
    (hX : (1 + ε) * (1 - (1 + β) / M) ≤ (1 + β) / (1 - β) ^ 2 - (1 + ε) / M) :
    ∃ (I : Instance (Fin 3) (Fin 2)) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 2 → ℝ),
      I.M = M ∧ EdgeGadget I ε 0 1 (fun _ : Unit => (2 : Fin 3)) 0 1 ∧
      I.IsApproxEquilibrium β m x ∧ m 2 = 1 + ε ∧
      x 0 0 = 1 ∧ x 0 0 * I.highestOther m 0 0 = (1 + ε) / M := by
  sorry

end AutobidInapprox

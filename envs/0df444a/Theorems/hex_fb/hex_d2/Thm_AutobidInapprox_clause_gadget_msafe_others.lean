-- Prove2me | Theorems.hex_fb.hex_d2.Thm_AutobidInapprox_clause_gadget_msafe_others
-- name    : AutobidInapprox.clause_gadget_msafe_others
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:29:15.717565+00:00
-- url     : https://prove2.me/theorems/fbd22c0d-4020-5980-8811-dfe86e87a031
-- title:
--   Clause gadget: incumbent $m_{\mathrm{safe}}=0$, labels $m_{\mathrm{safe}}=(1-\mu)M$
-- statement:
--   This theorem computes the safe multipliers (Definition 4.7, Item 2) of the autobidders other than the clause autobidder in the clause gadget used in the proof of Theorem 4.9.
--
--   The clause gadget has the clause autobidder $C$, the incumbent clause autobidder, and $k$ active label autobidders, with multiplier cap $M$:
--
--   | | clause item | incumbent clause item |
--   |---|---|---|
--   | clause autobidder $C$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent clause autobidder | $0$ | $1$ |
--   | each active label autobidder | $1/M$ | $0$ |
--
--   **Statement.** Let $\epsilon>0$ and $1+\epsilon<M$. Then:
--
--   1. no interval $[1,m]$ is pacing dominated for the incumbent clause autobidder, so its safe multiplier is $0$;
--   2. every active label autobidder $l$ has
--   $$
--   m_{\mathrm{safe},l} = (1-\mu)\,M .
--   $$
--
--   The incumbent clause item is contested. When $C$ bids exactly $1$ on it (multiplier $M/(1+\epsilon)$), the incumbent ties with multiplier $1$, so it can never be sure to obtain the item at multiplier $1$. A label autobidder, by contrast, can never hold a highest bid: on the clause item $C$ bids at least $1+\epsilon>1\ge m_l/M$, and on the incumbent clause item its value is $0$ while $C$'s bid is positive. So all of its intervals below the cap are dominated. Together with the formula $m_{\mathrm{safe},C}=(1-\mu)M/(1+\epsilon)$ for the clause autobidder, this gives every safe multiplier in the gadget. In particular Item 2 of Definition 4.7 constrains only $C$ and the label autobidders, and Lemma 4.8's update rules cannot be used by the incumbent clause autobidder.
--
--   **Formalization Note** The gadget is the platform definition `clauseGadget k ε M : Instance (Fin (k + 2)) (Fin 2)` (autobidder `1` is the incumbent, autobidders `l ∉ {0,1}` are the labels), and safe multipliers are `msafe μ i` with $\sup\emptyset=0$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definitions 4.6-4.7 (pp. 20-21); clause gadget of Section 4.1 (p. 20) and Table 5 (p. 15), proof of Theorem 4.9 (p. 34)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Safe multipliers of the other autobidders in the clause gadget** (arXiv:2602.09110v1,
Definitions 4.6-4.7, pp. 20-21, for the clause gadget of Section 4.1 and Table 5 used in the proof
of Theorem 4.9). Let `1 + ε < M`. In the clause gadget with `k` active label autobidders:
1. the incumbent clause autobidder (autobidder `1`) has no pacing dominated interval, so
   `m_{safe} = 0`: the incumbent clause item is contested by the clause autobidder;
2. every active label autobidder `l` (autobidder `l ∉ {0, 1}`) can never hold a highest bid, so every
   interval `[1, m]` with `m < M` is pacing dominated and `m_{safe,l} = (1 − μ) M`. -/
theorem clause_gadget_msafe_others (k : ℕ) (ε μ M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) :
    (clauseGadget k ε M).msafe μ 1 = 0 ∧
      ∀ l : Fin (k + 2), l ≠ 0 → l ≠ 1 → (clauseGadget k ε M).msafe μ l = (1 - μ) * M := by
  sorry

end AutobidInapprox

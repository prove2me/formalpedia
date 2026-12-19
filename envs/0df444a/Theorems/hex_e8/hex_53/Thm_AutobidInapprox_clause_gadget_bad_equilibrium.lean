-- Prove2me | Theorems.hex_e8.hex_53.Thm_AutobidInapprox_clause_gadget_bad_equilibrium
-- name    : AutobidInapprox.clause_gadget_bad_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:41:58.270689+00:00
-- url     : https://prove2.me/theorems/e853bcbf-c813-5e8b-ab55-dcd9431877d8
-- title:
--   Without Item 2 the clause gadget has an equilibrium of welfare $(1+\epsilon)(1+1/M)$
-- statement:
--   This theorem exhibits an equilibrium of the clause gadget of Theorem 4.9 that is only about half efficient. In the isolated gadget it violates Item 2 of Definition 4.7 (multipliers at least the safe multipliers).
--
--   The clause gadget has the clause autobidder $C$, the incumbent clause autobidder and $k\ge0$ active label autobidders, with multiplier cap $M$:
--
--   | | clause item | incumbent clause item |
--   |---|---|---|
--   | clause autobidder $C$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent clause autobidder | $0$ | $1$ |
--   | each active label autobidder | $1/M$ | $0$ |
--
--   **Statement.** Let $\epsilon>0$ and $1+\epsilon<M$. The multipliers $m_C = M$ and $m_i = 1$ for every other autobidder, with $C$ winning both items, form an autobidding equilibrium (Definition 2.1) of welfare
--   $$
--   \mathrm{LWel}(x) = (1+\epsilon)\Big(1+\frac1M\Big),
--   $$
--   whereas the optimal welfare is $2+\epsilon$. Moreover, for every $\mu < 1-1/M$, each label autobidder $l$ has multiplier $1 < m_{\mathrm{safe},l} = (1-\mu)M$, so this equilibrium violates Item 2 of Definition 4.7.
--
--   When the label autobidders bid minimally, $C$ buys the clause item for only $1/M$. The surplus lets it afford the whole incumbent clause item at price $1$, so the item goes to the autobidder that values it at only $(1+\epsilon)/M$. As $\epsilon\to0$ and $M\to\infty$ the welfare ratio tends to $2$, the price-of-anarchy bound of Proposition 2.6. In the isolated gadget, Item 2 forces the label autobidders to bid at least $(1-\mu)M$. That raises $C$'s price for the clause item to about $1$ and rules out this equilibrium; the safe-multiplier equilibrium of `clause_gadget_welfare` loses only $\epsilon$.
--
--   **Formalization Note** The gadget is `clauseGadget k ε M`; the safe multipliers are `msafe μ l`, computed in `clause_gadget_msafe_others`.
--
--   **Scope.** This statement concerns the clause gadget in isolation, where the label autobidders have $m_{\mathrm{safe}}=(1-\mu)M$. In the full reductions of Section 4 the label autobidders also take part in the label assignment gadget and have $m_{\mathrm{safe}}=0$ (`msafe_zero_of_matching`). There Item 2 constrains only the clause autobidder, which is how the proof of Theorem 4.9 uses it (p. 34). Bad equilibria of this kind do not affect Theorem 4.9: its YES case needs only one good responsive sequence.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.7 Item 2 (p. 21), Definition 2.1 (p. 8), Table 5 (p. 15), Section 4.1 (p. 20), proof of Theorem 4.9 (pp. 34-36), Proposition 2.6 (p. 10)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Without Item 2 the clause gadget has a half-efficient equilibrium** (arXiv:2602.09110v1,
Definition 4.7, Item 2, and the proof of Theorem 4.9, pp. 21, 34-36; cf. Proposition 2.6). Let
`ε > 0` and `1 + ε < M`. In the clause gadget with any number `k` of active label autobidders, the
multipliers `M` for the clause autobidder and `1` for every other autobidder, with the clause
autobidder winning both items, form an autobidding equilibrium of welfare `(1 + ε)(1 + 1/M)`,
roughly half of the optimal `2 + ε`. It violates Item 2 of Definition 4.7: for `μ < 1 − 1/M` every
label autobidder bids below its safe multiplier `(1 − μ) M`. -/
theorem clause_gadget_bad_equilibrium (k : ℕ) (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) :
    ∃ (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ),
      (clauseGadget k ε M).IsEquilibrium m x ∧
      (clauseGadget k ε M).welfare x = (1 + ε) * (1 + 1 / M) ∧
      ∀ μ : ℝ, μ < 1 - 1 / M → ∀ l : Fin (k + 2), l ≠ 0 → l ≠ 1 →
        m l < (clauseGadget k ε M).msafe μ l := by
  sorry

end AutobidInapprox

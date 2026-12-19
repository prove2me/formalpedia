-- Prove2me | Theorems.hex_fc.hex_ce.Thm_AutobidInapprox_clause_gadget_bad_sequence
-- name    : AutobidInapprox.clause_gadget_bad_sequence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:47:28.701915+00:00
-- url     : https://prove2.me/theorems/fcce1195-4571-5fc7-be08-a1c5b9ff5523
-- title:
--   Item 2 of Definition 4.7 is the only obstruction to a welfare-$(1+\epsilon)(1+1/M)$ sequence in the clause gadget
-- statement:
--   This theorem shows that, in the clause gadget of Theorem 4.9 taken in isolation, Item 2 of Definition 4.7 (multipliers at least the safe multipliers) is what rules out an inefficient constant learning sequence.
--
--   The clause gadget has the clause autobidder $C$, the incumbent clause autobidder and $k\ge1$ active label autobidders, with multiplier cap $M$:
--
--   | | clause item | incumbent clause item |
--   |---|---|---|
--   | clause autobidder $C$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent clause autobidder | $0$ | $1$ |
--   | each active label autobidder | $1/M$ | $0$ |
--
--   **Statement.** Let $k\ge1$, $\epsilon>0$, $1+\epsilon<M$, $T\ge1$, $\beta\ge0$, let $\alpha$ be arbitrary, and let $\mu<1-1/M$. There is a sequence $(m^{(t)},x^{(t)})_{t\in[T]}$ with the following properties.
--
--   1. It is a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1).
--   2. Its welfare is
--   $$
--   \frac1T\sum_{t=1}^{T}\mathrm{LWel}(x^{(t)}) = (1+\epsilon)\Big(1+\frac1M\Big).
--   $$
--   3. It is **not** an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7).
--
--   The sequence repeats, at every round, the equilibrium in which $C$ uses multiplier $M$, every other autobidder uses multiplier $1$, and $C$ wins both items. It satisfies every requirement of Definition 4.7 that comes from Definition 4.1. It fails Item 2, because each label autobidder bids with multiplier $1$ below its safe multiplier $(1-\mu)M$.
--
--   Its welfare tends to $1$ as $\epsilon\to0$ and $M\to\infty$, against an optimum of $2+\epsilon$. So on the isolated gadget, sequences satisfying only Definition 4.1 can be as bad as the trivial factor $2$ of Proposition 2.6.
--
--   **Formalization Note** The gadget is `clauseGadget k ε M`. Item 2 is the second conjunct of `IsResponsive`, and the sequence is constant in $t$.
--
--   **Scope.** This statement concerns the clause gadget in isolation, where the label autobidders have $m_{\mathrm{safe}}=(1-\mu)M$. In the full reductions of Section 4 the label autobidders also take part in the label assignment gadget and have $m_{\mathrm{safe}}=0$ (`msafe_zero_of_matching`). There Item 2 constrains only the clause autobidder, which is how the proof of Theorem 4.9 uses it (p. 34). Bad equilibria of this kind do not affect Theorem 4.9: its YES case needs only one good responsive sequence.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.7 Items 1-2 (p. 21), Definition 4.1 (pp. 18-19), Table 5 (p. 15), proof of Theorem 4.9 (pp. 34-36), Proposition 2.6 (p. 10)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical

namespace AutobidInapprox

/-- In the clause gadget with at least one active label autobidder, the constant sequence of the
equilibrium in which the clause autobidder takes both items is a `β`-approximate second-price
sequence of welfare `(1+ε)(1+1/M)`, but it is not an `(α, β, μ)`-approximate responsive learning
sequence (Definition 4.7) when `μ < 1 - 1/M`: Item 2 is the only obstruction. -/
theorem clause_gadget_bad_sequence (k : ℕ) (hk : 1 ≤ k) (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M)
    (T : ℕ) (hT : 1 ≤ T) (α β μ : ℝ) (hβ : 0 ≤ β) (hμ : μ < 1 - 1 / M) :
    ∃ (m : ℕ → Fin (k + 2) → ℝ) (x : ℕ → Fin (k + 2) → Fin 2 → ℝ),
      (clauseGadget k ε M).IsSecondPriceSeq T β m x ∧
      (clauseGadget k ε M).seqWelfare T x = (1 + ε) * (1 + 1 / M) ∧
      ¬ (clauseGadget k ε M).IsResponsive T α β μ m x := by
  sorry

end AutobidInapprox

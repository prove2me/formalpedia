-- Prove2me | Theorems.hex_f9.hex_d2.Thm_AutobidInapprox_signal_gadget_eps_bound
-- name    : AutobidInapprox.signal_gadget_eps_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:11:58.38978+00:00
-- url     : https://prove2.me/theorems/f9d259dd-cdc6-5d86-98a9-575f7ded68c7
-- title:
--   Lemmas C.1–C.2: '$\varepsilon$ small enough' means $\varepsilon<(1-\gamma)/4$
-- statement:
--   This makes explicit the phrase "when $\varepsilon$ is small enough" in the proofs of Lemmas C.1 and C.2, the NAND and NOT gadgets under reserve prices set to $\gamma$-approximate signals.
--
--   Let $\gamma<1$ and $0<\varepsilon<\frac{1-\gamma}{4}$. Then the output autobidder's payment is strictly below its value in each low-input case:
--
--   1. (Lemma C.1, both inputs in $[1,1+\varepsilon]$) $\quad 1+\gamma+2\varepsilon\gamma+3\varepsilon<2+2\varepsilon$;
--   2. (Lemma C.1, exactly one input in $[1,1+\varepsilon]$) $\quad \tfrac12+\gamma\bigl(\tfrac12+\varepsilon\bigr)+1+3\varepsilon<2+2\varepsilon$;
--   3. (Lemma C.2, input in $[1,1+\varepsilon]$) $\quad \gamma(1+\varepsilon)+1+2\varepsilon<2+\varepsilon$.
--
--   In each case the left-hand side is the total payment of the output autobidder for the first items, which carry the signal reserves $\gamma(\frac12+\varepsilon)$, respectively $\gamma(1+\varepsilon)$. The right-hand side is their total value. Because the RoS constraint is slack, maximal pacing forces the output autobidder to bid with multiplier $M$, as both lemmas require. The explicit threshold $\varepsilon<(1-\gamma)/4$ shows that the admissible $\varepsilon$ shrinks linearly as the signal accuracy $\gamma$ approaches $1$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proofs of Lemma C.1 (p. 37-38: payments 1+gamma+2eps gamma+3eps and 1/2+gamma(1/2+eps)+1+3eps vs value 2+2eps) and Lemma C.2 (p. 38: gamma(1+eps)+1+2eps vs 2+eps)

import Mathlib

namespace AutobidInapprox

/-- **"When `ε` is small enough" in Lemmas C.1 and C.2** (arXiv:2602.09110v1, pp. 37–38). For
`γ < 1` and `0 < ε < (1 − γ)/4`, the output autobidder's payment is strictly below its value in
each low-input case, so maximal pacing forces multiplier `M`:
(C.1, both inputs low) `1 + γ + 2εγ + 3ε < 2 + 2ε`;
(C.1, one input low) `1/2 + γ(1/2 + ε) + 1 + 3ε < 2 + 2ε`;
(C.2, input low) `γ(1 + ε) + 1 + 2ε < 2 + ε`. -/
theorem signal_gadget_eps_bound (γ ε : ℝ) (hγ1 : γ < 1) (hε0 : 0 < ε)
    (hε : ε < (1 - γ) / 4) :
    1 + γ + 2 * ε * γ + 3 * ε < 2 + 2 * ε ∧
    1 / 2 + γ * (1 / 2 + ε) + 1 + 3 * ε < 2 + 2 * ε ∧
    γ * (1 + ε) + 1 + 2 * ε < 2 + ε := by sorry

end AutobidInapprox

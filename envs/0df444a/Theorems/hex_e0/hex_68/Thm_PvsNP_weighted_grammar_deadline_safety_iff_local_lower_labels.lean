-- Prove2me | Theorems.hex_e0.hex_68.Thm_PvsNP_weighted_grammar_deadline_safety_iff_local_lower_labels
-- name    : PvsNP.weighted_grammar_deadline_safety_iff_local_lower_labels
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T22:00:27.065219+00:00
-- url     : https://prove2.me/theorems/e0686c5d-d6ba-59ac-81d9-cbc646d8050b
-- title:
--   Excluding weighted grammar derivations by a deadline is equivalent to local lower labels
-- statement:
--   Consider a grammar with nonnegative integer production weights. Every production has zero, one, or two children, and a derivation's weight is the sum over its productions. Fix a start symbol $S$ and a deadline $T$.
--
--   There is no derivation of $S$ with weight at most $T$ exactly when there are labels $d_A\in[0,T+1]$ for the symbols, with $d_S=T+1$, such that every production from $A$ with children $B_1,\ldots,B_k$ and weight $w$ satisfies
--
--   $$
--   d_A\le w+\sum_{j=1}^k d_{B_j}.
--   $$
--
--   This gives a finite table of local inequalities for checking a binary deadline in a finite weighted grammar.
-- source:
--   Donald E. Knuth, A Generalization of Dijkstra's Algorithm (1977), https://doi.org/10.1016/0020-0190(77)90002-3. The local certificate is the capped shortest-derivation formulation.

import Mathlib

open scoped BigOperators

set_option autoImplicit false

theorem PvsNP.weighted_grammar_deadline_safety_iff_local_lower_labels {Symbol : Type} (leaf : Symbol → ℕ → Prop)
    (step : Symbol → Symbol → ℕ → Prop) (split : Symbol → Symbol → Symbol → ℕ → Prop)
    (cost : Symbol → ℕ → Prop) (start : Symbol) (deadline : ℕ) :
    let closed := fun cost : Symbol → ℕ → Prop =>
      (∀ a w, leaf a w → cost a w) ∧
      (∀ a b w n, step a b w → cost b n → cost a (w+n)) ∧
      (∀ a b c w n m, split a b c w → cost b n → cost c m → cost a (w+n+m))
    closed cost →
    (∀ r, closed r → ∀ a n, cost a n → r a n) →
    ((¬ ∃ n ≤ deadline, cost start n) ↔ ∃ label : Symbol → ℕ,
      (∀ a, label a ≤ deadline+1) ∧ label start = deadline+1 ∧
      (∀ a w, leaf a w → label a ≤ w) ∧
      (∀ a b w, step a b w → label a ≤ w + label b) ∧
      (∀ a b c w, split a b c w → label a ≤ w + label b + label c)) := by sorry

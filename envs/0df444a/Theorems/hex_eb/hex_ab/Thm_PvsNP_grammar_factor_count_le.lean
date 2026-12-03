-- Prove2me | Theorems.hex_eb.hex_ab.Thm_PvsNP_grammar_factor_count_le
-- name    : PvsNP.grammar_factor_count_le
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-03T00:21:07.182866+00:00
-- url     : https://prove2.me/theorems/ebaba9bf-6c1d-5aa6-8dad-62c7716e75f3
-- title:
--   Distinct factors of a straight-line grammar
-- statement:
--   A straight-line grammar has g productions listed in dependency order. Each expansion has length at most one or is the concatenation of two earlier expansions. For k at least two, any set of distinct length-k contiguous factors of one expansion has cardinality at most g(k−1).
-- source:
--   Rule-boundary counting, related to Kempa and Prezza, At the Roots of Dictionary Compression: String Attractors, STOC 2018.

import Mathlib

set_option autoImplicit false

theorem PvsNP.grammar_factor_count_le {α : Type} [DecidableEq α] (g k : ℕ)
    (expand : Fin g → List α) (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i))
    (root : Fin g) (factors : Finset (List α)) (nontrivial : 2 ≤ k)
    (occurs : ∀ w ∈ factors, w.length = k ∧ w <:+: expand root) :
    factors.card ≤ g * (k - 1) := by sorry

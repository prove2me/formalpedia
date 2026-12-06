-- Prove2me | Theorems.hex_df.hex_d8.Thm_PvsNP_rule224_exact_history_from_clipped_ranges
-- name    : PvsNP.rule224_exact_history_from_clipped_ranges
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:44:22.938478+00:00
-- url     : https://prove2.me/theorems/dfd8f717-201d-51ac-9091-e2a9aad89e56
-- title:
--   The whole Rule 224 history follows from clipped shifted intervals
-- statement:
--   Let the binary rule $F(a,b,c)=a\land(b\lor c)$ update a row on the integer line. Suppose the initial occupied sites are precisely the union of ranges $[a,b]$ from a list of triples $(a,b,c)$. Provide a capacity at each site that is positive exactly at the occupied sites. At an occupied site $j$, require its capacity to equal one plus the capacity at $j+1$ when $j+1$ is occupied, or one plus the capacity at $j+2$ otherwise. Within each range $[a,b]$, require the capacity at $j$ to be $c-j+1$.
--
--   Then the cell $(t,i)$ is occupied exactly when some range in the list satisfies
--
--   $$
--   a\le i-t\le b,\qquad i\le c.
--   $$
--
--   The local capacity conditions permit a single interval description to answer all space-time queries.
-- source:
--   Henryk Fukś, Deterministic solution formulae for elementary CA rules, Rule 168 (reflection of Rule 224), https://lie.ac.brocku.ca/~hfuks/solvableca.html. The clipped whole-history formula follows from the moving-frame path characterization.

import Mathlib

set_option autoImplicit false

theorem PvsNP.rule224_exact_history_from_clipped_ranges (seed : ℤ → Prop) (state : ℕ → ℤ → Prop) (capacity : ℤ → ℕ)
    (ranges : List (ℤ × ℤ × ℤ))
    (initial : ∀ i, state 0 i ↔ seed i)
    (update : ∀ t i, state (t+1) i ↔ state t (i-1) ∧ (state t i ∨ state t (i+1)))
    (occupied : ∀ i, seed i ↔ 0 < capacity i)
    (afterOne : ∀ i, seed i → seed (i+1) → capacity i = capacity (i+1) + 1)
    (afterTwo : ∀ i, seed i → ¬ seed (i+1) → capacity i = capacity (i+2) + 1)
    (inside : ∀ i, seed i ↔ ∃ v ∈ ranges, v.1 ≤ i ∧ i ≤ v.2.1)
    (affine : ∀ v ∈ ranges, ∀ i, v.1 ≤ i → i ≤ v.2.1 →
      (capacity i : ℤ) = v.2.2 - i + 1)
    (t : ℕ) (i : ℤ) :
    state t i ↔ ∃ v ∈ ranges, v.1 ≤ i - (t : ℤ) ∧ i - (t : ℤ) ≤ v.2.1 ∧ i ≤ v.2.2 := by sorry

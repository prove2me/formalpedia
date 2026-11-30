-- Prove2me | Theorems.hex_de.hex_db.Thm_exact_expected_query_frontier_for_fixed_weight_recovery
-- name    : exact_expected_query_frontier_for_fixed_weight_recovery
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:27:20.402942+00:00
-- url     : https://prove2.me/theorems/dedb9831-3dd6-5022-b793-c09d8ae532b6
-- title:
--   Exact expected-query frontier for fixed-weight recovery
-- statement:
--   An unknown finite binary word has k negative and l positive coordinates, both nonzero. With per-input expected query budget b, the best worst-case probability of recovering the entire word is min(1,g+(1−g)b/Q), where g=1/binomial(k+l,k) and Q=k+l−k/(l+1)−l/(k+1).
-- source:
--   Formalized research result, inventory entry P02-01.

import Definitions.hex_a7.hex_b6.Def_B66P0201
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open TwoClassRecovery

theorem exact_expected_query_frontier_for_fixed_weight_recovery (k l : ℕ) (hk : 0<k) (hl : 0<l) (budget : ℝ) (hbudget : 0≤budget) : (∀ (n : ℕ) (p : Fin n → Policy k l) (w : Fin n → ℝ), (∀ i,0≤w i) → (∑ i,w i)=1 → (∑ i,w i*(performance (p i)).1)≤budget → (∑ i,w i*(performance (p i)).2)≤envelope k l budget) ∧ (performance (full k l)=(fullCost k l,1)) ∧ (∃ t : ℝ, 0≤t ∧ t≤1 ∧ t*fullCost k l≤budget ∧ (1-t)*guessRate k l+t=envelope k l budget) := by sorry

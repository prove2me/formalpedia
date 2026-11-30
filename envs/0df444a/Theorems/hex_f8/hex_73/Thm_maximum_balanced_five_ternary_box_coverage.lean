-- Prove2me | Theorems.hex_f8.hex_73.Thm_maximum_balanced_five_ternary_box_coverage
-- name    : maximum_balanced_five_ternary_box_coverage
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:42:17.747136+00:00
-- url     : https://prove2.me/theorems/f873b69a-8ac0-587f-9aa4-1fe430d70fcd
-- title:
--   Exact coverage of five balanced ternary boxes
-- statement:
--   For d ≥ 10, consider five boxes in {0,1,2}^d, each forbidding one symbol per coordinate. Require the five forbidden symbols at each coordinate to have multiplicities 2,2,1. Writing d=5m+r, 0≤r<5, the maximum size of the union is 5·2^d−(10+2r)·2^m.
-- source:
--   Formalized research result, inventory entry P09-01.

import Definitions.hex_ab.hex_45.Def_B66P0901
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open scoped BigOperators
open P0901

theorem maximum_balanced_five_ternary_box_coverage (d : ℕ) (hd : 10≤d) : IsGreatest {n : ℕ | ∃ c : Layout d, (∀ j,balanced (c j)) ∧ (covered c).card=n} (bound d) := by sorry

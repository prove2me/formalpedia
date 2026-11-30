-- Prove2me | Theorems.hex_ea.hex_a7.Thm_BN_sum_sum_ite_eq_pair
-- name    : BN.sum_sum_ite_eq_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:29:27.520648+00:00
-- url     : https://prove2.me/theorems/eaa76570-81e0-59dd-bfb3-2b033c69d3d2
-- title:
--   BN: sum sum ite eq pair
-- statement:
--   The BN construction uses the sum sum ite eq pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L87-L89
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L87-L89

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
omit [LinearOrder n]

theorem BN.sum_sum_ite_eq_pair (f : n → n → ℝ) (i j : n) :
    ∑ p, ∑ q, (if p = i ∧ q = j then f p q else 0) = f i j := by sorry

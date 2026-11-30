-- Prove2me | Theorems.hex_ee.hex_8e.Thm_V7_Stage2_dyadic_geometric_sum_le_endpoint
-- name    : V7.Stage2.dyadic_geometric_sum_le_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:36.314045+00:00
-- url     : https://prove2.me/theorems/ee8e0b13-e9a3-52ae-92b7-29981729b94b
-- title:
--   Stage2: dyadic geometric sum le endpoint
-- statement:
--   A dependency-pure finite dyadic sum.  The right hand side is the exact
--   coefficient frozen into the V7 controller carriers.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2/Geometric.lean#L49-L84
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2/Geometric.lean#L49-L84

import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Definitions.hex_a6.hex_54.Def_V7_Proofs_Stage2_Geometric
set_option autoImplicit true
open V7
open V7.Stage2
open scoped BigOperators

theorem V7.Stage2.dyadic_geometric_sum_le_endpoint {a beta : ℝ}
    (ha : 0 < a) (hbeta : 0 ≤ beta) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), ((2 : ℝ) ^ j * beta) ^ a ≤
      (((2 : ℝ) ^ J * beta) ^ a) / (1 - (2 : ℝ) ^ (-a)) := by sorry

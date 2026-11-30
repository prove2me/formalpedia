-- Prove2me | Theorems.hex_ec.hex_be.Thm_PvsNP_exists_zero_sketch_outside_small_set
-- name    : PvsNP.exists_zero_sketch_outside_small_set
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T02:13:37.124399+00:00
-- url     : https://prove2.me/theorems/ecbee3be-78c0-43a3-bf68-6ec477be2ee2
-- title:
--   A zero sketch fiber escapes any sufficiently small forbidden set
-- statement:
--   Given an additive homomorphism between finite groups, suppose the number of forbidden inputs multiplied by the output cardinality is strictly less than the input cardinality. Then some input outside the forbidden set maps to zero.
-- source:
--   Finite-group counting for shared linear sketches in a restricted truth-table query model.

import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

set_option autoImplicit false

theorem PvsNP.exists_zero_sketch_outside_small_set
    {Input Output : Type} [AddGroup Input] [AddGroup Output]
    [Fintype Input] [Fintype Output] [DecidableEq Input]
    (sketch : Input →+ Output) (forbidden : Finset Input)
    (small : Fintype.card Output * forbidden.card < Fintype.card Input) :
    ∃ x, sketch x = 0 ∧ x ∉ forbidden := by sorry

-- Prove2me | Theorems.hex_e5.hex_9d.Thm_SphereOddDegree_perm_two_eq_one_or_fixedpointfree
-- name    : SphereOddDegree.perm_two_eq_one_or_fixedpointfree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:06:58.024441+00:00
-- url     : https://prove2.me/theorems/e59d065f-e5e3-55a5-934e-ee3ba6098f45
-- title:
--   Sphere Odd Degree: perm two eq one or fixedpointfree
-- statement:
--   **Every permutation of a two-point set is either the identity or the swap.**
--   Phrased without `DecidableEq`: a permutation of a type with exactly two elements
--   is either the identity or fixed-point-free (and a fixed-point-free permutation of
--   a two-element set is exactly the transposition of its two elements).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L155-L175
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L155-L175

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.perm_two_eq_one_or_fixedpointfree {α : Type*} [Finite α] (h : Nat.card α = 2)
    (p : Equiv.Perm α) : p = 1 ∨ ∀ x, p x ≠ x := by sorry

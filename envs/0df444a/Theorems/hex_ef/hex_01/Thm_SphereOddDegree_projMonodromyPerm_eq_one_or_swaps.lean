-- Prove2me | Theorems.hex_ef.hex_01.Thm_SphereOddDegree_projMonodromyPerm_eq_one_or_swaps
-- name    : SphereOddDegree.projMonodromyPerm_eq_one_or_swaps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:06:57.167183+00:00
-- url     : https://prove2.me/theorems/ef01c18d-c000-55a2-8bb4-2c9f7f03c1d9
-- title:
--   Sphere Odd Degree: proj Monodromy Perm eq one or swaps
-- statement:
--   **Two-sheet dichotomy of the monodromy.** For a loop `γ` at `x`, the
--   monodromy permutation of the two-element fibre is either the identity (the loop
--   preserves both sheets of the cover) or fixed-point-free (the loop swaps the two
--   sheets). This is `perm_two_eq_one_or_fixedpointfree` applied to the fibre, whose
--   cardinality is two.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L254-L257
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L254-L257

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.projMonodromyPerm_eq_one_or_swaps (n : ℕ) {x : RP n}
    (γ : Path.Homotopic.Quotient x x) :
    projMonodromyPerm n γ = 1 ∨ ∀ e, projMonodromyPerm n γ e ≠ e := by sorry

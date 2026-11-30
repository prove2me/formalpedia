-- Prove2me | Theorems.hex_ff.hex_2a.Thm_SphereOddDegree_SphereSuspensionTower_orientation_iso
-- name    : SphereOddDegree.SphereSuspensionTower.orientation_iso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:19:40.750053+00:00
-- url     : https://prove2.me/theorems/ff2a2bd3-3667-5140-ae86-f9d9986483a5
-- title:
--   Sphere Suspension Tower: orientation iso
-- statement:
--   The Sphere Suspension Tower construction uses the orientation iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L115-L116
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/SphereTopHomologyReduction.lean#L115-L116

import Definitions.hex_61.hex_42.Def_NRR_OddSphereDegree_SphereTopHomology
import Mathlib.Algebra.Category.ModuleCat.Products
import Definitions.hex_37.hex_61.Def_NRR_OddSphereDegree_SphereTopHomologyReduction
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.SphereSuspensionTower.orientation_iso (T : SphereSuspensionTower)
    (n : ℕ) (hn : 1 ≤ n) : T.orientation.iso n hn = T.iso n hn := by sorry

attribute [defeq] SphereOddDegree.SphereSuspensionTower.orientation_iso

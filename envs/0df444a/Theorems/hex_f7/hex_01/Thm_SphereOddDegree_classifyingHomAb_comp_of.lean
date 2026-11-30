-- Prove2me | Theorems.hex_f7.hex_01.Thm_SphereOddDegree_classifyingHomAb_comp_of
-- name    : SphereOddDegree.classifyingHomAb_comp_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:43:41.619233+00:00
-- url     : https://prove2.me/theorems/f70116a5-c5e8-567d-91e9-d69b7c63b178
-- title:
--   Sphere Odd Degree: classifying Hom Ab comp of
-- statement:
--   The factorisation of `classifyingHom` through the abelianization:
--   `classifyingHomAb n x ∘ Abelianization.of = classifyingHom n x`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyCharacter.lean#L66-L68
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/MonodromyCharacter.lean#L66-L68

import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.classifyingHomAb_comp_of (n : ℕ) (x : RP n) :
    (classifyingHomAb n x).comp Abelianization.of = classifyingHom n x := by sorry

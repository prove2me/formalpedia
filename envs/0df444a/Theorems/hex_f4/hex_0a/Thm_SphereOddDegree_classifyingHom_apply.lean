-- Prove2me | Theorems.hex_f4.hex_0a.Thm_SphereOddDegree_classifyingHom_apply
-- name    : SphereOddDegree.classifyingHom_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:06:56.722913+00:00
-- url     : https://prove2.me/theorems/f40aa0fe-62a4-52e8-b041-4241a0adc6fe
-- title:
--   Sphere Odd Degree: classifying Hom apply
-- statement:
--   The classifying homomorphism applied to a class is the parity of its
--   monodromy permutation on the fibre.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L236-L239
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L236-L239

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.classifyingHom_apply (n : ℕ) (x : RP n) (a : FundamentalGroup (RP n) x) :
    classifyingHom n x a =
      permToZMod2 (projMonodromyPerm n (FundamentalGroup.toPath a)) := by sorry

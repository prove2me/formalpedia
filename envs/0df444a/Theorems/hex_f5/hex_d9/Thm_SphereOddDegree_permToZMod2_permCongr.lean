-- Prove2me | Theorems.hex_f5.hex_d9.Thm_SphereOddDegree_permToZMod2_permCongr
-- name    : SphereOddDegree.permToZMod2_permCongr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:06:40.014332+00:00
-- url     : https://prove2.me/theorems/f5d92782-fd54-492e-9b67-bfd2ce3eae6f
-- title:
--   Sphere Odd Degree: perm To ZMod2 perm Congr
-- statement:
--   `permToZMod2` is invariant under transporting a permutation along an
--   equivalence of finite types (parity is a conjugation invariant). This is the
--   algebraic engine of the descended-map naturality of `classifyingHom`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L112-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L112-L119

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.permToZMod2_permCongr {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (p : Equiv.Perm α) :
    permToZMod2 (e.permCongr p) = permToZMod2 p := by sorry

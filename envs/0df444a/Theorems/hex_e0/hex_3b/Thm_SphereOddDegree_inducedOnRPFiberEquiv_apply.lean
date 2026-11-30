-- Prove2me | Theorems.hex_e0.hex_3b.Thm_SphereOddDegree_inducedOnRPFiberEquiv_apply
-- name    : SphereOddDegree.inducedOnRPFiberEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:50:04.196141+00:00
-- url     : https://prove2.me/theorems/e03b0750-cd72-5d0a-8f2d-b616af7ebc8f
-- title:
--   Sphere Odd Degree: induced On RPFiber Equiv apply
-- statement:
--   The Sphere Odd Degree construction uses the induced On RPFiber Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L305-L307
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/DoubleCoverClass.lean#L305-L307

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory

theorem SphereOddDegree.inducedOnRPFiberEquiv_apply (n : ℕ) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    {q : RP n} (e : proj n ⁻¹' {q}) :
    inducedOnRPFiberEquiv n f hf q e = inducedOnRPFiberMap n f hf e := by sorry

attribute [defeq] SphereOddDegree.inducedOnRPFiberEquiv_apply

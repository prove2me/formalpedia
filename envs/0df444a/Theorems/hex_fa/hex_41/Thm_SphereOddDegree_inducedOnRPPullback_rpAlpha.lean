-- Prove2me | Theorems.hex_fa.hex_41.Thm_SphereOddDegree_inducedOnRPPullback_rpAlpha
-- name    : SphereOddDegree.inducedOnRPPullback_rpAlpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:01.224648+00:00
-- url     : https://prove2.me/theorems/fa41d830-34ca-5b96-8605-3e18432d5a34
-- title:
--   Sphere Odd Degree: induced On RPPullback rp Alpha
-- statement:
--   **Descended odd maps preserve `rpAlpha`** — unconditionally (given the
--   monodromy functional `m`). For every odd self-map `f` of `Sⁿ` with descent
--   `fbar = inducedOnRP f hf`,
--
--   ```text
--   (inducedOnRPPullback f hf 1) (rpAlpha n m) = rpAlpha n m,
--   ```
--
--   i.e. `fbar^*(α) = α`. This is exactly the action hypothesis the final-assembly
--   theorems take as input; here it is proved.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ConstructRPAlpha.lean#L96-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/ConstructRPAlpha.lean#L96-L99

import Definitions.hex_e4.hex_80.Def_NRR_OddSphereDegree_AlgebraicTopology_KroneckerNaturality
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
noncomputable section
open SphereOddDegree

theorem SphereOddDegree.inducedOnRPPullback_rpAlpha (n : ℕ) (m : MonodromyFunctional n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f) :
    (inducedOnRPPullback f hf 1).hom (rpAlpha n m) = rpAlpha n m := by sorry

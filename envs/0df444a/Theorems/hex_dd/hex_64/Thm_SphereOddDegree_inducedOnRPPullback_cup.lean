-- Prove2me | Theorems.hex_dd.hex_64.Thm_SphereOddDegree_inducedOnRPPullback_cup
-- name    : SphereOddDegree.inducedOnRPPullback_cup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:23:10.926274+00:00
-- url     : https://prove2.me/theorems/dd649c0c-f503-54ad-905c-7cc12b66a848
-- title:
--   Sphere Odd Degree: induced On RPPullback cup
-- statement:
--   **Cohomology-level cup naturality for the descended odd map on `RP n`.**
--   The descended-odd-map pullback is multiplicative for the `ZMod 2` cohomology cup
--   product: `fbar^*(a ⌣ b) = fbar^* a ⌣ fbar^* b` for `fbar = inducedOnRP f hf`.
--
--   This is the `RP n`-specialized form of `cohPullback_cupZMod2`, stated directly in
--   terms of `inducedOnRPPullback` (which is `cohPullback (TopCat.ofHom (inducedOnRP
--   f hf))` by `inducedOnRPPullback_eq_cohPullback`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L243-L247
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L243-L247

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree

theorem SphereOddDegree.inducedOnRPPullback_cup {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (p q : ℕ) (a : rpCohomology n p) (b : rpCohomology n q) :
    (inducedOnRPPullback f hf (p + q)).hom (cupZMod2 a b)
      = cupZMod2 ((inducedOnRPPullback f hf p).hom a) ((inducedOnRPPullback f hf q).hom b) := by sorry

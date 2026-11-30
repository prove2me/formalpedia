-- Prove2me | Theorems.hex_ff.hex_3f.Thm_SphereOddDegree_inducedOnRP_cochainPow_fixed
-- name    : SphereOddDegree.inducedOnRP_cochainPow_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:22:39.423515+00:00
-- url     : https://prove2.me/theorems/ff3f3665-885d-5f2a-850f-92db2ba854b6
-- title:
--   Sphere Odd Degree: induced On RP cochain Pow fixed
-- statement:
--   **Cochain-level fixed-point powers for the descended odd map on `RP n`.**
--   If a degree-one mod-2 cochain `φ` on `RP n` is fixed by the cochain pullback of the
--   descended odd map `fbar = inducedOnRP f hf` (i.e. `fbar^* φ = φ`), then so are all
--   its cup powers: `fbar^*(φⁿ) = φⁿ`.
--
--   This is the **cochain-level** form of the final-theorem target
--   `fbar^*(α)=α ⟹ fbar^*(αⁿ)=αⁿ` for the descended odd map, specialized to the
--   `ZMod 2` coefficients of the `RP n` computation. The cohomology-level version is
--   `inducedOnRP_cohPullback_cupPow_fixed` below (the cup product now descends to
--   cohomology, see `CohomologyCupProduct.lean`); the degree-1 class
--   `α ∈ H¹(RPⁿ; F₂)` itself remains gated on the universal coefficient theorem, so no
--   unsupported `α` is introduced.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L209-L214
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/InducedOnRPCohomology.lean#L209-L214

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

theorem SphereOddDegree.inducedOnRP_cochainPow_fixed {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (φ : singularCochainGroup (ZMod 2) (TopCat.of (RP n)) 1)
    (hφ : cochainPullback (TopCat.ofHom (inducedOnRP f hf)) 1 φ = φ) (k : ℕ) :
    cochainPullback (TopCat.ofHom (inducedOnRP f hf)) k (cochainPow φ k)
      = cochainPow φ k := by sorry

-- Prove2me | Theorems.hex_ea.hex_a7.Thm_SphereOddDegree_smallChainSubmodule_induction
-- name    : SphereOddDegree.smallChainSubmodule_induction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:16:49.395454+00:00
-- url     : https://prove2.me/theorems/eaa7f8ed-2dd1-58e9-87da-9a2887dd10b6
-- title:
--   Sphere Odd Degree: small Chain Submodule induction
-- statement:
--   **Induction principle for the small-chain submodule.** To prove a property
--   `p` of every chain in `smallChainSubmodule R X 𝒰 n`, it suffices to prove it for
--   the small generators and check that it is preserved under `0`, addition and
--   scalar multiplication.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChains.lean#L62-L77
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallChains.lean#L62-L77

import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.smallChainSubmodule_induction
    {𝒰 : OpenCoverData X} {n : ℕ}
    {p : singularChainGroup R X n → Prop}
    (mem : ∀ σ : singularSimplices X n, IsSmallSimplex 𝒰 σ → p (chainGenerator R X n σ))
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (a : R) x, p x → p (a • x))
    {c : singularChainGroup R X n} (hc : c ∈ smallChainSubmodule R X 𝒰 n) :
    p c := by sorry

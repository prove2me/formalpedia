-- Prove2me | Theorems.hex_f0.hex_95.Thm_SphereOddDegree_AffineBarycentricSubdivision_exists_iteratedSubdivision_homotopy_boundary_mem_smallChains
-- name    : SphereOddDegree.AffineBarycentricSubdivision.exists_iteratedSubdivision_homotopy_boundary_mem_smallChains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:29:15.317717+00:00
-- url     : https://prove2.me/theorems/f09519b1-b70b-5207-b4ad-3c08888f6ea8
-- title:
--   Affine Barycentric Subdivision: exists iterated Subdivision homotopy boundary mem small Chains
-- statement:
--   **Injectivity tool: small boundary witness.** Suppose `b` is an `(n+1)`-chain
--   whose boundary `z = ∂b` is `𝒰`-small (for instance, `z` is a small cycle that
--   bounds `b` globally). Then there is `N` such that both
--
--   * `sd^N(b)` is a small `(n+1)`-chain, and
--   * the homotopy chain `H^(N)(z) = H^(N)(∂b)` relating `sd^N(z)` to `z` is a small
--    `(n+1)`-chain.
--
--   Combined with the boundary formula
--   `z - sd^N(z) = ∂(H^(N) z) + H^(N)(∂ z)` (and `∂z = 0` when `z` is a cycle), these
--   are exactly the small chains needed to exhibit `z` as a boundary inside the small
--   subcomplex in the project.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionHomotopySmall.lean#L180-L192
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionHomotopySmall.lean#L180-L192

import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Mathlib
import Definitions.hex_74.hex_1d.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionHomotopySmall
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}

theorem SphereOddDegree.AffineBarycentricSubdivision.exists_iteratedSubdivision_homotopy_boundary_mem_smallChains
    (𝒰 : OpenCoverData X) (R : Type) [CommRing R] (n : ℕ)
    (b : singularChainGroup R X (n + 1))
    (hz : (singularBoundary R X n).hom b ∈ smallChainSubmodule R X 𝒰 n) :
    ∃ N : ℕ,
      barycentricSubdivisionIterLinearMap R X N (n + 1) b
        ∈ smallChainSubmodule R X 𝒰 (n + 1)
      ∧ barycentricSubdivisionIterHomotopyLinearMap R X N n
          ((singularBoundary R X n).hom b)
        ∈ smallChainSubmodule R X 𝒰 (n + 1) := by sorry

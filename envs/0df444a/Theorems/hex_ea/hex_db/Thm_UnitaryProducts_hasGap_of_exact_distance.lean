-- Prove2me | Theorems.hex_ea.hex_db.Thm_UnitaryProducts_hasGap_of_exact_distance
-- name    : UnitaryProducts.hasGap_of_exact_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:19:57.504531+00:00
-- url     : https://prove2.me/theorems/eadb1cb9-f971-5ed2-b22b-4ab70609d089
-- title:
--   Unitary Products: has Gap of exact distance
-- statement:
--   The exact gap of the band selected by a tight interval implies the interval collar predicate:
--   the eigenvalues outside the band lie at distance at least $\Gamma$ from its convex hull
--   $[m - r, m + r]$ (proof of the unnumbered endpoint-transfer estimate).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ExactGap.lean#L75-L90
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ExactGap.lean#L75-L90

module
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.hasGap_of_exact_distance {A : 𝕄} (hA : A.IsHermitian) {m r : ℝ}
    (S : Finset (Fin d)) (hS : S.Nonempty) (hR : Sᶜ.Nonempty)
    (hmem : ∀ i, i ∈ S ↔ |hA.eigenvalues i - m| ≤ r)
    (hleft : ∃ i ∈ S, hA.eigenvalues i = m - r)
    (hright : ∃ i ∈ S, hA.eigenvalues i = m + r) :
    HasGap hA m r (finiteSpectralDistance hA.eigenvalues hA.eigenvalues S Sᶜ hS hR) := by sorry

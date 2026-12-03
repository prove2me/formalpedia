-- Prove2me | Theorems.hex_fc.hex_55.Thm_SYZ_character_lattice_product
-- name    : SYZ.character_lattice_product
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T16:41:43.258873+00:00
-- url     : https://prove2.me/theorems/fc55b3ec-0b15-45e0-bc02-de05105536b7
-- title:
--   The character lattice of a product torus fibre splits
-- statement:
--   The character lattice of a product torus fibre splits: CharLattice (r + s) is isomorphic to the product CharLattice r x CharLattice s - the bookkeeping behind fibrations by product tori, as in the source's simple semi-flat cases 'given by Abelian varieties and K3 surfaces which are fibred by elliptic curves'.  Proof route: transport the character lattice across the decomposition Fin (r + s) = Fin r + Fin s (finSumFinEquiv and its dual map), then split the dual of a product of abelian groups into the product of the duals.
-- source:
--   Wikipedia, SYZ conjecture, https://en.wikipedia.org/wiki/SYZ_conjecture (source of the quoted statements, reproduced verbatim in the definition file) ('The SYZ conjecture can be shown to hold in some simple cases of semi-flat limits, for example given by Abelian varieties and K3 surfaces which are fibred by elliptic curves.')

import Mathlib
import Definitions.hex_0d.hex_4c.Def_SYZ

/-!
The character lattice of a product torus fibre splits: the character lattice of the
(r + s)-torus is isomorphic to the product of the character lattices of the r-torus
and the s-torus — the bookkeeping behind fibrations by product tori, as in the
source's simple semi-flat cases "given by Abelian varieties and K3 surfaces which are
fibred by elliptic curves".
-/

namespace SYZ

theorem character_lattice_product (r s : ℕ) :
    Nonempty (SYZ.CharLattice (r + s) ≃ₗ[ℤ] SYZ.CharLattice r × SYZ.CharLattice s) := by
  sorry

end SYZ

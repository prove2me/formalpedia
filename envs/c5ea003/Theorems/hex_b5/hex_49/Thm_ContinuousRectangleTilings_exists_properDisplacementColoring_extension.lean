-- Prove2me | Theorems.hex_b5.hex_49.Thm_ContinuousRectangleTilings_exists_properDisplacementColoring_extension
-- name    : ContinuousRectangleTilings.exists_properDisplacementColoring_extension
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:06:10.024776+00:00
-- url     : https://prove2.me/theorems/b549d872-68ec-50bd-bffb-2acb1deb4f30
-- title:
--   Extending a proper displacement colouring
-- statement:
--   Let a countable abelian group have a symmetric finite set of nonzero neighbour displacements, and use more colours than displacements. Every proper precolouring on a subset extends to a proper colouring of the whole group that agrees with the precolouring.
-- source:
--   Lean project Theorems/RectangleTilingsStrongIrreducibility.lean, lines 105–165.

import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_07.hex_ca.Def_RectangleTilingsStrongIrreducibility

/-!
# Strong irreducibility under finite-window maps

Two desired output patterns lift to input patterns on the corresponding
supports expanded by the window. Enlarging the forbidden displacement set
ensures that these expanded supports can still be amalgamated.

The proper-coloring example extends partial colorings by greedy recursion
and uses this extension to amalgamate two separated proper patterns.
-/

set_option autoImplicit false

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_properDisplacementColoring_extension {V : Type*} [AddCommGroup V] [Encodable V]
    {m : ℕ} {neighbors : Finset V} (hzero : 0 ∉ neighbors)
    (hsymm : ∀ w ∈ neighbors, -w ∈ neighbors) (hm : neighbors.card < m)
    {S : Set V} {seed : V → Fin m}
    (hseed : IsProperDisplacementColoringOn neighbors S seed) :
    ∃ x ∈ properDisplacementColorings neighbors m, Set.EqOn x seed S := by sorry

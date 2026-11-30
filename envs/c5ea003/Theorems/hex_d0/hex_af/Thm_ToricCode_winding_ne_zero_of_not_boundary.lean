-- Prove2me | Theorems.hex_d0.hex_af.Thm_ToricCode_winding_ne_zero_of_not_boundary
-- name    : ToricCode.winding_ne_zero_of_not_boundary
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-17T12:32:52.392337+00:00
-- url     : https://prove2.me/theorems/d0af536a-bd44-403d-85bf-bc265ad9504b
-- title:
--   A logical operator has at least one nonzero winding.
-- statement:
--   A logical operator has at least one nonzero winding.
--
--   ```lean
--   theorem ToricCode.winding_ne_zero_of_not_boundary{z : Edge M N → F2} (hz : z ∈ cycles M N)
--       (hnb : z ∉ boundaries M N) : hWind M N z 0 ≠ 0 ∨ vWind M N z 0 ≠ 0 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Geometry/ToricCode/Distance.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Geometry/ToricCode/Distance.lean#L277

-- Thm stub generated from Geometry/ToricCode/Distance.lean
import Mathlib
import Definitions.hex_18.hex_b4.Def_Geometry_ToricCode_Basic
import Definitions.hex_dc.hex_24.Def_Geometry_ToricCode_Distance
import Definitions.hex_22.hex_55.Def_Geometry_ToricCode_Homology
/-!
# The `Z`-distance of the `M × N` toric code is exactly `min M N`

This is the geometric heart of the development.  For the grid cellulation of the
torus `(ℤ/M) × (ℤ/N)` we prove

  `distance M N = min M N`,

i.e. the minimal Hamming weight of a cellular one-cycle that is not a boundary
is exactly the smaller of the two side lengths.  Together with
`ToricCode.toric_homologyRank` this establishes the parameters
`[[2MN, 2, min M N]]`, specialising to the classical `[[2L², 2, L]]` for the
square torus.

## Strategy

For each `i : ZMod M` the *column cut* consists of the `N` horizontal edges
`(false, (i, y))`.  The parity of a chain on this cut is `hWind z i`.  Dually
`vWind z j` is the parity on the *row cut* of vertical edges `(true, (x, j))`.

* `hWind_const` / `vWind_const`: for a cycle these parities do not depend on the
  cut.  (This is discrete Stokes: the difference of two neighbouring cut parities
  is the sum of the vertex boundary over a column.)
* `hWind_of_boundary` / `vWind_of_boundary`: they vanish on boundaries.
* `winding_ne_zero_of_not_boundary`: conversely, a cycle with both windings zero
  *is* a boundary.  This is proved by a dimension count: the winding map
  `cycles → 𝔽₂²` is onto, so its kernel has dimension `MN - 1`, which is exactly
  the dimension of the boundary space computed in `ToricCode.Homology`.
* Hence a logical operator has odd parity on each of the `M` pairwise disjoint
  column cuts, or on each of the `N` pairwise disjoint row cuts, so it uses at
  least `min M N` edges; and the two coordinate loops, of weights `M` and `N`,
  realise the bound.
-/

-- open removed: section is not a namespace

open ToricCode

variable (M N : ℕ) [NeZero M] [NeZero N]

/-! ### Winding parities -/









/-! ### Windings vanish on boundaries -/



/-! ### The winding map and its surjectivity -/














/-! ### The kernel of the winding map is exactly the boundary space -/

theorem ToricCode.winding_ne_zero_of_not_boundary{z : Edge M N → F2} (hz : z ∈ cycles M N)
    (hnb : z ∉ boundaries M N) : hWind M N z 0 ≠ 0 ∨ vWind M N z 0 ≠ 0 := by sorry

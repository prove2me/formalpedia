-- Prove2me | Definitions.hex_19.hex_11.Def_RectangleTilingsBarPotential
-- name    : RectangleTilingsBarPotential
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:07:03.466129+00:00
-- url     : https://prove2.me/theorems/1911736b-fc97-5a2a-b586-9f44ab2c7a68
-- title:
--   RectangleTilingsBarPotential

import Mathlib.Tactic.Group
import Mathlib.Data.Int.Init
import Init
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Definitions.hex_f7.hex_41.Def_RectangleTilingsGridCocycle
import Definitions.hex_af.hex_94.Def_RectangleTilingsBarGroup
import Definitions.hex_c3.hex_0a.Def_RectangleTilingsBarCocycle
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

set_option autoImplicit false

namespace ContinuousRectangleTilings.BarCocycle

open BarFreeProduct

 def gridSite (i j : ℤ) : Site 2 := ![i, j]

private theorem gridSite_east (i j : ℤ) :
    gridSite (i + 1) j = gridSite i j + unitSite 0 := by
  funext k
  fin_cases k <;> simp [gridSite, unitSite]

private theorem gridSite_north (i j : ℤ) :
    gridSite i (j + 1) = gridSite i j + unitSite 1 := by
  funext k
  fin_cases k <;> simp [gridSite, unitSite]

/-- The flat connection attached to a planar bar tiling, with values in the
    free product of the two cyclic groups. -/
def barGridEdges {p q : ℕ+} (x : TilingSpace (palette p q)) :
    FlatGridEdges (BarFreeProduct (p : ℕ) (q : ℕ)) where
  horizontal i j := horizontalEdge horizontalGenerator verticalGenerator x.val (gridSite i j)
  vertical i j := verticalEdge horizontalGenerator verticalGenerator x.val (gridSite i j)
  square i j := by
    rw [gridSite_east, gridSite_north]
    exact square_flat horizontalGenerator verticalGenerator horizontalGenerator_pow
      verticalGenerator_pow x.property (gridSite i j)









end ContinuousRectangleTilings.BarCocycle



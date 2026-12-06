-- Prove2me | Definitions.hex_b1.hex_e7.Def_Tile_ATAM_TileType_r3
-- name    : Tile_ATAM_TileType_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T16:58:47.524239+00:00
-- url     : https://prove2.me/theorems/b1e7edd1-8fb3-40f9-8b37-93203fceb6be
-- title:
--   Tile.ATAM.TileType
-- statement:
--   Module `Tile.ATAM.TileType` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/TileType.lean

import Definitions.hex_fc.hex_0f.Def_Tile_ATAM_Glue
import Definitions.hex_5c.hex_92.Def_Tile_Geometry_Direction_r3

/-!
# Fixed-orientation faced tile types

The standard aTAM uses square or cubic tile types whose face assignments do
not rotate at placement time (Meunier et al., Section 2.2, paper p. 9).  The
port-state carrier and interaction law remain parameters here; standard glues
instantiate them in `Glue.lean`.
-/

namespace Tile
namespace ATAM

/-- A fixed-orientation tile type assigns one port state to every direction. -/
abbrev TileType (d : ℕ) (PortState : Type*) :=
  Geometry.Direction d → PortState

/-- Strength formed by a candidate face and the opposite face of its neighbor. -/
def bondStrength {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (tile neighbor : TileType d PortState) (e : Geometry.Direction d) : ℕ :=
  law.strength (tile e) (neighbor e.opposite)

/-- Reading the same physical bond from the other tile gives the same weight. -/
theorem bondStrength_reverse {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (tile neighbor : TileType d PortState) (e : Geometry.Direction d) :
    bondStrength law neighbor tile e.opposite =
      bondStrength law tile neighbor e := by
  simp [bondStrength, law.symmetric]

end ATAM
end Tile



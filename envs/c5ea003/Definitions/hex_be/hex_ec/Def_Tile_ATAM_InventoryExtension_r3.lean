-- Prove2me | Definitions.hex_be.hex_ec.Def_Tile_ATAM_InventoryExtension_r3
-- name    : Tile_ATAM_InventoryExtension_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T18:21:32.820526+00:00
-- url     : https://prove2.me/theorems/beec68ef-b91f-4765-9463-3fa37e71fbd1
-- title:
--   Tile.ATAM.InventoryExtension
-- statement:
--   Module `Tile.ATAM.InventoryExtension` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/InventoryExtension.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Definitions.hex_5c.hex_17.Def_Tile_ATAM_FiniteRun_r3

/-!
# Additive physical-inventory extensions

Later construction slices may add physical tiles while retaining one earlier
seed, glue physics, and temperature.  This file defines that operation and
proves that old states and genuine placement runs lift with literally the same
raw assemblies.  It does not claim that the enlarged system has the same
future attachments: that requires separate receiver-extension seals.
-/

namespace Tile
namespace ATAM
namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Enlarge only the extensional physical tile set of a system. -/
def extendInventory (S : System d Label)
    (added : Finset (TileType d (GluePort Label))) : System d Label where
  glue := S.glue
  tileSet := S.tileSet ∪ added
  seed := S.seed
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite := S.seed_finite
  seed_isAssembly := S.seed_isAssembly
  seed_usesOnly := by
    intro position tile hvalue
    exact Finset.mem_union_left added (S.seed_usesOnly position tile hvalue)
  seed_stable := S.seed_stable

@[simp]
theorem extendInventory_glue (S : System d Label)
    (added : Finset (TileType d (GluePort Label))) :
    (S.extendInventory added).glue = S.glue := rfl

@[simp]
theorem extendInventory_tileSet (S : System d Label)
    (added : Finset (TileType d (GluePort Label))) :
    (S.extendInventory added).tileSet = S.tileSet ∪ added := rfl

@[simp]
theorem extendInventory_seed (S : System d Label)
    (added : Finset (TileType d (GluePort Label))) :
    (S.extendInventory added).seed = S.seed := rfl

@[simp]
theorem extendInventory_temperature (S : System d Label)
    (added : Finset (TileType d (GluePort Label))) :
    (S.extendInventory added).temperature = S.temperature := rfl

/-- Regard an old legal state as a state of the enlarged inventory.  Its raw
assembly is unchanged. -/
def liftState (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    (before : S.State) : (S.extendInventory added).State :=
  ⟨before.1,
    by
      refine ⟨?_, before.2.2.1, before.2.2.2⟩
      intro position tile hvalue
      exact Finset.mem_union_left added
        (before.2.1 position tile hvalue)⟩

@[simp]
theorem liftState_val (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    (before : S.State) :
    (S.liftState added before).1 = before.1 := rfl

/-- Every old attachment remains an attachment after adding inventory tiles.
This is only the monotone direction; new candidates may appear. -/
theorem canAttach_lift (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    {before : S.State} {position : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (enabled : S.CanAttach before position tile) :
    (S.extendInventory added).CanAttach
      (S.liftState added before) position tile := by
  refine ⟨Finset.mem_union_left added enabled.1, ?_⟩
  exact enabled.2

/-- Lifting commutes with one old attachment at the raw-state level and hence
as legal-state subtypes. -/
theorem liftState_attachState (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    {before : S.State} {position : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (enabled : S.CanAttach before position tile) :
    S.liftState added
        (S.attachState before position tile enabled) =
      (S.extendInventory added).attachState
        (S.liftState added before) position tile
        (S.canAttach_lift added enabled) := by
  apply Subtype.ext
  simp

/-- The same position and extensional tile regarded as a placement of the
enlarged system. -/
def liftPlacement (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    (placement : S.Placement) : (S.extendInventory added).Placement where
  position := placement.position
  tile := placement.tile

@[simp]
theorem liftPlacement_position (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    (placement : S.Placement) :
    (S.liftPlacement added placement).position = placement.position := rfl

@[simp]
theorem liftPlacement_tile (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    (placement : S.Placement) :
    (S.liftPlacement added placement).tile = placement.tile := rfl

namespace PlacementRun

/-- A genuine chronological run remains genuine after an additive inventory
extension.  The endpoint raw assembly and chronological physical moves are
unchanged; only their dependent system indices are lifted. -/
theorem liftInventory (S : System d Label)
    (added : Finset (TileType d (GluePort Label)))
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    (S.extendInventory added).PlacementRun
      (S.liftState added before)
      (placements.map (S.liftPlacement added))
      (S.liftState added finish) := by
  induction run with
  | nil =>
      exact PlacementRun.nil _
  | @cons before finish placement rest enabled tail ih =>
      simp only [List.map_cons]
      let extendedEnabled :
          (S.extendInventory added).CanAttach
            (S.liftState added before)
            (S.liftPlacement added placement).position
            (S.liftPlacement added placement).tile := by
        simpa using S.canAttach_lift added enabled
      apply PlacementRun.cons extendedEnabled
      have hstart :
          (S.extendInventory added).attachState
              (S.liftState added before)
              (S.liftPlacement added placement).position
              (S.liftPlacement added placement).tile
              extendedEnabled =
            S.liftState added
              (S.attachState before placement.position placement.tile
                enabled) := by
        apply Subtype.ext
        simp
      rw [hstart]
      exact ih

end PlacementRun

end System
end ATAM
end Tile



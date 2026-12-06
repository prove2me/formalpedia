-- Prove2me | Definitions.hex_ee.hex_be.Def_Tile_ATAM_Binding_r3
-- name    : Tile_ATAM_Binding_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:01:31.60401+00:00
-- url     : https://prove2.me/theorems/eebe276b-654e-4410-b6a9-ba3f181475e5
-- title:
--   Tile.ATAM.Binding
-- statement:
--   Module `Tile.ATAM.Binding` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/Binding.lean

import Definitions.hex_42.hex_84.Def_Tile_ATAM_LocalAttachment_r3
import Definitions.hex_b0.hex_8d.Def_Tile_Geometry_Face_r3

/-!
# Positive bonds and the binding graph

Two occupied adjacent tiles interact exactly when their abutting ports have
positive matching strength (Meunier et al., Section 2.2, paper p. 9). Oriented
faces avoid unordered-edge quotients; `faceStrength_mate` proves that either
orientation describes the same physical bond.
-/

namespace Tile
namespace ATAM

/-- Strength across an oriented face in a raw assembly, or zero unless both
endpoint cells are occupied. -/
def faceStrength {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (f : Geometry.Face d) : ℕ :=
  match assembly f.cell, assembly f.neighbor with
  | some tile, some neighbor => bondStrength law tile neighbor f.direction
  | _, _ => 0

/-- An oriented face carries a positive binding-graph edge. -/
def PositiveBond {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (f : Geometry.Face d) : Prop :=
  0 < faceStrength law assembly f

/-- Two cells are related by the undirected positive binding graph. -/
def Bonded {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p q : Geometry.Position d) : Prop :=
  ∃ f : Geometry.Face d,
    f.cell = p ∧ f.neighbor = q ∧ PositiveBond law assembly f

/-- Reversing an oriented face preserves its physical bond strength. -/
@[simp]
theorem faceStrength_mate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (f : Geometry.Face d) :
    faceStrength law assembly f.mate = faceStrength law assembly f := by
  cases hcell : assembly f.cell with
  | none => simp [faceStrength, hcell]
  | some tile =>
      cases hneighbor : assembly f.neighbor with
      | none => simp [faceStrength, hcell, hneighbor]
      | some neighbor =>
          simpa [faceStrength, hcell, hneighbor] using
            bondStrength_reverse law tile neighbor f.direction

@[simp]
theorem positiveBond_mate_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (f : Geometry.Face d) :
    PositiveBond law assembly f.mate ↔ PositiveBond law assembly f := by
  simp [PositiveBond]

/-- Positive bonding is symmetric. -/
theorem Bonded.symm {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p q : Geometry.Position d} (h : Bonded law assembly p q) :
    Bonded law assembly q p := by
  rcases h with ⟨f, rfl, rfl, hpositive⟩
  exact ⟨f.mate, rfl, by simp, (positiveBond_mate_iff law assembly f).mpr hpositive⟩

/-- Every binding edge is a grid edge, but the converse need not hold. -/
theorem Bonded.adjacent {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p q : Geometry.Position d} (h : Bonded law assembly p q) :
    Geometry.Adjacent p q := by
  rcases h with ⟨f, rfl, rfl, _⟩
  exact ⟨f.direction, rfl⟩

/-- Translating both the assembly and oriented face preserves bond strength. -/
theorem faceStrength_translate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (v : Geometry.Position d) (f : Geometry.Face d) :
    faceStrength law (Configuration.translate v assembly) (f.translate v) =
      faceStrength law assembly f := by
  unfold faceStrength
  simp only [Geometry.Face.translate_cell, Geometry.Face.translate_direction]
  rw [Configuration.translate_apply]
  rw [Geometry.Face.translate_neighbor]
  rw [Configuration.translate_apply]

/-- The new bond viewed from a freshly placed tile is exactly the corresponding
local attachment summand. -/
theorem faceStrength_place_at {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) :
    faceStrength law (assembly.place p tile) (Geometry.Face.based p e) =
      contribution law assembly p tile e := by
  have hne : Geometry.Position.translate e.step p ≠ p :=
    (Geometry.Adjacent.ne (Geometry.Adjacent.of_step p e)).symm
  cases hneighbor : assembly (Geometry.Position.translate e.step p) <;>
    simp [faceStrength, contribution, Configuration.place, hne, hneighbor]

/-- The mate orientation of a new incident bond has the same attachment
summand. -/
theorem faceStrength_place_mate_at {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) :
    faceStrength law (assembly.place p tile) (Geometry.Face.based p e).mate =
      contribution law assembly p tile e := by
  rw [faceStrength_mate]
  exact faceStrength_place_at law assembly p tile e

/-- Placing elsewhere preserves the strength of an old face. -/
theorem faceStrength_place_of_away {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (f : Geometry.Face d) (hcell : f.cell ≠ p) (hneighbor : f.neighbor ≠ p) :
    faceStrength law (assembly.place p tile) f =
      faceStrength law assembly f := by
  simp [faceStrength, Configuration.place, hcell, hneighbor]

/-- A positive local summand supplies an actually occupied neighboring tile. -/
theorem exists_neighbor_of_contribution_pos {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    {e : Geometry.Direction d}
    (h : 0 < contribution law assembly p tile e) :
    ∃ neighbor,
      assembly (Geometry.Position.translate e.step p) = some neighbor := by
  unfold contribution at h
  cases hneighbor : assembly (Geometry.Position.translate e.step p) with
  | none => simp [hneighbor] at h
  | some neighbor => exact ⟨neighbor, rfl⟩

/-- A positive face strength certifies occupancy of its owning cell. -/
theorem exists_cell_tile_of_positiveBond {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {f : Geometry.Face d} (h : PositiveBond law assembly f) :
    ∃ tile, assembly f.cell = some tile := by
  unfold PositiveBond faceStrength at h
  cases hcell : assembly f.cell with
  | none => simp [hcell] at h
  | some tile => exact ⟨tile, rfl⟩

/-- A positive face strength certifies occupancy of the neighboring cell. -/
theorem exists_neighbor_tile_of_positiveBond {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {f : Geometry.Face d} (h : PositiveBond law assembly f) :
    ∃ tile, assembly f.neighbor = some tile := by
  have hmate : PositiveBond law assembly f.mate :=
    (positiveBond_mate_iff law assembly f).mpr h
  simpa using exists_cell_tile_of_positiveBond hmate

/-- In the standard glue model, a positive face has one common nonblank glue
identity on its two endpoint ports. -/
theorem exists_label_of_positiveBond {d : ℕ} {Label : Type*}
    [DecidableEq Label] (glue : GluePhysics Label)
    (assembly : RawAssembly d (GluePort Label)) (f : Geometry.Face d)
    (hpositive : PositiveBond glue.interactionLaw assembly f) :
    ∃ tile neighbor label,
      assembly f.cell = some tile ∧
        assembly f.neighbor = some neighbor ∧
          tile f.direction = some label ∧
            neighbor f.direction.opposite = some label ∧
              0 < glue.strength label := by
  unfold PositiveBond faceStrength at hpositive
  cases hcell : assembly f.cell with
  | none => simp [hcell] at hpositive
  | some tile =>
      cases hneighbor : assembly f.neighbor with
      | none => simp [hcell, hneighbor] at hpositive
      | some neighbor =>
          have hbond : 0 < glue.bond
              (tile f.direction) (neighbor f.direction.opposite) := by
            rw [hcell, hneighbor] at hpositive
            exact hpositive
          have hports := (glue.bond_pos_iff
            (tile f.direction) (neighbor f.direction.opposite)).mp hbond
          rcases hports with ⟨label, htile, hneighborPort, hstrength⟩
          exact ⟨tile, neighbor, label, rfl, rfl,
            htile, hneighborPort, hstrength⟩

/-- Extending a configuration preserves every positive bond already present.
This is the monotonicity law needed to transport old binding paths through an
irreversible assembly sequence. -/
theorem PositiveBond.mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {f : Geometry.Face d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hpositive : PositiveBond law small f) :
    PositiveBond law large f := by
  rcases exists_cell_tile_of_positiveBond hpositive with ⟨tile, hcell⟩
  rcases exists_neighbor_tile_of_positiveBond hpositive with
    ⟨neighbor, hneighbor⟩
  have hcell' : large f.cell = some tile := hsub f.cell tile hcell
  have hneighbor' : large f.neighbor = some neighbor :=
    hsub f.neighbor neighbor hneighbor
  simpa [PositiveBond, faceStrength, hcell, hneighbor, hcell', hneighbor'] using
    hpositive

/-- Extending a configuration preserves the exact weight of every old
positive bond, not merely its positivity.  Both endpoint tile values are
immutable under subconfiguration extension. -/
theorem faceStrength_eq_of_subconfiguration_of_positiveBond
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {f : Geometry.Face d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hpositive : PositiveBond law small f) :
    faceStrength law large f = faceStrength law small f := by
  rcases exists_cell_tile_of_positiveBond hpositive with ⟨tile, hcell⟩
  rcases exists_neighbor_tile_of_positiveBond hpositive with
    ⟨neighbor, hneighbor⟩
  have hcell' : large f.cell = some tile := hsub f.cell tile hcell
  have hneighbor' : large f.neighbor = some neighbor :=
    hsub f.neighbor neighbor hneighbor
  simp [faceStrength, hcell, hneighbor, hcell', hneighbor']

/-- Extending a configuration preserves every edge of its binding graph. -/
theorem Bonded.mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p q : Geometry.Position d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hbonded : Bonded law small p q) :
    Bonded law large p q := by
  rcases hbonded with ⟨f, hcell, hneighbor, hpositive⟩
  exact ⟨f, hcell, hneighbor, hpositive.mono hsub⟩

/-- A post-placement bond avoiding the fresh cell was already present before
the placement. -/
theorem Bonded.of_place_of_away {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p x y : Geometry.Position d}
    {tile : TileType d PortState}
    (hbonded : Bonded law (assembly.place p tile) x y)
    (hx : x ≠ p) (hy : y ≠ p) :
    Bonded law assembly x y := by
  rcases hbonded with ⟨face, hcell, hneighbor, hpositive⟩
  refine ⟨face, hcell, hneighbor, ?_⟩
  unfold PositiveBond at hpositive ⊢
  rw [faceStrength_place_of_away law assembly p tile face
    (fun heq => hx (hcell.symm.trans heq))
    (fun heq => hy (hneighbor.symm.trans heq))] at hpositive
  exact hpositive

/-- Every bond after a one-cell placement is old or incident to the fresh
cell. -/
theorem Bonded.place_old_or_incident {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p x y : Geometry.Position d}
    {tile : TileType d PortState}
    (hbonded : Bonded law (assembly.place p tile) x y) :
    Bonded law assembly x y ∨ x = p ∨ y = p := by
  by_cases hx : x = p
  · exact Or.inr (Or.inl hx)
  · by_cases hy : y = p
    · exact Or.inr (Or.inr hy)
    · exact Or.inl (hbonded.of_place_of_away hx hy)

/-- An old positive bond avoids a location that was vacant in the old
configuration. -/
theorem positiveBond_endpoints_ne_of_vacant {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {f : Geometry.Face d} {p : Geometry.Position d}
    (hpositive : PositiveBond law assembly f)
    (hfree : Configuration.Vacant assembly p) :
    f.cell ≠ p ∧ f.neighbor ≠ p := by
  constructor
  · intro h
    rcases exists_cell_tile_of_positiveBond hpositive with ⟨tile, htile⟩
    rw [h] at htile
    rw [hfree] at htile
    contradiction
  · intro h
    rcases exists_neighbor_tile_of_positiveBond hpositive with ⟨tile, htile⟩
    rw [h] at htile
    rw [hfree] at htile
    contradiction

/-- A fresh placement leaves every pre-existing positive bond unchanged. -/
theorem faceStrength_place_of_positiveBond {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (f : Geometry.Face d) (hpositive : PositiveBond law assembly f)
    (hfree : Configuration.Vacant assembly p) :
    faceStrength law (assembly.place p tile) f = faceStrength law assembly f := by
  rcases positiveBond_endpoints_ne_of_vacant hpositive hfree with
    ⟨hcell, hneighbor⟩
  exact faceStrength_place_of_away law assembly p tile f hcell hneighbor

end ATAM
end Tile



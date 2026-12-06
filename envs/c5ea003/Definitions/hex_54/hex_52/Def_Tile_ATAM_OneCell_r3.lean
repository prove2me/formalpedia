-- Prove2me | Definitions.hex_54.hex_52.Def_Tile_ATAM_OneCell_r3
-- name    : Tile_ATAM_OneCell_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:03:14.755291+00:00
-- url     : https://prove2.me/theorems/5452e251-baf2-41ec-a3d9-e632b767b3fc
-- title:
--   Tile.ATAM.OneCell
-- statement:
--   Module `Tile.ATAM.OneCell` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/OneCell.lean

import Definitions.hex_e8.hex_48.Def_Tile_ATAM_Stability_r3
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Stability of a fresh one-cell extension

This module proves the local/global equivalence planned as engine K6.  For a
nonempty stable predecessor, placing one fresh tile yields another stable raw
configuration exactly when its finite incident attachment strength reaches the
temperature. The proof expands every visual cut argument into explicit
Boolean shores and finite oriented-face certificates.
-/

namespace Tile
namespace ATAM

/-- The total Boolean window whose true shore is the single point `p`. -/
def isolatingWindow {d : ℕ} (p : Geometry.Position d) : Geometry.Window d :=
  fun q => decide (q = p)

/-- The outward face based at the prospective placement. -/
def outwardFace {d : ℕ} (p : Geometry.Position d) (e : Geometry.Direction d) :
    Geometry.Face d := Geometry.Face.based p e

/-- The same incident face oriented inward toward the prospective placement. -/
def inwardFace {d : ℕ} (p : Geometry.Position d) (e : Geometry.Direction d) :
    Geometry.Face d := (outwardFace p e).mate

/-- Directions with a positive local contribution. -/
def positiveDirections {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    Finset (Geometry.Direction d) :=
  Finset.univ.filter fun e => 0 < contribution law assembly p tile e

@[simp]
theorem isolatingWindow_self {d : ℕ} (p : Geometry.Position d) :
    isolatingWindow p p = true := by
  simp [isolatingWindow]

theorem isolatingWindow_eq_true_iff {d : ℕ} (p q : Geometry.Position d) :
    isolatingWindow p q = true ↔ q = p := by
  simp [isolatingWindow]

theorem isolatingWindow_eq_false_iff {d : ℕ} (p q : Geometry.Position d) :
    isolatingWindow p q = false ↔ q ≠ p := by
  simp [isolatingWindow]

@[simp]
theorem outwardFace_cell {d : ℕ} (p : Geometry.Position d)
    (e : Geometry.Direction d) : (outwardFace p e).cell = p := rfl

@[simp]
theorem outwardFace_neighbor {d : ℕ} (p : Geometry.Position d)
    (e : Geometry.Direction d) :
    (outwardFace p e).neighbor = Geometry.Position.translate e.step p := rfl

@[simp]
theorem inwardFace_cell {d : ℕ} (p : Geometry.Position d)
    (e : Geometry.Direction d) :
    (inwardFace p e).cell = Geometry.Position.translate e.step p := rfl

@[simp]
theorem inwardFace_neighbor {d : ℕ} (p : Geometry.Position d)
    (e : Geometry.Direction d) : (inwardFace p e).neighbor = p := by
  simp [inwardFace, outwardFace]

@[simp]
theorem inwardFace_direction {d : ℕ} (p : Geometry.Position d)
    (e : Geometry.Direction d) :
    (inwardFace p e).direction = e.opposite := rfl

theorem outwardFace_injective {d : ℕ} (p : Geometry.Position d) :
    Function.Injective (outwardFace p) := by
  intro e f h
  simpa [outwardFace] using congrArg Geometry.Face.direction h

theorem inwardFace_injective {d : ℕ} (p : Geometry.Position d) :
    Function.Injective (inwardFace p) := by
  intro e f h
  have hmate := congrArg Geometry.Face.mate h
  apply outwardFace_injective p
  simpa [inwardFace] using hmate

@[simp]
theorem mem_positiveDirections_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) :
    e ∈ positiveDirections law assembly p tile ↔
      0 < contribution law assembly p tile e := by
  simp [positiveDirections]

/-- Removing zero summands leaves the full local attachment strength. -/
theorem sum_positiveDirections {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    ∑ e ∈ positiveDirections law assembly p tile,
        contribution law assembly p tile e =
      attachmentStrength law assembly p tile := by
  unfold positiveDirections attachmentStrength
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e _ hnot
  have hnonpos : ¬0 < contribution law assembly p tile e := by
    simpa using hnot
  exact Nat.eq_zero_of_not_pos hnonpos

/-- The outward positive-face family has exactly the attachment weight. -/
theorem sum_outward_positiveFaces {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    ∑ f ∈ (positiveDirections law assembly p tile).image (outwardFace p),
        faceStrength law (assembly.place p tile) f =
      attachmentStrength law assembly p tile := by
  rw [Finset.sum_image]
  · calc
      (∑ e ∈ positiveDirections law assembly p tile,
          faceStrength law (assembly.place p tile) (outwardFace p e)) =
          ∑ e ∈ positiveDirections law assembly p tile,
            contribution law assembly p tile e := by
            apply Finset.sum_congr rfl
            intro e _
            exact faceStrength_place_at law assembly p tile e
      _ = attachmentStrength law assembly p tile :=
        sum_positiveDirections law assembly p tile
  · exact (outwardFace_injective p).injOn

/-- The inward positive-face family has exactly the same attachment weight. -/
theorem sum_inward_positiveFaces {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    ∑ f ∈ (positiveDirections law assembly p tile).image (inwardFace p),
        faceStrength law (assembly.place p tile) f =
      attachmentStrength law assembly p tile := by
  rw [Finset.sum_image]
  · calc
      (∑ e ∈ positiveDirections law assembly p tile,
          faceStrength law (assembly.place p tile) (inwardFace p e)) =
          ∑ e ∈ positiveDirections law assembly p tile,
            contribution law assembly p tile e := by
            apply Finset.sum_congr rfl
            intro e _
            exact faceStrength_place_mate_at law assembly p tile e
      _ = attachmentStrength law assembly p tile :=
        sum_positiveDirections law assembly p tile
  · exact (inwardFace_injective p).injOn

/-- A nonempty set on which a Boolean predicate does not induce a nontrivial
cut lies entirely on one shore. -/
theorem all_false_or_all_true_of_not_nontrivialCut
    {d : ℕ} {PortState : Type*} {assembly : RawAssembly d PortState}
    (hne : assembly.support.Nonempty) (side : Geometry.Window d)
    (htrivial : ¬NontrivialCut assembly side) :
    (∀ q, q ∈ assembly.support → side q = false) ∨
      (∀ q, q ∈ assembly.support → side q = true) := by
  rcases hne with ⟨q₀, hq₀⟩
  cases hside₀ : side q₀
  · left
    intro q hq
    cases hside : side q
    · rfl
    · exfalso
      exact htrivial ⟨⟨q₀, hq₀, hside₀⟩, ⟨q, hq, hside⟩⟩
  · right
    intro q hq
    cases hside : side q
    · exfalso
      exact htrivial ⟨⟨q, hq, hside⟩, ⟨q₀, hq₀, hside₀⟩⟩
    · rfl

/-- If all old occupied cells are false but the extended cut is nontrivial,
the new point is true. -/
theorem new_side_true_of_old_all_false {d : ℕ} {PortState : Type*}
    {assembly : RawAssembly d PortState} {p : Geometry.Position d}
    {tile : TileType d PortState} {side : Geometry.Window d}
    (hall : ∀ q, q ∈ assembly.support → side q = false)
    (hcut : NontrivialCut (assembly.place p tile) side) :
    side p = true := by
  rcases hcut.2 with ⟨q, hq, htrue⟩
  rw [Configuration.support_place] at hq
  rcases hq with hqp | hq
  · simpa [hqp] using htrue
  · rw [hall q hq] at htrue
    contradiction

/-- If all old occupied cells are true but the extended cut is nontrivial,
the new point is false. -/
theorem new_side_false_of_old_all_true {d : ℕ} {PortState : Type*}
    {assembly : RawAssembly d PortState} {p : Geometry.Position d}
    {tile : TileType d PortState} {side : Geometry.Window d}
    (hall : ∀ q, q ∈ assembly.support → side q = true)
    (hcut : NontrivialCut (assembly.place p tile) side) :
    side p = false := by
  rcases hcut.1 with ⟨q, hq, hfalse⟩
  rw [Configuration.support_place] at hq
  rcases hq with hqp | hq
  · simpa [hqp] using hfalse
  · rw [hall q hq] at hfalse
    contradiction

/-- Positive outward incident faces form a valid cut family when the new point
is false and every old occupied cell is true. -/
theorem outward_cutFace_of_old_all_true {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    {side : Geometry.Window d} (hp : side p = false)
    (hall : ∀ q, q ∈ assembly.support → side q = true)
    {e : Geometry.Direction d}
    (he : e ∈ positiveDirections law assembly p tile) :
    CutFace law (assembly.place p tile) side (outwardFace p e) := by
  have hpositive : 0 < contribution law assembly p tile e :=
    (mem_positiveDirections_iff law assembly p tile e).mp he
  rcases exists_neighbor_of_contribution_pos hpositive with
    ⟨neighbor, hneighbor⟩
  have hmem : Geometry.Position.translate e.step p ∈ assembly.support := by
    simp [Configuration.support, hneighbor]
  refine ⟨hp, hall _ hmem, ?_⟩
  unfold PositiveBond
  change 0 < faceStrength law (assembly.place p tile) (Geometry.Face.based p e)
  rw [faceStrength_place_at]
  exact hpositive

/-- Positive inward incident faces form a valid cut family when the new point
is true and every old occupied cell is false. -/
theorem inward_cutFace_of_old_all_false {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    {side : Geometry.Window d} (hp : side p = true)
    (hall : ∀ q, q ∈ assembly.support → side q = false)
    {e : Geometry.Direction d}
    (he : e ∈ positiveDirections law assembly p tile) :
    CutFace law (assembly.place p tile) side (inwardFace p e) := by
  have hpositive : 0 < contribution law assembly p tile e :=
    (mem_positiveDirections_iff law assembly p tile e).mp he
  rcases exists_neighbor_of_contribution_pos hpositive with
    ⟨neighbor, hneighbor⟩
  have hmem : Geometry.Position.translate e.step p ∈ assembly.support := by
    simp [Configuration.support, hneighbor]
  refine ⟨by simpa [inwardFace, outwardFace] using hall _ hmem,
    by simpa [inwardFace, outwardFace] using hp, ?_⟩
  unfold PositiveBond
  change 0 < faceStrength law (assembly.place p tile) (Geometry.Face.based p e).mate
  rw [faceStrength_place_mate_at]
  exact hpositive

/-- An inward face is recovered from its terminal point and the opposite of
its stored orientation. -/
theorem eq_inwardFace_of_neighbor_eq {d : ℕ} {f : Geometry.Face d}
    {p : Geometry.Position d} (h : f.neighbor = p) :
    f = inwardFace p f.direction.opposite := by
  have hmate : f.mate = outwardFace p f.direction.opposite := by
    apply Geometry.Face.ext
    · exact h
    · rfl
  have hmates := congrArg Geometry.Face.mate hmate
  simpa [inwardFace] using hmates

/-- On faces ending at one fixed point, the opposite stored direction is an
injective reindexing. -/
theorem oppositeDirection_injOn_of_neighbor_eq {d : ℕ}
    {edges : Finset (Geometry.Face d)} {p : Geometry.Position d}
    (hneighbor : ∀ f ∈ edges, f.neighbor = p) :
    Set.InjOn (fun f : Geometry.Face d => f.direction.opposite) edges := by
  intro f hf g hg hdirection
  have hmate : f.mate = g.mate := by
    apply Geometry.Face.ext
    · exact (hneighbor f hf).trans (hneighbor g hg).symm
    · exact hdirection
  have hmates := congrArg Geometry.Face.mate hmate
  simpa using hmates

/-- A positive total attachment supplies an occupied neighbor and therefore
preserves the source assembly predicate. -/
theorem IsAssembly.place_of_attachmentStrength {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    (hassembly : IsAssembly assembly) (p : Geometry.Position d)
    (tile : TileType d PortState)
    (hpositive : 0 < attachmentStrength law assembly p tile) :
    IsAssembly (assembly.place p tile) := by
  rcases (attachmentStrength_pos_iff law assembly p tile).mp hpositive with
    ⟨e, he⟩
  rcases exists_neighbor_of_contribution_pos he with ⟨neighbor, hneighbor⟩
  apply hassembly.place_of_occupied_neighbor p tile e
  simp [Configuration.support, hneighbor]

/-- The core stable-extension theorem needs nonempty support but not grid
connectedness, and is valid even at threshold zero. -/
theorem stable_place_iff_attachmentStrength {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p : Geometry.Position d}
    {tile : TileType d PortState}
    (hstable : Stable temperature law assembly)
    (hne : assembly.support.Nonempty)
    (hfree : Configuration.Vacant assembly p) :
    Stable temperature law (assembly.place p tile) ↔
      temperature ≤ attachmentStrength law assembly p tile := by
  constructor
  · intro hstable'
    have hpSupport : p ∈ (assembly.place p tile).support := by
      rw [Configuration.support_place]
      exact Set.mem_insert p assembly.support
    rcases hne with ⟨q, hq⟩
    have hqp : q ≠ p := by
      intro h
      subst q
      exact ((Configuration.mem_support assembly p).mp hq) hfree
    have hcut : NontrivialCut (assembly.place p tile) (isolatingWindow p) := by
      refine ⟨⟨q, ?_, ?_⟩, ⟨p, hpSupport, isolatingWindow_self p⟩⟩
      · rw [Configuration.support_place]
        exact Set.mem_insert_of_mem p hq
      · exact (isolatingWindow_eq_false_iff p q).mpr hqp
    rcases hstable' (isolatingWindow p) hcut with
      ⟨edges, hedges, hweight⟩
    have hneighbor : ∀ f ∈ edges, f.neighbor = p := by
      intro f hf
      exact (isolatingWindow_eq_true_iff p f.neighbor).mp (hedges f hf).2.1
    let directionOf : Geometry.Face d → Geometry.Direction d :=
      fun f => f.direction.opposite
    have hsum :
        (∑ f ∈ edges, faceStrength law (assembly.place p tile) f) =
          ∑ e ∈ edges.image directionOf,
            contribution law assembly p tile e := by
      rw [Finset.sum_image
        (oppositeDirection_injOn_of_neighbor_eq hneighbor)]
      apply Finset.sum_congr rfl
      intro f hf
      rw [eq_inwardFace_of_neighbor_eq (hneighbor f hf)]
      simpa [inwardFace, outwardFace, directionOf] using
        faceStrength_place_mate_at law assembly p tile (directionOf f)
    calc
      temperature ≤ ∑ f ∈ edges,
          faceStrength law (assembly.place p tile) f := hweight
      _ = ∑ e ∈ edges.image directionOf,
          contribution law assembly p tile e := hsum
      _ ≤ ∑ e, contribution law assembly p tile e :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = attachmentStrength law assembly p tile := rfl
  · intro hattach side hcut'
    by_cases hcut : NontrivialCut assembly side
    · exact (hstable side hcut).place hfree
    · rcases all_false_or_all_true_of_not_nontrivialCut hne side hcut with
        hall | hall
      · have hp : side p = true := new_side_true_of_old_all_false hall hcut'
        let edges := (positiveDirections law assembly p tile).image (inwardFace p)
        refine ⟨edges, ?_, ?_⟩
        · intro f hf
          rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
          exact inward_cutFace_of_old_all_false hp hall he
        · rw [sum_inward_positiveFaces]
          exact hattach
      · have hp : side p = false := new_side_false_of_old_all_true hall hcut'
        let edges := (positiveDirections law assembly p tile).image (outwardFace p)
        refine ⟨edges, ?_, ?_⟩
        · intro f hf
          rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
          exact outward_cutFace_of_old_all_true hp hall he
        · rw [sum_outward_positiveFaces]
          exact hattach

/-- Paper-facing corollary with the source assembly predicate. -/
theorem stable_place_iff_attachmentStrength_of_isAssembly
    {d : ℕ} {PortState : Type*} {temperature : ℕ}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (hstable : Stable temperature law assembly) (hassembly : IsAssembly assembly)
    (hfree : Configuration.Vacant assembly p) :
    Stable temperature law (assembly.place p tile) ↔
      temperature ≤ attachmentStrength law assembly p tile :=
  stable_place_iff_attachmentStrength hstable hassembly.nonempty hfree

end ATAM
end Tile



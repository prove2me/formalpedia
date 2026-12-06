-- Prove2me | Definitions.hex_e8.hex_48.Def_Tile_ATAM_Stability_r3
-- name    : Tile_ATAM_Stability_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:02:41.21348+00:00
-- url     : https://prove2.me/theorems/e8487e69-ac2e-4e80-a637-3b65c6bd98e7
-- title:
--   Tile.ATAM.Stability
-- statement:
--   Module `Tile.ATAM.Stability` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/Stability.lean

import Definitions.hex_ee.hex_be.Def_Tile_ATAM_Binding_r3
import Definitions.hex_81.hex_33.Def_Tile_Assembly_Assembly_r3
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Weighted-cut stability

Meunier et al., Section 2.2 (paper pp. 9--10), require every nontrivial cut of
the positive binding graph to have weight at least the system temperature.
Assemblies may be infinite, while the threshold is finite. We therefore state
`weight ≥ τ` by existence of a finite family of correctly oriented crossing
faces whose weight already reaches `τ`. Nonnegative weights make this
equivalent to the usual infinite cut sum and avoid an ill-defined ordinary
`Nat` sum over an infinite edge set.
-/

namespace Tile
namespace ATAM

/-- An occupied positive bond oriented from the false shore to the true shore.
This orientation counts each physical crossing at most once. -/
def CutFace {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (side : Geometry.Window d) (f : Geometry.Face d) : Prop :=
  side f.cell = false ∧ side f.neighbor = true ∧
    PositiveBond law assembly f

/-- Both shores contain an occupied cell. -/
def NontrivialCut {d : ℕ} {PortState : Type*}
    (assembly : RawAssembly d PortState) (side : Geometry.Window d) : Prop :=
  (∃ p, p ∈ assembly.support ∧ side p = false) ∧
    ∃ q, q ∈ assembly.support ∧ side q = true

/-- A finite subfamily certifies that a possibly infinite cut has at least the
specified natural weight. -/
def CutHasWeightAtLeast {d : ℕ} {PortState : Type*}
    (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) (side : Geometry.Window d) : Prop :=
  ∃ edges : Finset (Geometry.Face d),
    (∀ f ∈ edges, CutFace law assembly side f) ∧
      temperature ≤ ∑ f ∈ edges, faceStrength law assembly f

/-- Every nontrivial binding-graph cut reaches the temperature threshold. -/
def Stable {d : ℕ} {PortState : Type*}
    (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) : Prop :=
  ∀ side, NontrivialCut assembly side →
    CutHasWeightAtLeast temperature law assembly side

/-- Lowering the threshold preserves stability. -/
theorem Stable.mono_temperature {d : ℕ} {PortState : Type*}
    {low high : ℕ} (hle : low ≤ high) {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} (hstable : Stable high law assembly) :
    Stable low law assembly := by
  intro side hcut
  rcases hstable side hcut with ⟨edges, hedges, hweight⟩
  exact ⟨edges, hedges, hle.trans hweight⟩

/-- At threshold zero every raw configuration is vacuously stable. Concrete
tile systems exclude this degenerate temperature. -/
theorem stable_zero {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState) :
    Stable 0 law assembly := by
  intro side _
  exact ⟨∅, by simp, by simp⟩

/-- The two orientations of one physical face cannot both point from the false
shore to the true shore. This is the structural no-double-counting fact. -/
theorem CutFace.not_mate {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {side : Geometry.Window d} {f : Geometry.Face d}
    (h : CutFace law assembly side f) :
    ¬CutFace law assembly side f.mate := by
  rintro ⟨hfalse, _, _⟩
  rw [Geometry.Face.mate_cell, h.2.1] at hfalse
  contradiction

/-- A finite old cut certificate survives a fresh one-cell extension. -/
theorem CutHasWeightAtLeast.place {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {side : Geometry.Window d}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (hfree : Configuration.Vacant assembly p)
    (hcut : CutHasWeightAtLeast temperature law assembly side) :
    CutHasWeightAtLeast temperature law (assembly.place p tile) side := by
  rcases hcut with ⟨edges, hedges, hweight⟩
  refine ⟨edges, ?_, ?_⟩
  · intro f hf
    rcases hedges f hf with ⟨hfalse, htrue, hpositive⟩
    refine ⟨hfalse, htrue, ?_⟩
    unfold PositiveBond
    rw [faceStrength_place_of_positiveBond law assembly p tile f hpositive hfree]
    exact hpositive
  · calc
      temperature ≤ ∑ f ∈ edges, faceStrength law assembly f := hweight
      _ = ∑ f ∈ edges, faceStrength law (assembly.place p tile) f := by
        apply Finset.sum_congr rfl
        intro f hf
        exact (faceStrength_place_of_positiveBond law assembly p tile f
          (hedges f hf).2.2 hfree).symm

/-- A finite cut certificate survives every immutable configuration
extension.  This is the omega-limit transport lemma; it makes no finiteness
assumption on either support. -/
theorem CutHasWeightAtLeast.mono {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {side : Geometry.Window d}
    (hsub : Configuration.IsSubconfiguration small large)
    (hcut : CutHasWeightAtLeast temperature law small side) :
    CutHasWeightAtLeast temperature law large side := by
  rcases hcut with ⟨edges, hedges, hweight⟩
  refine ⟨edges, ?_, ?_⟩
  · intro f hf
    rcases hedges f hf with ⟨hfalse, htrue, hpositive⟩
    exact ⟨hfalse, htrue, hpositive.mono hsub⟩
  · calc
      temperature ≤ ∑ f ∈ edges, faceStrength law small f := hweight
      _ = ∑ f ∈ edges, faceStrength law large f := by
        apply Finset.sum_congr rfl
        intro f hf
        exact (faceStrength_eq_of_subconfiguration_of_positiveBond hsub
          (hedges f hf).2.2).symm

end ATAM
end Tile



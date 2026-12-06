-- Prove2me | Definitions.hex_7c.hex_fa.Def_Tile_ATAM_Connectivity_r3
-- name    : Tile_ATAM_Connectivity_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-09-15T17:06:10.440698+00:00
-- url     : https://prove2.me/theorems/7cfa25c3-8a74-483e-bd23-8d7abdd47590
-- title:
--   Tile.ATAM.Connectivity
-- statement:
--   Module `Tile.ATAM.Connectivity` of the tile formalization, verbatim at repository commit `93b58c9d`, with project imports pointing at the sibling definition bundles and diagnostic commands removed. Republished under a new name because platform definitions are immutable and this module's text, or the text of something it imports, changed with the seed-interface repair (ERRATA F5: the seedBond field is deleted; the seed is indexed by its own boundary pattern).
-- source:
--   https://github.com/xiangyazi24/tile/blob/93b58c9d3cf643f7be65e6ca45b598d258fd5ec5/Tile/ATAM/Connectivity.lean

import Definitions.hex_e8.hex_48.Def_Tile_ATAM_Stability_r3
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Temperature-one stability and binding connectivity

At temperature one, a weighted cut is stable exactly when every two occupied
cells are joined by positive bonds.  This theorem extracts the discrete graph
content hidden by the usual picture of an assembly as one bonded piece.
-/

namespace Tile
namespace ATAM

/-- The occupied support is connected using positive binding edges, rather
than merely unit-grid adjacency. -/
def BindingConnected {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState) :
    Prop :=
  Geometry.ConnectedWithin (Bonded law assembly) assembly.support

/-- The positive binding relation packaged as a Mathlib simple graph.  This
view is derived from the oriented-face semantics and is used only when graph
APIs such as cycle erasure are useful. -/
def bindingGraph {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState) :
    SimpleGraph (Geometry.Position d) where
  Adj := Bonded law assembly
  symm := fun _ _ h => h.symm
  loopless := ⟨fun _ h => h.adjacent.ne rfl⟩

@[simp]
theorem bindingGraph_adj {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p q : Geometry.Position d) :
    (bindingGraph law assembly).Adj p q ↔ Bonded law assembly p q := Iff.rfl

/-- A configuration extension embeds the old support-restricted binding graph
into the new one. -/
theorem restrictedBonded_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large) :
    Geometry.RestrictedEdge (Bonded law small) small.support ≤
      Geometry.RestrictedEdge (Bonded law large) large.support := by
  intro p q h
  exact ⟨hsub.support_mono h.1, hsub.support_mono h.2.1,
    h.2.2.mono hsub⟩

/-- One positive bond whose endpoints lie on opposite shores is a complete
weight-one cut certificate. -/
theorem cutHasWeightAtLeast_one_of_positiveBond_crossing
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    {side : Geometry.Window d} {f : Geometry.Face d}
    (hpositive : PositiveBond law assembly f)
    (hcross : side f.cell ≠ side f.neighbor) :
    CutHasWeightAtLeast 1 law assembly side := by
  cases hcell : side f.cell <;> cases hneighbor : side f.neighbor
  · exact (hcross (hcell.trans hneighbor.symm)).elim
  · refine ⟨{f}, ?_, ?_⟩
    · intro g hg
      simp only [Finset.mem_singleton] at hg
      subst g
      exact ⟨hcell, hneighbor, hpositive⟩
    · simpa using Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hpositive)
  · refine ⟨{f.mate}, ?_, ?_⟩
    · intro g hg
      simp only [Finset.mem_singleton] at hg
      subst g
      exact ⟨by simpa using hneighbor, by simpa using hcell,
        (positiveBond_mate_iff law assembly f).mpr hpositive⟩
    · have hmate : PositiveBond law assembly f.mate :=
        (positiveBond_mate_iff law assembly f).mpr hpositive
      simpa using Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hmate)
  · exact (hcross (hcell.trans hneighbor.symm)).elim

/-- Temperature-one stability forces positive-bond connectivity.  The proof
colours a cell by reachability from one endpoint.  A disconnected endpoint
would produce a nontrivial cut, while every positive crossing of that cut
would extend the reachable component, a contradiction. -/
theorem bindingConnected_of_stable_one {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    (hstable : Stable 1 law assembly) :
    BindingConnected law assembly := by
  classical
  intro x hx y hy
  let edge := Geometry.RestrictedEdge (Bonded law assembly) assembly.support
  let side : Geometry.Window d := fun z =>
    decide (Relation.ReflTransGen edge x z)
  by_contra hxy
  have hxside : side x = true := by
    change decide (Relation.ReflTransGen edge x x) = true
    exact decide_eq_true Relation.ReflTransGen.refl
  have hyside : side y = false := by
    change ¬Relation.ReflTransGen edge x y at hxy
    change decide (Relation.ReflTransGen edge x y) = false
    exact decide_eq_false hxy
  have hcut : NontrivialCut assembly side :=
    ⟨⟨y, hy, hyside⟩, ⟨x, hx, hxside⟩⟩
  rcases hstable side hcut with ⟨edges, hedges, hweight⟩
  have hnonempty : edges.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hweight
    simp at hweight
  rcases hnonempty with ⟨f, hf⟩
  rcases hedges f hf with ⟨hfalse, htrue, hpositive⟩
  have hreachNeighbor : Relation.ReflTransGen edge x f.neighbor := by
    exact of_decide_eq_true htrue
  have hcell : f.cell ∈ assembly.support := by
    rcases exists_cell_tile_of_positiveBond hpositive with ⟨tile, htile⟩
    simp [Configuration.support, htile]
  have hneighbor : f.neighbor ∈ assembly.support := by
    rcases exists_neighbor_tile_of_positiveBond hpositive with ⟨tile, htile⟩
    simp [Configuration.support, htile]
  have hbonded : Bonded law assembly f.neighbor f.cell :=
    Bonded.symm ⟨f, rfl, rfl, hpositive⟩
  have hedge : edge f.neighbor f.cell := by
    exact ⟨hneighbor, hcell, hbonded⟩
  have hreachCell : Relation.ReflTransGen edge x f.cell :=
    hreachNeighbor.tail hedge
  have hcellTrue : side f.cell = true := by
    exact decide_eq_true hreachCell
  rw [hcellTrue] at hfalse
  contradiction

/-- Positive-bond connectivity makes every nontrivial cut carry a positive
crossing, hence makes the assembly stable at temperature one. -/
theorem stable_one_of_bindingConnected {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState} {assembly : RawAssembly d PortState}
    (hconnected : BindingConnected law assembly) :
    Stable 1 law assembly := by
  intro side hcut
  rcases hcut with ⟨⟨p, hp, hpfalse⟩, ⟨q, hq, hqtrue⟩⟩
  have hpath := hconnected hp hq
  have hside : side p ≠ side q := by
    rw [hpfalse, hqtrue]
    decide
  rcases Geometry.exists_crossing_of_reflTransGen hpath hside with
    ⟨x, y, hxy, hcross⟩
  rcases hxy with ⟨_, _, hbonded⟩
  rcases hbonded with ⟨f, rfl, rfl, hpositive⟩
  exact cutHasWeightAtLeast_one_of_positiveBond_crossing hpositive hcross

/-- The weighted-cut definition at temperature one is equivalent to ordinary
connectivity of the positive binding graph, including the vacuous empty and
singleton cases. -/
theorem stable_one_iff_bindingConnected {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState) :
    Stable 1 law assembly ↔ BindingConnected law assembly :=
  ⟨bindingConnected_of_stable_one, stable_one_of_bindingConnected⟩

end ATAM
end Tile



-- Prove2me | Definitions.hex_fe.hex_73.Def_RectangleTilingsTerminalDensePackets
-- name    : RectangleTilingsTerminalDensePackets
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:40:16.998941+00:00
-- url     : https://prove2.me/theorems/fe733ae8-e5b6-516a-8cc8-ca711d1a82c2
-- title:
--   RectangleTilingsTerminalDensePackets

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_30.hex_5d.Def_RectangleTilingsMultiDenseContextMovies
import Definitions.hex_22.hex_e9.Def_RectangleTilingsTerminalCapFromPorts
import Definitions.hex_02.hex_4c.Def_RectangleTilingsTerminalCapThree
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries

/-! Each literal terminal carrier is one whole dense macro packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours

/-- The footprint determines which squares have the shortened
height. Every square of the carrier is occupied. -/
def terminalDensePacket (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (height depth : ℕ) : Boundary a :=
  Boundary.macroSubset p a ha sizes Finset.univ
    (fun o => terminalMacroType F height depth (macroCellBox p a o))

theorem terminalDensePacket_footprints (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (height depth : ℕ) :
    (terminalDensePacket p a ha sizes F height depth).footprints = (macroGridBox p a sizes).finsetCells := by
  rw [terminalDensePacket, Boundary.macroSubset_footprints, macroGridCells_cover p a ha sizes]

theorem terminalDensePacket_heights (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (height depth : ℕ) (hd : depth < height) :
    ∀ x ∈ (terminalDensePacket p a ha sizes F height depth).anchors,
      0 < (terminalDensePacket p a ha sizes F height depth).height x ∧
      (terminalDensePacket p a ha sizes F height depth).height x ≤ height := by
  let f (o : Offset sizes) := terminalMacroType F height depth (macroCellBox p a o)
  intro x hx
  change x ∈ Finset.univ.map (macroAnchorEmbedding p a ha sizes) at hx
  obtain ⟨o, _, rfl⟩ := Finset.mem_map.mp hx
  change 0 < (Boundary.macroSubset p a ha sizes Finset.univ f).height
      (macroAnchorEmbedding p a ha sizes o) ∧
    (Boundary.macroSubset p a ha sizes Finset.univ f).height (macroAnchorEmbedding p a ha sizes o) ≤ height
  have h : (Boundary.macroSubset p a ha sizes Finset.univ f).height
      (macroAnchorEmbedding p a ha sizes o) = f o :=
    Boundary.ofIndexed_height _ _ _ _ _ _
  rw [h]
  dsimp only [f, terminalMacroType]
  split <;> omega

theorem terminalDensePacket_prefix (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (F : Finset (Site 2)) (height depth : ℕ) (start : ℤ) (hd : depth < height)
    (hF : F ⊆ (macroGridBox p a sizes).finsetCells)
    (hWhole : ∀ k : RegularBoxCellIndex (macroGridBox p a sizes) a,
      ∀ v ∈ (regularBoxCell (macroGridBox p a sizes) a k).finsetCells,
        v ∈ F → (regularBoxCell (macroGridBox p a sizes) a k).finsetCells ⊆ F) :
    (terminalDensePacket p a ha sizes F height depth).prefix start =
      terminalTopPrefix start height depth (macroGridBox p a sizes).finsetCells F := by
  let B := macroGridBox p a sizes
  let e := macroCellIndex p a ha sizes
  let S := terminalDensePacket p a ha sizes F height depth
  let f (o : Offset sizes) := terminalMacroType F height depth (macroCellBox p a o)
  have hwidth (j : Fin 2) : ∃ n : ℕ, B.upper j - B.lower j = ((a * n : ℕ) : ℤ) := by
    exact ⟨(sizes j : ℕ), by simp [B, macroGridBox, runGeometryBox]⟩
  have hCap := (terminalTopPrefix_macroGrid B F a height depth ha hd
    (macroGrid_thick p a sizes) hwidth hF hWhole start).2.2.2.2
  change S.prefix start = _
  rw [← hCap]
  have hRegion (o : Offset sizes) :
      tailPrismCells start (S.height (macroAnchorEmbedding p a ha sizes o))
        (square a (macroAnchorEmbedding p a ha sizes o)).finsetCells =
      tailPrismCells start (terminalMacroType F height depth (regularBoxCell B a (e o)))
        (regularBoxCell B a (e o)).finsetCells := by
    have hHeight : S.height (macroAnchorEmbedding p a ha sizes o) = f o := by
      change (Boundary.macroSubset p a ha sizes Finset.univ f).height
        (macroAnchorEmbedding p a ha sizes o) = f o
      exact Boundary.ofIndexed_height _ _ _ _ _ _
    have hBox : square a (macroAnchorEmbedding p a ha sizes o) = macroCellBox p a o := rfl
    rw [hHeight, hBox]
    dsimp only [f]
    rw [macroCellBox_eq_regularCell p a ha sizes]
  ext u
  constructor
  · intro hu
    obtain ⟨x, hx, hu⟩ := Finset.mem_biUnion.mp hu
    change x ∈ Finset.univ.map (macroAnchorEmbedding p a ha sizes) at hx
    obtain ⟨o, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_biUnion.mpr ⟨e o, Finset.mem_univ _, hRegion o ▸ hu⟩
  · intro hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨o, rfl⟩ := e.surjective k
    refine Finset.mem_biUnion.mpr ⟨macroAnchorEmbedding p a ha sizes o, ?_, (hRegion o).symm ▸ hk⟩
    exact Finset.mem_map.mpr ⟨o, Finset.mem_univ _, rfl⟩

/-- A box whose actual sides are positive macro multiples is a
macro-grid box with the original lower anchor. -/
theorem exists_macroGridBox_eq_of_widths (B : HalfOpenLatticeBox 2) (a : ℕ)
    (h : ∀ j, ∃ n : ℕ, 0 < n ∧ B.upper j - B.lower j = ((a * n : ℕ) : ℤ)) :
    ∃ sizes : Box 2, B = macroGridBox B.lower a sizes := by
  choose n hn hWidth using h
  let sizes : Box 2 := fun j => ⟨n j, hn j⟩
  refine ⟨sizes, HalfOpenLatticeBox.ext rfl ?_⟩
  funext j
  have hw := hWidth j
  change B.upper j = B.lower j + ((a * n j : ℕ) : ℤ)
  omega

/-- Assemble the disjoint physical carrier packets at their literal
heights. The separately indexed packets are available for gathering. -/
theorem exists_terminalDenseFamily {ι : Type*} (I : Finset ι) (B : HalfOpenLatticeBox 2)
    (H : ι → HalfOpenLatticeBox 2) (F : ι → Finset (Site 2)) (a : ℕ) (ha : 0 < a)
    (depth : ι → ℕ) (height : ℕ)
    (hWidth : ∀ p, ∀ j, ∃ n : ℕ, 0 < n ∧ (H p).upper j - (H p).lower j = ((a * n : ℕ) : ℤ))
    (hNest : ∀ p ∈ I, (H p).finsetCells ⊆ B.finsetCells)
    (hF : ∀ p ∈ I, F p ⊆ (H p).finsetCells)
    (hDepth : ∀ p ∈ I, depth p < height)
    (hWhole : ∀ p ∈ I, ∀ k : RegularBoxCellIndex (H p) a, ∀ v ∈ (regularBoxCell (H p) a k).finsetCells,
      v ∈ F p → (regularBoxCell (H p) a k).finsetCells ⊆ F p)
    (hDis : (I : Set ι).PairwiseDisjoint (fun p => (H p).finsetCells)) :
    ∃ (sizes : ι → Box 2) (S : Boundary a),
      let localPacket p := terminalDensePacket (H p).lower a ha (sizes p) (F p) height (depth p)
      (∀ p, H p = macroGridBox (H p).lower a (sizes p)) ∧
      S.anchors = I.biUnion (fun p => (localPacket p).anchors) ∧
      (∀ p ∈ I, ∀ u ∈ (localPacket p).anchors, S.height u = (localPacket p).height u) ∧
      S.Fits B.finsetCells height ∧
      ∀ start : ℤ, S.prefix start = I.biUnion
        (fun p => terminalTopPrefix start height (depth p) (H p).finsetCells (F p)) := by
  classical
  choose sizes hSizes using fun p => exists_macroGridBox_eq_of_widths (H p) a (hWidth p)
  let packet (p : ι) := terminalDensePacket (H p).lower a ha (sizes p) (F p) height (depth p)
  have hFoot (p : ι) : (packet p).footprints = (H p).finsetCells :=
    (terminalDensePacket_footprints _ _ _ _ _ _ _).trans (congrArg HalfOpenLatticeBox.finsetCells (hSizes p).symm)
  have hd : (I : Set ι).PairwiseDisjoint (fun p => (packet p).footprints) := by
    intro p hp q hq hne
    simpa only [hFoot] using hDis hp hq hne
  obtain ⟨S, hSAnchors, _, hSHeight, hSPrefix, _, _⟩ :=
    MultiDenseContextMovies.exists_boundary_family a ha I packet hd
  refine ⟨sizes, S, hSizes, hSAnchors, hSHeight, ?_, ?_⟩
  · intro u hu
    obtain ⟨p, hp, hu'⟩ := Finset.mem_biUnion.mp (hSAnchors ▸ hu)
    refine ⟨(hSHeight p hp u hu').trans_le (terminalDensePacket_heights _ _ _ _ _ _ _ (hDepth p hp) u hu').2, ?_⟩
    intro v hv
    apply hNest p hp
    rw [← hFoot p]
    exact Finset.mem_biUnion.mpr ⟨u, hu', hv⟩
  · intro start
    rw [hSPrefix start]
    apply Finset.biUnion_congr rfl
    intro p hp
    have hEq := hSizes p
    have hF' : F p ⊆ (macroGridBox (H p).lower a (sizes p)).finsetCells := by
      rw [← hEq]
      exact hF p hp
    have hWhole' : ∀ k : RegularBoxCellIndex (macroGridBox (H p).lower a (sizes p)) a,
        ∀ v ∈ (regularBoxCell (macroGridBox (H p).lower a (sizes p)) a k).finsetCells,
          v ∈ F p → (regularBoxCell (macroGridBox (H p).lower a (sizes p)) a k).finsetCells ⊆ F p := by
      generalize hl : (H p).lower = z at hEq ⊢
      rw [← hEq]
      exact hWhole p hp
    have hPrefix := terminalDensePacket_prefix (H p).lower a ha (sizes p) (F p)
      height (depth p) start (hDepth p hp) hF' hWhole'
    change (packet p).prefix start = _
    rw [hPrefix, ← congrArg HalfOpenLatticeBox.finsetCells hEq]

def terminalFamilyHost {ι : Type*} {T : Finset ι} (Q : HalfOpenLatticeBox 2)
    (H : ι → HalfOpenLatticeBox 2) (p : Option ↥T) : HalfOpenLatticeBox 2 :=
  p.elim Q (fun q => H q.val)

def terminalFamilyFoot {ι : Type*} {T : Finset ι} (F : ι → Finset (Site 2))
    (p : Option ↥T) : Finset (Site 2) :=
  p.elim ∅ (fun q => F q.val)

def terminalFamilyDepth {ι : Type*} {T : Finset ι} (depth : ι → ℕ) (p : Option ↥T) : ℕ :=
  p.elim 0 (fun q => depth q.val)

theorem terminalTopIncoming_eq_familyUnion {ι : Type*} (T : Finset ι) (Q : HalfOpenLatticeBox 2)
    (H : ι → HalfOpenLatticeBox 2) (F : ι → Finset (Site 2)) (depth : ι → ℕ) (start : ℤ) (height : ℕ) :
    terminalTopIncoming start height Q.finsetCells T (fun p => (H p).finsetCells) F depth =
      (Finset.univ : Finset (Option ↥T)).biUnion (fun p => terminalTopPrefix start height
        (terminalFamilyDepth depth p) (terminalFamilyHost Q H p).finsetCells (terminalFamilyFoot F p)) := by
  classical
  have hNone : terminalTopPrefix start height (terminalFamilyDepth depth (none : Option ↥T))
      (terminalFamilyHost Q H (none : Option ↥T)).finsetCells (terminalFamilyFoot F (none : Option ↥T)) =
        tailPrismCells start height Q.finsetCells := by
    ext u
    simp [terminalFamilyDepth, terminalFamilyHost, terminalFamilyFoot, terminalTopPrefix, mem_tailPrismCells]
  ext u
  constructor
  · intro hu
    rcases Finset.mem_union.mp hu with hq | ht
    · exact Finset.mem_biUnion.mpr ⟨none, Finset.mem_univ _, hNone.symm ▸ hq⟩
    · obtain ⟨p, hp, ht⟩ := Finset.mem_biUnion.mp ht
      exact Finset.mem_biUnion.mpr ⟨some ⟨p, hp⟩, Finset.mem_univ _, ht⟩
  · intro hu
    obtain ⟨p, _, hu⟩ := Finset.mem_biUnion.mp hu
    cases p with
    | none => exact Finset.mem_union_left _ (hNone ▸ hu)
    | some q => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q.val, q.property, hu⟩)

end ContinuousRectangleTilings



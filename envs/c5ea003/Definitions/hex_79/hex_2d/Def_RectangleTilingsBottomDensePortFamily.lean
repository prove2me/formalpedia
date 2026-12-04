-- Prove2me | Definitions.hex_79.hex_2d.Def_RectangleTilingsBottomDensePortFamily
-- name    : RectangleTilingsBottomDensePortFamily
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:47:20.56477+00:00
-- url     : https://prove2.me/theorems/792d9893-987f-569a-b942-91d9fcfe3876
-- title:
--   RectangleTilingsBottomDensePortFamily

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
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_fe.hex_73.Def_RectangleTilingsTerminalDensePackets
import Definitions.hex_4f.hex_66.Def_RectangleTilingsGatheredPortClosure
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_9d.hex_d5.Def_RectangleTilingsProtectedPortMovie
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_30.hex_5d.Def_RectangleTilingsMultiDenseContextMovies
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_1f.hex_72.Def_RectangleTilingsBottomEmission
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The initial positive stage exposes the literal family of dense arrays. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open TypedParticle ParticleBoundaryStages SparseDetours

/-- Emit all physical bottom holes at once. The recorded boundary is
exactly the union of the carrier macro boundaries, with the original
hole depth on each anchor. The positive height has a uniform bound. -/
theorem TwoAxisCondition.exists_bottomDensePortStage_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (T : Finset ι)
      (F : ι → HalfOpenLatticeBox 2) (depth : ι → ℕ) (a : ℕ) (ha : 0 < a) (start : ℤ)
      (upper margin : ℕ), C ≤ margin → Nat.ModEq (M : ℕ) a 1 →
      start ≡ 0 [ZMOD ((M : ℕ) : ℤ)] →
      BottomPortClearance C B T F →
      (∀ p ∈ T, depth p ≤ upper) →
      (∀ p ∈ T, ∀ j, ∃ n : ℕ, 0 < n ∧ (F p).upper j - (F p).lower j = ((a * n : ℕ) : ℤ)) →
      ∃ (H : ℕ) (sizes : ι → Box 2) (S : Boundary a),
        let holes := bottomPortHoles T F depth start
        let packet p := Boundary.ofMacroGrid (F p).lower a ha (sizes p) (depth p)
        (M : ℕ) ∣ H ∧ C ≤ H ∧ upper + margin ≤ H ∧ H < upper + margin + (M : ℕ) ∧
        (∀ p ∈ T, F p = macroGridBox (F p).lower a (sizes p)) ∧
        S.anchors = T.biUnion (fun p => (packet p).anchors) ∧
        (∀ p ∈ T, ∀ x ∈ (packet p).anchors, S.height x = depth p) ∧
        S.prefix start = holes ∧
        PositiveBoundaryStage P B.finsetCells (Boundary.empty a) S holes start H ∧
        Ideal.Quotient.mk (rectangleChargeIdeal P) (inventoryPolynomial M (S.inventory M)) =
          finiteRegionCharge P holes := by
  classical
  obtain ⟨C, hC, hFill⟩ := hP.exists_bottomPortEmission_threshold_three M (fun R hR => hM R hR 0)
  refine ⟨C, hC, ?_⟩
  intro ι B T F depth a ha start upper margin hMargin hPhase hStart hClear hDepth hGrid
  have hf (p : ↥T) := exists_macroGridBox_eq_of_widths (F p.val) a (hGrid p.val p.property)
  choose grid hgrid using hf
  let sizes (p : ι) : Box 2 := if hp : p ∈ T then grid ⟨p, hp⟩ else fun _ => 1
  have hs (p : ι) (hp : p ∈ T) : F p = macroGridBox (F p).lower a (sizes p) := by
    simpa only [sizes, dif_pos hp] using hgrid ⟨p, hp⟩
  let packet (p : ι) := Boundary.ofMacroGrid (F p).lower a ha (sizes p) (depth p)
  have hFoot (p : ι) (hp : p ∈ T) : (packet p).footprints = (F p).finsetCells := by
    dsimp only [packet]
    rw [Boundary.macro_footprints, ← congrArg HalfOpenLatticeBox.finsetCells (hs p hp)]
  have hd : (T : Set ι).PairwiseDisjoint (fun p => (packet p).footprints) := by
    intro p hp q hq hne
    change Disjoint (packet p).footprints (packet q).footprints
    rw [hFoot p hp, hFoot q hq]
    exact hClear.pairwiseDisjoint hp hq hne
  obtain ⟨H, hH, hLo, hHi, _⟩ := exists_bottomPortEmissionHeight T depth M upper margin M.pos hDepth
  have hHeights (p : ι) (hp : p ∈ T) : depth p ≤ H := (hDepth p hp).trans (by omega)
  obtain ⟨S, hAnchors, hSFoot, hType, hPre, hTail, _⟩ :=
    MultiDenseContextMovies.exists_boundary_family a ha T packet hd
  have hSHeight (p : ι) (hp : p ∈ T) (x : Site 2) (hx : x ∈ (packet p).anchors) :
      S.height x = depth p := hType p hp x hx
  have hPref : S.prefix start = bottomPortHoles T F depth start := by
    rw [hPre start]
    apply Finset.biUnion_congr rfl
    intro p hp
    rw [(packet p).prefix_constant start (depth p) (fun _ _ => rfl), hFoot p hp]
  have hTails : S.tail start H = bottomPortTails T F depth start H := by
    rw [hTail start H]
    apply Finset.biUnion_congr rfl
    intro p hp
    rw [(packet p).tail_constant start H (depth p) (fun _ _ => rfl), hFoot p hp]
  have hFits : S.Fits B.finsetCells H := by
    apply S.fits_of_footprints
    · rw [hSFoot]
      intro u hu
      obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
      rw [hFoot p hp] at hu
      exact (hClear.nested p hp).finsetCells_subset hu
    · intro x hx
      rw [hAnchors] at hx
      obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
      rw [hSHeight p hp x hx]
      exact hHeights p hp
  obtain ⟨hDisj, hTile, _⟩ := hFill B T F depth start H hClear hHeights hH
  have hStage := bottomEmission_positiveBoundaryStage B.finsetCells S
    (bottomPortHoles T F depth start) start hFits (hPref ▸ S.prefix_subset hFits start)
    (hTails.symm ▸ hDisj)
    (by simpa only [stageRegion, Boundary.empty_prefix, Finset.empty_union, hTails] using hTile)
  exact ⟨H, sizes, S, hH, by omega, hLo, hHi, hs, hAnchors, hSHeight, hPref, hStage,
    bottomPortBoundary_inventory_charge hP M hM T F depth start hPhase hStart S hPref⟩

end ContinuousRectangleTilings



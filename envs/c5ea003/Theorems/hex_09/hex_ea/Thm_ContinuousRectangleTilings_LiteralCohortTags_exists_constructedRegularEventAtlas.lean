-- Prove2me | Theorems.hex_09.hex_ea.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_constructedRegularEventAtlas
-- name    : ContinuousRectangleTilings.LiteralCohortTags.exists_constructedRegularEventAtlas
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:48:21.975245+00:00
-- url     : https://prove2.me/theorems/09eab498-189d-52ca-b58b-5029d36cb000
-- title:
--   Constructing the regular atlas for an ordinary event
-- statement:
--   For selected native receivers, stationary boxes and compartments for the ordinary cohorts, the theorem constructs protected two-sided route combs and array rooms under the stated mesh and size bounds. Their chosen lead sites retain the original tangential labels, the arrays fit their compartments, and the route and lead regions have the prescribed disjointness.
-- source:
--   Lean project Theorems/RectangleTilingsConstructedRegularEventAtlas.lean, lines 19–141. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and protected routing geometry (lines 194–204).

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
import Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
import Definitions.hex_6a.hex_09.Def_RectangleTilingsHeterogeneousReceiverSites
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_ff.hex_51.Def_RectangleTilingsProjectedCornerTubeClearance
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_a3.hex_d6.Def_RectangleTilingsStartingStreamEnclosure
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_82.hex_5d.Def_RectangleTilingsStartingCollarFamilyCharge
import Definitions.hex_28.hex_7b.Def_RectangleTilingsStartingCutPartition
import Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_35.hex_ef.Def_RectangleTilingsNativePathContacts
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_a4.hex_6e.Def_RectangleTilingsLiteralStageLimits
import Definitions.hex_fc.hex_f1.Def_RectangleTilingsGuardNeighborhood
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_43.hex_cf.Def_RectangleTilingsArrayTimeReversal
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_17.hex_08.Def_RectangleTilingsNativeMixedCombRegistry
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select the physical leads, private array rooms, and common regular cohort network. -/
set_option autoImplicit false
set_option maxHeartbeats 7600000
noncomputable section

section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

open RectilinearNetworkSkeleton PrivateCohortComb

theorem ContinuousRectangleTilings.LiteralCohortTags.exists_constructedRegularEventAtlas {ι σ : Type} [Fintype σ]
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (B : HalfOpenLatticeBox 3) (R guard : ↥S → HalfOpenLatticeBox 3)
    (stationary : σ → HalfOpenLatticeBox 3) (long : σ → Fin 3)
    (mesh chartFat minimum rawWidth rawGuard stationaryWidth allocatedRay roomMargin : ℕ) (hMesh : 0 < mesh)
    (old : Slot S level len start top → Site 3) (side : Slot S level len start top → Bool)
    (compartment : Cut S level len start top → HalfOpenLatticeBox 3) :
    let own := eventOwner S level len start top
    let rawHalo (v : ↥S) := paletteHalo (R v) (rawGuard + 1)
    let statHalo (p : σ) := paletteHalo (stationary p) 1
    let O := (Finset.univ : Finset σ)
    let nSlots := Fintype.card (Slot S level len start top)
    let nCuts := Fintype.card (Cut S level len start top)
    let size := max rawWidth stationaryWidth
    let nObs := Fintype.card ↥S + Fintype.card σ
    let deck := nCuts + nObs * size + nSlots * rawWidth + (nSlots + nCuts)
    let spine := 1 + nObs * size + (nSlots + nCuts)
    let reserve (j : Fin 3) := if j = 0 then deck else if j = 2 then spine else 0
    let inset := (chartFat : ℤ) + gridPitch mesh
    let compliant (Q : HalfOpenLatticeBox 3) :=
      ∀ j, B.lower j + inset ≤ Q.lower j ∧ Q.upper j + inset ≤ B.upper j
    (∀ v, (R v).IsNestedIn (guard v)) → (∀ v, (guard v).IsNestedIn B) →
    (∀ v j, (rawHalo v).upper j - (rawHalo v).lower j ≤ (rawWidth : ℤ)) →
    (∀ p j, j ≠ long p → (statHalo p).upper j - (statHalo p).lower j ≤ (stationaryWidth : ℤ)) →
    (∀ t j, j ≠ (2 : Fin 3) → (R (own t)).lower j ≤ (placedGridRoom mesh (old t)).lower j ∧
      (placedGridRoom mesh (old t)).upper j ≤ (R (own t)).upper j) →
    (∀ t j, j ≠ (2 : Fin 3) → old t j ∉ stationaryLeadBans O statHalo long mesh j) →
    Function.Injective (fun t => old t 1) →
    minimum + (Fintype.card ↥S * rawWidth + Fintype.card σ * stationaryWidth + nSlots + 1) *
      (4 * mesh) + 3 * mesh ≤ allocatedRay →
    (∀ t, (nativeFarReceiver (R (own t)) (side t) allocatedRay).IsNestedIn (guard (own t))) →
    inset ≤ (minimum : ℤ) →
    (∀ t, if side t then B.lower 2 + inset ≤ (guard (own t)).lower 2
      else (guard (own t)).upper 2 + inset ≤ B.upper 2) →
    (∀ t j, j ≠ (2 : Fin 3) → B.lower j + inset ≤ (placedGridRoom mesh (old t)).lower j ∧
      (placedGridRoom mesh (old t)).upper j + inset ≤ B.upper j) →
    (∀ j, 2 * (chartFat : ℤ) + ((reserve j : ℤ) + 2) * gridPitch mesh ≤ B.upper j - B.lower j) →
    (∀ z, compliant (compartment z)) →
    (∀ z j, 2 * (roomMargin : ℤ) + ((nCuts : ℤ) + (nObs * size + nSlots : ℕ) + 3) * gridPitch mesh ≤
      (compartment z).upper j - (compartment z).lower j) →
    ∃ (q : Slot S level len start top → Site 3) (array : Cut S level len start top → Site 3)
      (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
      (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃ ↥(cohortCombMembers S level len start top z))
      (hPair : Pairwise fun z u => Disjoint ((W z).physical mesh hMesh).arena ((W u).physical mesh hMesh).arena),
    let layout := commonTwoSidedCohortLayout S level len start top W order side mesh hMesh hPair
    let tube (t : Slot S level len start top) := nativeWideLeadTube (R (own t)) mesh (q t) (side t) false
    (∀ t j, j ≠ (2 : Fin 3) → q t j = old t j) ∧
    (∀ z j, (W z).roomSite (terminal j) = reindexSite cohortRoutingAxes ((order z j).val.elim q array)) ∧
    (∀ z j, (compartment z).lower j + (roomMargin : ℤ) ≤ (placedGridRoom mesh (array z)).lower j ∧
      (placedGridRoom mesh (array z)).upper j + (roomMargin : ℤ) ≤ (compartment z).upper j) ∧
    (layout.arena ⊆ (⟨fun j => B.lower j + (chartFat : ℤ), fun j => B.upper j - (chartFat : ℤ)⟩ :
      HalfOpenLatticeBox 3).finsetCells) ∧
    (∀ v, Disjoint layout.arena (rawHalo v).finsetCells) ∧ (∀ p, Disjoint layout.arena (statHalo p).finsetCells) ∧
    (∀ t, (tube t).IsNestedIn (guard (own t))) ∧
    (∀ t, (minimum : ℤ) ≤ (nativeWideLeadEnds (R (own t)) mesh (q t) (side t)).2 -
      (nativeWideLeadEnds (R (own t)) mesh (q t) (side t)).1) ∧
    (∀ t, Disjoint layout.arena (tube t).finsetCells) ∧
    (∀ t p, Disjoint (tube t).cells (stationary p).cells) ∧
    Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells := by sorry

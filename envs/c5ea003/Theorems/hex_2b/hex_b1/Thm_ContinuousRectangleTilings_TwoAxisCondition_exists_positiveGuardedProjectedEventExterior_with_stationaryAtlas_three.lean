-- Prove2me | Theorems.hex_2b.hex_b1.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveGuardedProjectedEventExterior_with_stationaryAtlas_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positiveGuardedProjectedEventExterior_with_stationaryAtlas_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:04:12.920922+00:00
-- url     : https://prove2.me/theorems/2bb1ca1b-0f9b-5d0c-8735-9eae3a9499e5
-- title:
--   Positive projected event exterior with stationary obstacles
-- statement:
--   Given a guarded three-dimensional event layout with native packet geometry and a stationary atlas, tile the exterior after deleting the exact saved region and designated omitted boxes. The assumptions give actual count and spacing control and zero charge for the prescribed complement.
-- source:
--   Lean project Theorems/RectangleTilingsGappedNativeProjectedExterior.lean, lines 190–396. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_f7.hex_4c.Def_RectangleTilingsCommonAtlasCuts
import Definitions.hex_b7.hex_a2.Def_RectangleTilingsAtlasEndpointGaps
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
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_ff.hex_51.Def_RectangleTilingsProjectedCornerTubeClearance
import Definitions.hex_05.hex_50.Def_RectangleTilingsProtectedLeadPlacement
import Definitions.hex_a4.hex_11.Def_RectangleTilingsActualCohortCombFamily
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_22.hex_c7.Def_RectangleTilingsCohortLayoutFamily
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The complete projected event complement uses the actual common endpoint atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 17000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positiveGuardedProjectedEventExterior_with_stationaryAtlas_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ B ∈ Q, ∀ j, (B j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N nativeBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ, 0 < fat ∧ 0 < clearance ∧
      ∀ gap height chartFat : ℕ, clearance ≤ gap → fat ≤ chartFat →
      ∀ {V E J κ σ : Type} [Fintype V] [Fintype E] [Fintype J] [Fintype κ] [Fintype σ]
        (B : HalfOpenLatticeBox 3) (R guard : κ → HalfOpenLatticeBox 3)
        (stationary : σ → HalfOpenLatticeBox 3)
        (mesh : ℕ) (_hMesh : 0 < mesh) (L : ProtectedNetworkLayout V E (mesh : ℤ))
        (owner : J → κ) (q : J → Site 3) (side : J → Bool) (remote : J → V)
        (omitted : κ → Finset (Site 3))
        (S : ∀ p, ProjectedReceiverSite Q M a K gap height (R p) (omitted p)),
      let tube (t : J) := nativeWideLeadTube (R (owner t)) mesh (q t) (side t) false
      let lead (t : J) := nativeWideLeadTube (R (owner t)) mesh (q t) (side t) true
      let saved := (Finset.univ.biUnion fun p => (stationary p).finsetCells) ∪
        (L.innerNetwork ∪ Finset.univ.biUnion (fun t => (lead t).finsetCells))
      let n := 2 * (Fintype.card κ + Fintype.card σ + Fintype.card V + (Fintype.card E + Fintype.card J) +
        Fintype.card V) + 2
      chartFat ≤ mesh →
      (∀ p j, IsCoarseAtlasCut B 0 mesh chartFat j ((R p).lower j) ∧
        IsCoarseAtlasCut B 0 mesh chartFat j ((R p).upper j)) →
      StationaryAtlasCuts B 0 mesh chartFat stationary →
      (∀ p, (R p).IsNestedIn (guard p)) → (∀ p, (guard p).IsNestedIn B) →
      (∀ p, (stationary p).IsNestedIn B) →
      (∀ p j, (R p).lower j < (R p).upper j) →
      (∀ p j, (stationary p).lower j < (stationary p).upper j) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (R p)) →
      (∀ p, ProjectedRodExterior.NonspanningTwo B (stationary p)) →
      (Pairwise fun p r => (guard p).SeparatedBy (guard r) 1) →
      (Pairwise fun p r => (stationary p).SeparatedBy (stationary r) 1) →
      (∀ p r, (R p).SeparatedBy (stationary r) 1) →
      (L.arena ⊆ (⟨fun j => B.lower j + (chartFat : ℤ), fun j => B.upper j - (chartFat : ℤ)⟩ :
          HalfOpenLatticeBox 3).finsetCells) →
      (∀ v j, ((mesh : ℤ) ∣ (L.room v).lower j) ∧ ((mesh : ℤ) ∣ (L.room v).upper j) ∧
        ((mesh : ℤ) ∣ (L.roomCore v).lower j) ∧ ((mesh : ℤ) ∣ (L.roomCore v).upper j)) →
      (∀ e j, ((mesh : ℤ) ∣ (L.corridorCore e).lower j) ∧ ((mesh : ℤ) ∣ (L.corridorCore e).upper j)) →
      (∀ p, Disjoint L.arena (paletteHalo (R p) 1).finsetCells) →
      (∀ p, Disjoint L.arena (paletteHalo (stationary p) 1).finsetCells) →
      (Pairwise fun v u => (L.room v).SeparatedBy (L.room u) (mesh : ℤ)) →
      (∀ t, (S (owner t)).axis = 2 ∧ (S (owner t)).side = side t) →
      (∀ t, L.room (remote t) = placedGridRoom mesh (q t) ∧ L.roomCore (remote t) = placedGridCore mesh (q t)) →
      (∀ t j, j ≠ (2 : Fin 3) → (R (owner t)).lower j ≤ (placedGridRoom mesh (q t)).lower j ∧
        (placedGridRoom mesh (q t)).upper j ≤ (R (owner t)).upper j) →
      (∀ t, (mesh : ℤ) ≤ (nativeWideLeadEnds (R (owner t)) mesh (q t) (side t)).2 -
        (nativeWideLeadEnds (R (owner t)) mesh (q t) (side t)).1) →
      (∀ t, (tube t).IsNestedIn (guard (owner t))) →
      (∀ t, Disjoint L.arena (tube t).finsetCells) →
      (∀ t p, Disjoint (tube t).cells (stationary p).cells) →
      (Pairwise fun t u => Disjoint (tube t).finsetCells (tube u).finsetCells) →
      (Nonempty κ ∨ (∀ j, B.lower j < B.upper j)) →
      (n * n) ^ 3 + 26 * Fintype.card V ≤ N → Fintype.card κ ≤ nativeBound →
      (∀ p, omitted p ⊆ (R p).finsetCells) →
      (Pairwise fun p r => (R p).SeparatedBy (R r) (2 * ((a * M + gap : ℕ) : ℤ))) →
      (height : ℤ) ≤ chartFat → (∀ p, (S p).required < chartFat) →
      (∀ p, if (S p).side then B.lower (S p).axis < (R p).lower (S p).axis
        else (R p).upper (S p).axis < B.upper (S p).axis) →
      finiteRegionCharge Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) = 0 →
      FiniteRegionTiling Q (B.finsetCells \ (saved ∪ Finset.univ.biUnion omitted)) := by sorry

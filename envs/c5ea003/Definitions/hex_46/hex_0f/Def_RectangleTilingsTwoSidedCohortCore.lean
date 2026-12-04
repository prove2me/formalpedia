-- Prove2me | Definitions.hex_46.hex_0f.Def_RectangleTilingsTwoSidedCohortCore
-- name    : RectangleTilingsTwoSidedCohortCore
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:00:49.988483+00:00
-- url     : https://prove2.me/theorems/460f963d-bc92-5244-8465-d269f3dc7482
-- title:
--   RectangleTilingsTwoSidedCohortCore

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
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
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_2a.hex_cc.Def_RectangleTilingsCoarseCombCutReadback
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_ea.hex_d8.Def_RectangleTilingsPaddedWideLandingBudget
import Definitions.hex_ea.hex_de.Def_RectangleTilingsPhasedStationaryEnclosure
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_0a.hex_fa.Def_RectangleTilingsStartingNativeOwnerNode
import Definitions.hex_63.hex_c7.Def_RectangleTilingsTrimmedCohortArrays
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_57.hex_60.Def_RectangleTilingsNativeFreeCornerWindow
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_d7.hex_97.Def_RectangleTilingsNativeTrackPositiveExterior
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_62.hex_cc.Def_RectangleTilingsNativeAuxiliaryBranches
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_d5.hex_5e.Def_RectangleTilingsAuxiliaryCutAtlasCover
import Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
import Definitions.hex_e1.hex_62.Def_RectangleTilingsCompressedNativeInput
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
import Definitions.hex_02.hex_0f.Def_RectangleTilingsTwoSidedCohortAtlas
import Definitions.hex_d0.hex_c8.Def_RectangleTilingsTwoSidedCohortNetwork
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_8e.hex_d4.Def_RectangleTilingsActualCohortCombMembers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Literal cap and lead attachments inside each actual placed cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open PrivateCohortComb RectilinearNetworkSkeleton

variable {ι : Type} {S : Finset ι} {level : ι → ℤ} {len : ι → ℕ} {start top : ℤ}
  (W : ∀ z, TwoSidedCohortComb (CohortSize S level len start top z))
  (order : ∀ z, Fin (CohortSize S level len start top z + 1) ≃
    ↥(cohortCombMembers S level len start top z))
  (side : Slot S level len start top → Bool)

abbrev CohortNative (z : Cut S level len start top) := ↥(groups S level len start top z)

def localCohortNativeRoom (z : Cut S level len start top) (t : CohortNative z) :
    Room (CohortSize S level len start top z) :=
  terminal ((order z).symm ⟨.inl t.val, (inl_mem_cohortCombMembers S level len start top).mpr
    ((mem_groups S level len start top).mp t.property)⟩)

def localCohortOutputRoom (z : Cut S level len start top) :
    Room (CohortSize S level len start top z) :=
  terminal (cohortOutputIndex S level len start top order z)





/-- Assemble the actual microscopic tracks, the full straight leads and
all regular inner primitives into one positive periodic core cover. -/
def twoSidedCohortCoreCover (T : ℕ) (hT : 0 < T) (M width : ℕ)
    (hWidth : width ≤ T) (hPeriod : M ∣ T)
    (R : Slot S level len start top → HalfOpenLatticeBox 3)
    (q : Slot S level len start top → Site 3)
    (path : Slot S level len start top → Finset (Site 3))
    (z : Cut S level len start top)
    (hPath : ∀ t : CohortNative z, CohortCoreCover M width (path t.val))
    (hLength : ∀ t : CohortNative z, (T : ℤ) ≤
      (nativeWideLeadEnds (R t.val) T (q t.val) (side t.val)).2 -
      (nativeWideLeadEnds (R t.val) T (q t.val) (side t.val)).1) :
    let L := twoSidedCohortLayout S level len start top W order side T hT z
    let lead (t : CohortNative z) := nativeWideLeadTube (R t.val) T (q t.val) (side t.val) true
    (∀ t : CohortNative z, Disjoint L.innerNetwork (lead t).finsetCells) →
    (Pairwise fun t u : CohortNative z => Disjoint (lead t).finsetCells (lead u).finsetCells) →
    (Pairwise fun t u : CohortNative z => Disjoint (path t.val) (path u.val)) →
    (∀ t : CohortNative z, Disjoint (path t.val)
      (L.innerNetwork ∪ Finset.univ.biUnion fun u : CohortNative z => (lead u).finsetCells)) →
    CohortCoreCover M width ((Finset.univ.biUnion fun t : CohortNative z => path t.val) ∪
      (L.innerNetwork ∪ Finset.univ.biUnion fun t : CohortNative z => (lead t).finsetCells)) := by
  intro L lead hOuter hPair hPathPair hOut
  have hDiv : (M : ℤ) ∣ (T : ℤ) := by exact_mod_cast hPeriod
  obtain ⟨hRooms, hLinks⟩ := twoSidedCohortLayout_meshEndpoints W order side T hT z
  exact L.cohortCoreCover_withLeads (Int.natCast_pos.mpr hT) M width (Int.ofNat_le.mpr hWidth)
    (fun t : CohortNative z => nativeWideLeadTube (R t.val) T (q t.val) (side t.val) false) lead
    (fun _ => 2) (fun t : CohortNative z => path t.val) hPath
    (fun v j => hDiv.trans (dvd_sub (hRooms v j).2.2.2 (hRooms v j).2.2.1))
    (fun e j _ => hDiv.trans (dvd_sub (hLinks e j).2.2.2 (hLinks e j).2.2.1))
    (fun t => nativeWideLead_shell (R t.val) T (q t.val) (side t.val) (hLength t))
    (fun t j hj => by
      change (M : ℤ) ∣ (nativeWideLeadTube (R t.val) T (q t.val) (side t.val) true).upper j -
        (nativeWideLeadTube (R t.val) T (q t.val) (side t.val) true).lower j
      have hp := placedGridCore_meshEndpoints T (q t.val) j
      simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using
        hDiv.trans (dvd_sub hp.2 hp.1))
    hOuter hPair hPathPair hOut

end ContinuousRectangleTilings.LiteralCohortTags



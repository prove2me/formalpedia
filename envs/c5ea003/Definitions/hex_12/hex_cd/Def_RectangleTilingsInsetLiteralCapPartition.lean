-- Prove2me | Definitions.hex_12.hex_cd.Def_RectangleTilingsInsetLiteralCapPartition
-- name    : RectangleTilingsInsetLiteralCapPartition
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:08:13.251722+00:00
-- url     : https://prove2.me/theorems/12cda07f-42dc-561e-9c9c-7db17938c506
-- title:
--   RectangleTilingsInsetLiteralCapPartition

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_18.hex_5b.Def_RectangleTilingsUniformSingleMovePhase
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_05.hex_40.Def_RectangleTilingsPrivateWrapperForeignExterior
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_49.hex_1a.Def_RectangleTilingsInsetPhaseCapGrid
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Split one literal phase cap into positive ordinary pieces and its actual
uncovered corners. The cap may have depth zero when its phase meets the wall. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure InsetLiteralCapPartition {ι : Type} (P : Finset (Box 3))
    (A B : HalfOpenLatticeBox 2) (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (phase : Site 2) (mesh : ℕ) (cut : ℤ) (height : ℕ) (upper : Bool) where
  ordinary : Finset (Site 3)
  corners : Finset (HalfOpenLatticeBox 2)
  count_le : corners.card ≤ 4
  ordinary_positive : FiniteRegionTiling P ordinary
  corner_data : ∀ C ∈ corners, C.IsGridCell (insetPhaseCapCuts A B phase mesh) ∧
    (∀ j, (C.lower j = A.lower j ∨ C.upper j = A.upper j) ∧
      (mesh : ℤ) ≤ C.upper j - C.lower j ∧ C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ)) ∧
    C.IsNestedIn A
  corner_pair : (corners : Set (HalfOpenLatticeBox 2)).PairwiseDisjoint
    HalfOpenLatticeBox.finsetCells
  active_clear : ∀ C ∈ corners, ∀ i ∈ I,
    (R i).lower 0 ≤ (inwardCapPrism cut height (!upper) A).lower 0 →
    (inwardCapPrism cut height (!upper) A).upper 0 ≤ (R i).upper 0 →
    Disjoint C.finsetCells (tailLatticeBox (R i)).finsetCells
  ordinary_clear : ∀ C ∈ corners, Disjoint ordinary (inwardCapPrism cut height (!upper) C).finsetCells
  exact_cover : ordinary ∪ corners.biUnion (fun C => (inwardCapPrism cut height (!upper) C).finsetCells) =
    (inwardCapPrism cut height (!upper) A).finsetCells \ I.biUnion (fun i => (R i).finsetCells)

def InsetLiteralCapPartition.empty {ι : Type} (P : Finset (Box 3))
    (A B : HalfOpenLatticeBox 2) (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
    (phase : Site 2) (mesh : ℕ) (cut : ℤ) (upper : Bool) :
    InsetLiteralCapPartition P A B I R phase mesh cut 0 upper := by
  have hEmpty : (inwardCapPrism cut 0 (!upper) A).finsetCells = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have h := ((inwardCapPrism cut 0 (!upper) A).mem_finsetCells_iff u).mp hu 0
    simp [inwardCapPrism, tailPrismBox] at h
    exact (not_lt_of_ge h.1) h.2
  refine ⟨∅, ∅, by simp, FiniteRegionTiling.empty P, by simp, ?_, by simp, by simp, ?_⟩
  · simp
  · simp [hEmpty]



end ContinuousRectangleTilings



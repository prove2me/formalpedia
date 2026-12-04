-- Prove2me | Definitions.hex_a7.hex_ef.Def_RectangleTilingsProjectedNativeStage
-- name    : RectangleTilingsProjectedNativeStage
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:35:31.065492+00:00
-- url     : https://prove2.me/theorems/a7ef7dd4-5bc6-5113-bc67-a17b03ce7b37
-- title:
--   RectangleTilingsProjectedNativeStage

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_81.hex_4b.Def_RectangleTilingsLiteralProducerCatalogue
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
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
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_a3.hex_58.Def_RectangleTilingsCapCornerReservedBand
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_9f.hex_b0.Def_RectangleTilingsNativeProducerOrientation
import Definitions.hex_fc.hex_1c.Def_RectangleTilingsProjectedSpineScales
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_52.hex_da.Def_RectangleTilingsProducerCollarInventory
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read the selected native enclosures and their literal packet faces. -/

set_option autoImplicit false
set_option maxHeartbeats 9200000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours

structure ProjectedNativeStage {κ : Type} (P : Finset (Box 3)) (M fine : ℕ+)
    (a packetCount packetGap collarHeight shortWidth rim : ℕ)
    (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2)
    (raw : κ → HalfOpenLatticeBox 3) (lo hi phase : ℤ) (grid : Site 3) (reach : ℤ) where
  E : κ → HalfOpenLatticeBox 3
  window : κ → HalfOpenLatticeBox 2
  outlet : ∀ i, ExteriorReceiver P M a packetCount packetGap (E i)
  nests : ∀ i, (raw i).IsNestedIn (E i) ∧ (E i).IsNestedIn A
  extent : ∀ i j, (raw i).lower j - (E i).lower j ≤ reach ∧ (E i).upper j - (raw i).upper j ≤ reach
  capped :
    ∀ i,
      (((E i).upper 0 ≤ A.lower 0 ∨ lo ≤ (E i).lower 0) ∨
        (E i).lower 0 ≤ A.lower 0 ∧ lo ≤ (E i).upper 0) ∧
      (((E i).upper 0 ≤ hi ∨ A.upper 0 ≤ (E i).lower 0) ∨
        (E i).lower 0 ≤ hi ∧ A.upper 0 ≤ (E i).upper 0)
  phases : ∀ i, max lo ((E i).lower 0) ≤ min hi ((E i).upper 0) ∧
    max lo ((E i).lower 0) ≡ phase [ZMOD (M : ℤ)] ∧ min hi ((E i).upper 0) ≡ phase [ZMOD (M : ℤ)]
  lateral : ∀ i (j : Fin 2),
    ((3 * (fine : ℕ) : ℕ) : ℤ) ≤ (E i).upper j.succ - (E i).lower j.succ ∧
    (((E i).lower j.succ = A.lower j.succ ∨ (rim : ℤ) ≤ (E i).lower j.succ - A.lower j.succ) ∧
      ((E i).upper j.succ = A.upper j.succ ∨ (rim : ℤ) ≤ A.upper j.succ - (E i).upper j.succ)) ∧
    (E i).lower j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine ∧
    (E i).upper j.succ ∈ wallTrimmedGridCuts (A.lower j.succ) (A.upper j.succ) (grid j.succ) fine
  nonspanning : ∀ i, TwoNonspanningCoordinates (tailLatticeBox A) (tailLatticeBox (E i))
  frame : ∀ i, (window i).IsNestedIn B ∧ (window i).IsNestedIn (tailLatticeBox (E i)) ∧
    (∀ j, (window i).upper j - (window i).lower j = (shortWidth : ℤ)) ∧
    ∀ j : Fin 2, (window i).lower j ≤ (outlet i).frame.frame.box.lower j.succ ∧
      (outlet i).frame.frame.box.upper j.succ ≤ (window i).upper j
  receiver : ∀ i, (outlet i).axis = 0 ∧ (outlet i).height = collarHeight
  normalCollar : ∀ i,
    lo ≤ (outlet i).sourceCollarStart collarHeight ∧ (outlet i).sourceCollarStart collarHeight + (collarHeight : ℤ) ≤ hi ∧
    (outlet i).sourceCollarStart collarHeight ≡ phase [ZMOD (M : ℤ)] ∧
    (outlet i).sourceCollarStart collarHeight + (collarHeight : ℤ) ≡ phase [ZMOD (M : ℤ)]
  tile : ∀ i, FiniteRegionTiling P (((E i).finsetCells \ (raw i).finsetCells) ∪ (outlet i).output)



end ContinuousRectangleTilings



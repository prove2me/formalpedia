-- Prove2me | Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
-- name    : RectangleTilingsConstructedUnaryParkingSlot
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:08:08.587676+00:00
-- url     : https://prove2.me/theorems/22917c65-19af-55cb-b6f1-8cd7a2be0b14
-- title:
--   RectangleTilingsConstructedUnaryParkingSlot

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_b4.hex_2d.Def_RectangleTilingsUnaryParkingTemporalBounds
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
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting

/-! Apply the constructed positive move to the actual unary parking
slot. All old lanes are the literal original-or-parked registry. The
required source guards are fixed before any source count or chronology.
Only native W geometry and its exact projected complement fill remain
external; the continuing enlargement and physical disjointness do not.
-/

set_option autoImplicit false
set_option maxHeartbeats 15000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

namespace FixedRunParking.UnaryParkingConnectors

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish arrival : ℤ}
  {R : FixedRunParking M movie ambient I source J obstacle gap margin}
  {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {minWidth : ℕ}



structure NativeSlotGeometry {ν : Type}
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth) (p : ↥I)
    {pad : ℕ} (window : SelectedLiteralPhaseWindow ambient (source p.val).phaseGroup pad)
    (gridMesh growth : ℕ) (basePhase : Site 3) (physical : Finset (Site 3))
    (N : Finset ν) (W : ν → HalfOpenLatticeBox 3) : Prop where
  native : ∀ q ∈ N, (W q).IsNestedIn (ambient.axisSlab (source p.val).normal window.start window.finish) ∧
    (W q).lower (source p.val).normal ≡ window.start [ZMOD (M : ℤ)] ∧
    (W q).upper (source p.val).normal ≡ window.start [ZMOD (M : ℤ)]
  native_charge : finiteRegionCharge (deleteAxisPalette P movie) (N.biUnion fun q => (W q).finsetCells) = 0
  physical_wrapper : physical ⊆ phaseCapCells ambient (source p.val).normal window.start window.finish ∪
    N.biUnion (fun q => (W q).finsetCells)
  physical_inside : physical ⊆ ambient.finsetCells
  physical_charge : finiteRegionCharge (deleteAxisPalette P movie) (ambient.finsetCells \ physical) = 0
  native_grid : ∀ q ∈ N, ∀ j ≠ (source p.val).normal,
    (W q).lower j ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh ∧
    (W q).upper j ∈ wallTrimmedGridCuts (ambient.lower j) (ambient.upper j) (basePhase j) gridMesh
  source_avoid : ∀ b : Bool, ∀ q ∈ N,
    (if b then (R.parked p.val).footprint else (source p.val).footprint).SeparatedBy (W q) 1
  connected :
    let axis := (source p.val).normal
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let time := (C.cell (unaryOrder I p.val)).lower
    let height := (C.cell (unaryOrder I p.val)).width
    ∀ k < window.n, let z := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
      RegionPathConnected LatticeUnitAdjacent
        ((tailPrismBox time height (phaseLateralBox ambient axis f)).cells \
          (((N.filter fun q => (W q).lower axis ≤ z ∧ z + (M : ℤ) ≤ (W q).upper axis).biUnion
            fun q => (tailPrismBox time height (phaseLateralBox (W q) axis f)).finsetCells) : Set (Site 3)))
  nonempty :
    let axis := (source p.val).normal
    let e := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis e (phaseMovieFirstEquiv_spec movie axis)
    let time := (C.cell (unaryOrder I p.val)).lower
    let height := (C.cell (unaryOrder I p.val)).width
    ∀ k < window.n, let z := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
      ((tailPrismBox time height (phaseLateralBox ambient axis f)).finsetCells \
        (N.filter fun q => (W q).lower axis ≤ z ∧ z + (M : ℤ) ≤ (W q).upper axis).biUnion
          (fun q => (tailPrismBox time height (phaseLateralBox (W q) axis f)).finsetCells)).Nonempty
  continuing_avoid : ∀ q ∈ I.erase p.val, ∀ v ∈ N,
    (R.state (unaryOrder I) (unaryOrder I p.val) q).footprint.SeparatedBy (W v) ((1 + growth : ℕ) : ℤ)

end FixedRunParking.UnaryParkingConnectors

def unarySlotSourceClearance (M : ℕ+) (C gridMesh pad : ℕ) (depth : Fin 3 → ℕ) : ℕ :=
  max (C + 3 * gridMesh)
    (max (pad + (M : ℕ) + max (C + (M : ℕ)) (C + 2 * gridMesh)) (Finset.univ.sup depth)) + 1





end ContinuousRectangleTilings



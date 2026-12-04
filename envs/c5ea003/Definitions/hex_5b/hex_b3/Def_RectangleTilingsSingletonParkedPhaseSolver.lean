-- Prove2me | Definitions.hex_5b.hex_b3.Def_RectangleTilingsSingletonParkedPhaseSolver
-- name    : RectangleTilingsSingletonParkedPhaseSolver
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:00:33.929281+00:00
-- url     : https://prove2.me/theorems/5bb39e3e-7e7e-5682-9dee-a6ad12c24715
-- title:
--   RectangleTilingsSingletonParkedPhaseSolver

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_e1.hex_08.Def_RectangleTilingsGroupedTargetBlockFamily
import Definitions.hex_e2.hex_04.Def_RectangleTilingsActualPhaseStationaryCatalogue
import Definitions.hex_04.hex_e2.Def_RectangleTilingsSingletonParkedCollectorBlocks
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! An actual parked-terminal phase plan has the original finite native,
foreign and terminal keys. Its blocks contain literal singleton frames,
not a caller-supplied enumerated solver catalogue. The uniform solver is
chosen here, and the temporary continuing-lane shell is restored exactly.
Only the native cap-and-middle complement is left as a positive filling
input after a plan with its checked padding shell has been constructed. -/

set_option autoImplicit false
set_option maxHeartbeats 10000000
noncomputable section

namespace ContinuousRectangleTilings
open scoped Classical

structure SingletonParkedPhasePlan {ν ε τ : Type} (P : Finset (Box 4)) (M : ℕ+)
    (movie : Fin 4) (axis : Fin 3) (A : HalfOpenLatticeBox 3) (time : ℤ) (height : ℕ)
    (start : ℤ) (n : ℕ) (I : Finset ν) (W : ν → HalfOpenLatticeBox 3)
    (J : Finset ε) (E : ε → HalfOpenLatticeBox 3) (physical raw : Finset (Site 3))
    (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool)
    (minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ) : Prop where
  start_inside : A.lower axis ≤ start
  finish_inside : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis
  ordered : ∀ j, A.lower j ≤ A.upper j
  native : ∀ p ∈ I, (W p).IsNestedIn (A.axisSlab axis start (start + ((n * (M : ℕ) : ℕ) : ℤ))) ∧
    (W p).lower axis ≡ start [ZMOD (M : ℤ)] ∧ (W p).upper axis ≡ start [ZMOD (M : ℤ)]
  native_charge : finiteRegionCharge (deleteAxisPalette P movie) (I.biUnion fun p => (W p).finsetCells) = 0
  physical_wrapper : physical ⊆ phaseCapCells A axis start (start + ((n * (M : ℕ) : ℕ) : ℤ)) ∪
    I.biUnion (fun p => (W p).finsetCells)
  physical_inside : physical ⊆ A.finsetCells
  ambient_charge : finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0
  physical_foreign : Disjoint physical (J.biUnion fun p => (E p).finsetCells)
  foreign : ∀ p ∈ J, (E p).IsNestedIn A ∧
    max start ((E p).lower axis) ≡ start [ZMOD (M : ℤ)] ∧
    min (start + ((n * (M : ℕ) : ℕ) : ℤ)) ((E p).upper axis) ≡ start [ZMOD (M : ℤ)] ∧
    ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j
  foreign_pair : (J : Set ε).PairwiseDisjoint fun p => (E p).finsetCells
  middle_foreign : Disjoint (I.biUnion fun p => (W p).finsetCells) (J.biUnion fun p => (E p).finsetCells)
  terminal_fits :
    ((S.filter fun p => (clip p).axis = movie.succAbove axis ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]).biUnion
      fun p => (clip p).movieCells) ⊆
    extrudedRegion movie time height (A.finsetCells \
      ((phaseCapCells A axis start (start + ((n * (M : ℕ) : ℕ) : ℤ)) ∪
        I.biUnion (fun p => (W p).finsetCells)) ∪ J.biUnion (fun p => (E p).finsetCells)))
  raw_subset : raw ⊆ J.biUnion (fun p => (E p).finsetCells)
  shell : FiniteRegionTiling P (extrudedRegion movie time height ((J.biUnion fun p => (E p).finsetCells) \ raw))
  native_count : I.card ≤ nativeCount
  carrier_count : J.card + S.card ≤ carrierCount
  blocks :
    let target := movie.succAbove axis
    let e := phaseMovieFirstEquiv movie axis
    let ambient := projectedLatticeBox (extrudedBox movie time height A) target
    let projected := fun B : HalfOpenLatticeBox 3 => projectedLatticeBox (extrudedBox movie time height B) target
    let packet := fun p => (projectedLatticeBox (clip p).box (clip p).axis).reindex e
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    ∀ k < n,
      let z := start + ((k * (M : ℕ) : ℕ) : ℤ)
      let activeW := I.filter fun p => (W p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (W p).upper axis
      let activeE := J.filter fun p => (E p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (E p).upper axis
      let activeS := group.filter fun p => (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)
      ActualBoundaryGroupedGeometry minimum 1 oldBound oldClear C mesh (oldBound + 2 * oldClear)
        (ambient.reindex e) activeW activeE activeS
        (fun p => (projected (W p)).reindex e) (fun p => (projected (E p)).reindex e)
        (fun p => activeS.filter fun q => q = p) packet
        (fun p => parkedTerminalFrame oldClear (packet p)) upper

namespace SingletonParkedPhasePlan

variable {ν ε τ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {axis : Fin 3}
  {A : HalfOpenLatticeBox 3} {time start : ℤ} {height n : ℕ}
  {I : Finset ν} {W : ν → HalfOpenLatticeBox 3} {J : Finset ε} {E : ε → HalfOpenLatticeBox 3}
  {physical raw : Finset (Site 3)} {S : Finset τ} {clip : τ → PeriodicMovieClip M movie} {upper : τ → Bool}
  {minimum nativeCount carrierCount oldBound oldClear C mesh : ℕ}
  (H : SingletonParkedPhasePlan P M movie axis A time height start n I W J E physical raw S clip upper
    minimum nativeCount carrierCount oldBound oldClear C mesh)

include H





end SingletonParkedPhasePlan



end ContinuousRectangleTilings



-- Prove2me | Theorems.hex_5d.hex_62.Thm_ContinuousRectangleTilings_ProjectedArray_ArrayBoundary_nativeColumns_with_unchangedPhysical
-- name    : ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.nativeColumns_with_unchangedPhysical
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:56:12.321795+00:00
-- url     : https://prove2.me/theorems/5d62ba1e-305e-5d84-8085-953b9b7f3524
-- title:
--   A common native registry of literal columns and held array footprints
-- statement:
--   Given a held array inside a protected room and a separated family of physical columns, the theorem combines their original footprints into one bounded registry. It preserves nesting, wall bounds and pairwise clearance, and the enlarged reserved union still has a neutral complement if the physical complement was neutral.
-- source:
--   Lean project Theorems/RectangleTilingsMachineNativeColumns.lean, lines 14–119. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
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
import Definitions.hex_7b.hex_bf.Def_RectangleTilingsNativeForeignClearance
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The bounded columns of the machine collar consist of the original
physical holes and the exact shared-room array footprints. -/

set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open scoped Classical

theorem ContinuousRectangleTilings.ProjectedArray.ArrayBoundary.nativeColumns_with_unchangedPhysical {ι : Type} {P : Finset (Box 4)}
    {movie : Fin 4} {scale : ℕ} (U : ArrayBoundary P movie scale)
    (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ))
    (A room : HalfOpenLatticeBox 3) (I : Finset ι) (B : ι → HalfOpenLatticeBox 3)
    (minimum bound count : ℕ) (guard : ℤ)
    (hMinimum : minimum ≤ scale) (hBound : scale * (M : ℕ) ≤ bound) (hGuard : 0 ≤ guard)
    (hCount : I.card + U.carriers.card ≤ count)
    (hRoom : room.IsNestedIn A)
    (hRoomWall : ∀ j, A.lower j + guard ≤ room.lower j ∧ room.upper j + guard ≤ A.upper j)
    (hTrack : ∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn room)
    (hTrackPair : (U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (U.atom p) scale).SeparatedBy (arrayFootprint movie (U.atom q) scale) guard)
    (hOld : ∀ p ∈ I, (B p).IsNestedIn A)
    (hOldWidth : ∀ p ∈ I, ∀ j, (minimum : ℤ) ≤ (B p).upper j - (B p).lower j ∧
      (B p).upper j - (B p).lower j ≤ (bound : ℤ))
    (hOldWall : ∀ p ∈ I, ∀ j, ((B p).lower j = A.lower j ∨ guard ≤ (B p).lower j - A.lower j) ∧
      ((B p).upper j = A.upper j ∨ guard ≤ A.upper j - (B p).upper j))
    (hOldPair : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) guard)
    (hOldRoom : ∀ p ∈ I, room.SeparatedBy (B p) guard) :
    let K := I.disjSum U.carriers
    let boxes := Sum.elim B (fun p => arrayFootprint movie (U.atom p) scale)
    let physical := I.biUnion (fun p => (B p).finsetCells)
    let raw := physical ∪ U.footprintSupport
    K.card ≤ count ∧
    (K.biUnion fun p => (boxes p).finsetCells) = raw ∧
    (∀ p ∈ K, (boxes p).IsNestedIn A) ∧
    (∀ p ∈ K, ∀ j, (minimum : ℤ) ≤ (boxes p).upper j - (boxes p).lower j ∧
      (boxes p).upper j - (boxes p).lower j ≤ (bound : ℤ)) ∧
    (∀ p ∈ K, ∀ j, ((boxes p).lower j = A.lower j ∨ guard ≤ (boxes p).lower j - A.lower j) ∧
      ((boxes p).upper j = A.upper j ∨ guard ≤ A.upper j - (boxes p).upper j)) ∧
    ((K : Set (ι ⊕ ArrayCarrier P)).Pairwise fun p q => (boxes p).SeparatedBy (boxes q) guard) ∧
    (finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
      finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ raw) = 0) := by sorry

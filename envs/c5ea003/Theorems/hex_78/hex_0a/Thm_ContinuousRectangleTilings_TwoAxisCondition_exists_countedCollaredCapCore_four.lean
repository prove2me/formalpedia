-- Prove2me | Theorems.hex_78.hex_0a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_countedCollaredCapCore_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_countedCollaredCapCore_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:51:56.086735+00:00
-- url     : https://prove2.me/theorems/780aab7e-fc6f-5554-a372-d9d26a513428
-- title:
--   Counted cap core with literal array collars
-- statement:
--   Choose a cap array boundary of the specified height, nest its footprints in periodic collars inside a marked chart room, and cover the remaining projected core by boundedly many auxiliary primitives. The array and core count bounds are fixed before the requested array and collar clearances.
-- source:
--   Lean project Theorems/RectangleTilingsCountedCollaredCapCore.lean, lines 17–161. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_60.hex_07.Def_RectangleTilingsCohortHoldingRooms
import Definitions.hex_5c.hex_9a.Def_RectangleTilingsCountedCapRoom
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose the real cap array and compile the exact auxiliary core after
its enlarged positive collars have been included in the marked chart. -/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_countedCollaredCapCore_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad width : ℕ) (hWidth : 0 < width) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ scale ≥ minimum, Nat.ModEq (M : ℕ) scale 1 →
    ∀ oldCount chartCount : ℕ, ∃ K fat limit : ℕ, 0 < fat ∧
    ∀ arrayGap : ℕ, ∀ W ≥ minimum, pad ≤ W → (M : ℕ) ∣ W → ∀ space : ℤ, 0 ≤ space → space + 2 * radius + (M : ℤ) < (W : ℤ) →
    ∃ roomFloor : ℕ,
    ∀ {ι : Type} (base : HalfOpenLatticeBox 3) (I : Finset ι) (E : ι → HalfOpenLatticeBox 3),
    let V := base.finsetCells \ I.biUnion fun p => (E p).finsetCells
    I.card ≤ oldCount → (∀ p ∈ I, (E p).IsNestedIn base) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) V = 0 →
    ∀ (chart : ExteriorFatChart fat V) (mark : Fin chart.count) (room : HalfOpenLatticeBox 3) (start : ℤ) (height : ℕ),
    chart.count ≤ chartCount → room.IsNestedIn (chart.cell mark) →
    (∀ j, (roomFloor : ℤ) ≤ room.upper j - room.lower j) → minimum ≤ height →
    ∃ U : ArrayBoundary P movie scale,
    let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
    let outer (p : ArrayCarrier P) := ambientColumnCollar room (box p) W
    let core := V \ U.carriers.biUnion (fun p => (outer p).finsetCells)
    U.carriers.card ≤ K ∧ (∀ p ∈ U.carriers, U.height p = height) ∧
    (∀ p ∈ U.carriers, (box p).IsNestedIn (outer p) ∧ (outer p).IsNestedIn room) ∧
    (∀ p ∈ U.carriers, ∀ j, room.lower j + (arrayGap : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + (arrayGap : ℤ) ≤ room.upper j) ∧
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (box p).SeparatedBy (box q) (arrayGap : ℤ)) ∧
    ((U.carriers : Set (ArrayCarrier P)).PairwiseDisjoint fun p => (outer p).finsetCells) ∧
    (∀ p ∈ U.carriers, ∀ j, (pad : ℤ) ≤ (outer p).upper j - (outer p).lower j) ∧
    (∀ p ∈ U.carriers, ∀ Q : HalfOpenLatticeBox 3, Q.SeparatedBy (outer p) 0 → Q.SeparatedBy (box p) space) ∧
    (∃ S : ∀ p : ↥U.carriers, CapCollarPrimitives P M movie start height radius space (outer p.val) (box p.val),
      ∀ p q, let j := (S p).normal q
        (pad : ℤ) ≤ ((S p).box q).upper j - ((S p).box q).lower j ∧
        room.lower j + (pad : ℤ) ≤ ((S p).box q).lower j ∧ ((S p).box q).upper j + (pad : ℤ) ≤ room.upper j) ∧
    ∃ H : AuxiliaryBasePrimitiveCover M width limit core,
      0 < H.count ∧ ∀ p j, (width : ℤ) ≤ (H.box p).upper j - (H.box p).lower j := by sorry

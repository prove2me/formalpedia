-- Prove2me | Theorems.hex_04.hex_ca.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_upperCapArrayCollars_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_upperCapArrayCollars_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:22:36.052622+00:00
-- url     : https://prove2.me/theorems/04ca0e39-d34a-5ce8-8a51-c7b736e74d7f
-- title:
--   Positive collars around upper cap array footprints
-- statement:
--   For a four-dimensional two-axis palette and a common period, sufficiently large well-separated upper-cap array footprints admit period-width collars inside the base. The collars have the requested pair separation and shielding of each original footprint. At sufficient cap height they admit the stated guarded primitives, and their annular shells are neutral for the projected period charge.
-- source:
--   Lean project Theorems/RectangleTilingsUpperCapArrayCollars.lean, lines 18–113.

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
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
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
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Treat each held upper-cap array atom as its own literal inner column.
The positive cap collar exports at a fixed transverse clearance, and its
period charge leaves the cap auxiliary ledger unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 8100000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray StationaryColumnCollar
open scoped BigOperators Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_upperCapArrayCollars_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ V ∈ P, ∀ j, (V j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ (base : HalfOpenLatticeBox 3) (scale height W margin pairGap : ℕ) (start space : ℤ)
      (U : ArrayBoundary P movie scale),
    let box (p : ArrayCarrier P) := arrayFootprint movie (U.atom p) scale
    let outer (p : ArrayCarrier P) := ambientColumnCollar base (box p) W
    minimum ≤ scale → minimum ≤ W → minimum ≤ height → pad ≤ W → (M : ℕ) ∣ W → 0 ≤ space →
    space + 2 * radius + (M : ℤ) < (W : ℤ) →
    (∀ p ∈ U.carriers, ∀ j, base.lower j + ((W + max margin pad : ℕ) : ℤ) ≤ (box p).lower j ∧
      (box p).upper j + ((W + max margin pad : ℕ) : ℤ) ≤ base.upper j) →
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (box p).SeparatedBy (box q) ((pairGap + 2 * W : ℕ) : ℤ)) →
    (∀ p ∈ U.carriers, (box p).IsNestedIn (outer p) ∧ (outer p).IsNestedIn base) ∧
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q => (outer p).SeparatedBy (outer q) (pairGap : ℤ)) ∧
    (∀ p ∈ U.carriers, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn base → (∀ j, Q.lower j < Q.upper j) →
      Q.SeparatedBy (outer p) 0 → Q.SeparatedBy (box p) space) ∧
    (∃ S : ∀ p : ↥U.carriers, CapCollarPrimitives P M movie start height radius space (outer p.val) (box p.val),
      ∀ p q, let j := (S p).normal q
        (pad : ℤ) ≤ ((S p).box q).upper j - ((S p).box q).lower j ∧
        base.lower j + (pad : ℤ) ≤ ((S p).box q).lower j ∧ ((S p).box q).upper j + (pad : ℤ) ≤ base.upper j) ∧
    (∀ V : Finset (Site 3), (∀ p ∈ U.carriers, (outer p).finsetCells ⊆ V) →
      finiteRegionCharge (periodPalette M) (V \ U.footprintSupport) =
        finiteRegionCharge (periodPalette M) (V \ U.carriers.biUnion (fun p => (outer p).finsetCells))) := by sorry

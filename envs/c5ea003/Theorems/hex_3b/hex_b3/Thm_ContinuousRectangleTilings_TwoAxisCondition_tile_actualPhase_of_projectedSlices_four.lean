-- Prove2me | Theorems.hex_3b.hex_b3.Thm_ContinuousRectangleTilings_TwoAxisCondition_tile_actualPhase_of_projectedSlices_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.tile_actualPhase_of_projectedSlices_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:51:47.875146+00:00
-- url     : https://prove2.me/theorems/3bb37c55-9a8b-5b36-8ce6-10e13b2dcbc0
-- title:
--   Positive four-dimensional phase fill from projected slices
-- statement:
--   Given the literal phase window, native and foreign regions and terminal ports, assume the recorded disjointness and charge conditions and a positive solver for every neutral projected slice. There is a positive tiling of the whole phase slab outside the native region, raw foreign occupancies and terminal ports.
-- source:
--   Lean project Theorems/RectangleTilingsActualProjectedPhaseAssembly.lean, lines 16–122. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_e2.hex_04.Def_RectangleTilingsActualPhaseStationaryCatalogue
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Assemble a phase from its actual geometric pieces and positive
projected slices. The projected filler may use a different chart in each
normal block. The original physical omissions and lanes are restored. -/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.tile_actualPhase_of_projectedSlices_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (axis : Fin 3) (A : HalfOpenLatticeBox 3) (time : ℤ) (height : ℕ)
    (hHeight : (M : ℕ) ∣ height) (start : ℤ) (n : ℕ)
    (hStart : A.lower axis ≤ start)
    (hFinish : start + ((n * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
    (hOrder : ∀ j, A.lower j ≤ A.upper j)
    {ι ρ κ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
    (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3)
    (physical raw : Finset (Site 3)) (S : Finset κ) (clip : κ → PeriodicMovieClip M movie) :
    let target := movie.succAbove axis
    let ambient := extrudedBox movie time height A
    let base := projectedLatticeBox ambient target
    let finish := start + ((n * (M : ℕ) : ℕ) : ℤ)
    let middle := I.biUnion fun p => (W p).finsetCells
    let wrapper := phaseCapCells A axis start finish ∪ middle
    let padded := J.biUnion fun p => (E p).finsetCells
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ start [ZMOD (M : ℤ)]
    let terminal := group.biUnion (fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells)
    let z (k : ℕ) := start + ((k * (M : ℕ) : ℕ) : ℤ)
    let lateral (B : HalfOpenLatticeBox 3) := (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    let activeW (k : ℕ) := I.filter fun p => (W p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper axis
    let activeE (k : ℕ) := J.filter fun p => (E p).lower axis ≤ z k ∧ z k + (M : ℤ) ≤ (E p).upper axis
    let stationary (k : ℕ) := ((activeW k).biUnion fun p => lateral (W p)) ∪ (activeE k).biUnion (fun p => lateral (E p))
    let activeS (k : ℕ) := group.filter fun p => (clip p).normalStart ≤ z k ∧
      z k < (clip p).normalStart + ((clip p).normalLength : ℤ)
    let ports (k : ℕ) := (activeS k).biUnion fun p => (clip p).crossSection
    (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab axis start finish) ∧
      (W p).lower axis ≡ start [ZMOD (M : ℤ)] ∧ (W p).upper axis ≡ start [ZMOD (M : ℤ)]) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper →
    physical ⊆ A.finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical padded →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max start ((E p).lower axis) ≡ start [ZMOD (M : ℤ)] ∧
      min finish ((E p).upper axis) ≡ start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ axis, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    ((J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells) →
    Disjoint middle padded →
    ((S : Set κ).PairwiseDisjoint fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) →
    finiteRegionCharge P (S.biUnion fun p => extrudedRegion movie (clip p).start (clip p).width (clip p).footprint.finsetCells) = 0 →
    terminal ⊆ extrudedRegion movie time height (A.finsetCells \ (wrapper ∪ padded)) →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
    raw ⊆ padded →
    FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    (∀ k < n,
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target) (base.finsetCells \ (stationary k ∪ ports k)) = 0 →
      FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P target) (base.finsetCells \ (stationary k ∪ ports k))) →
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ terminal) := by sorry

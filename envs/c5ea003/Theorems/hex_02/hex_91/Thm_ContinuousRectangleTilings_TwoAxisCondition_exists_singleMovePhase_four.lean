-- Prove2me | Theorems.hex_02.hex_91.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_singleMovePhase_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_singleMovePhase_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:09:53.002278+00:00
-- url     : https://prove2.me/theorems/02914a4b-ebbc-5fb0-bc15-72989d66493a
-- title:
--   Positive filling for a single move in an aligned phase window
-- statement:
--   Given the specified phase window, stationary projected data, terminal clips, positive shell restorations and local block geometries, the theorem tiles the four-dimensional move region with the actual physical stock, raw stationary rods and both terminal clips removed. The move is a period-aligned translation in the directions transverse to its normal.
-- source:
--   Lean project Theorems/RectangleTilingsSingleMovePhase.lean, lines 35–212. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and positive local geometry (lines 194–204).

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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Lift the fixed-mesh one-channel movement through the actual
normal blocks of a phase. The moving ports retain their full original
support, and the positive shell restores the literal continuing lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_singleMovePhase_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) (rAxis : Fin 3) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
    ∀ bound : ℕ, ∃ gap depth mesh : ℕ, 0 < mesh ∧
    ∀ {r : CollectorPhaseGroup M} {pad : ℕ}
      (hr : r.1 = rAxis) (A : HalfOpenLatticeBox 3) (window : SelectedLiteralPhaseWindow A r pad)
      (time : ℤ) (height : ℕ) (source : PeriodicMovieClip M movie)
      (shift : Site 3) (before after : ℕ)
      {ι ρ : Type} (I : Finset ι) (W : ι → HalfOpenLatticeBox 3)
      (J : Finset ρ) (E : ρ → HalfOpenLatticeBox 3) (physical raw : Finset (Site 3)),
    let target := movie.succAbove r.1
    let base := projectedLatticeBox (extrudedBox movie time height A) target
    let e := phaseMovieFirstEquiv movie r.1
    let L := source.atFace time before
    let R := (source.translateFootprint shift).atFace (time + (height : ℤ) - (after : ℤ)) after
    let clip (p : Bool) := if p then R else L
    let middle := I.biUnion fun p => (W p).finsetCells
    let padded := J.biUnion fun p => (E p).finsetCells
    let wrapper := phaseCapCells A r.1 window.start window.finish ∪ middle
    let z (k : ℕ) := window.start + ((k * (M : ℕ) : ℕ) : ℤ)
    let lateral (B : HalfOpenLatticeBox 3) := (projectedLatticeBox (extrudedBox movie time height B) target).finsetCells
    let activeW (k : ℕ) := I.filter fun p => (W p).lower r.1 ≤ z k ∧ z k + (M : ℤ) ≤ (W p).upper r.1
    let activeE (k : ℕ) := J.filter fun p => (E p).lower r.1 ≤ z k ∧ z k + (M : ℤ) ≤ (E p).upper r.1
    let stationary (k : ℕ) := ((activeW k).biUnion fun p => lateral (W p)) ∪ (activeE k).biUnion (fun p => lateral (E p))
    let active (k : ℕ) := source.normalStart ≤ z k ∧ z k < source.normalStart + (source.normalLength : ℤ)
    let input := (projectedLatticeBox L.box target).reindex e
    let output := (projectedLatticeBox R.box target).reindex e
    (M : ℕ) ∣ height → (∀ j, A.lower j ≤ A.upper j) →
    source.phaseGroup = r → (∀ j, (M : ℤ) ∣ shift j) → shift source.normal = 0 →
    (M : ℕ) ∣ before + after → before + after ≤ height →
    (∀ p : Bool, (clip p).footprint.IsNestedIn A) →
    (∀ p : Bool, (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    (∀ p : Bool, Disjoint (clip p).footprint.finsetCells middle ∧ Disjoint (clip p).footprint.finsetCells padded) →
    (∀ p ∈ I, (W p).IsNestedIn (A.axisSlab r.1 window.start window.finish) ∧
      (W p).lower r.1 ≡ window.start [ZMOD (M : ℤ)] ∧ (W p).upper r.1 ≡ window.start [ZMOD (M : ℤ)]) →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) middle = 0 →
    physical ⊆ wrapper → physical ⊆ A.finsetCells →
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    Disjoint physical padded →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    ((J : Set ρ).PairwiseDisjoint fun p => (E p).finsetCells) → Disjoint middle padded →
    FiniteRegionTiling (ContinuousRectangleTilings.deleteAxisPalette P movie) ((wrapper \ physical) \ padded) →
    raw ⊆ padded → FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    (∀ k < window.n, Nonempty (SingleMoveBlockGeometry minimum bound gap depth mesh time height
      (reindexRegion e (base.finsetCells \ stationary k)) input output (active k))) →
    FiniteRegionTiling P (extrudedRegion movie time height (A.finsetCells \ (physical ∪ raw)) \ (L.movieCells ∪ R.movieCells)) := by sorry

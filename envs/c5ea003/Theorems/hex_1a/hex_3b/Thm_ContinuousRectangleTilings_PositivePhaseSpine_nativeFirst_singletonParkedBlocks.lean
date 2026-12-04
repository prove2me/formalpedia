-- Prove2me | Theorems.hex_1a.hex_3b.Thm_ContinuousRectangleTilings_PositivePhaseSpine_nativeFirst_singletonParkedBlocks
-- name    : ContinuousRectangleTilings.PositivePhaseSpine.nativeFirst_singletonParkedBlocks
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:39:06.577565+00:00
-- url     : https://prove2.me/theorems/1a3b1346-c88f-58dc-9376-136224fcbcc5
-- title:
--   Singleton parked-source blocks from a positive projected spine
-- statement:
--   Given a positive projected spine, separated foreign regions and compatible parked clips, the theorem reads the data in each period block as grouped boundary geometry. Each active clip in the selected phase appears as a singleton group in its projected terminal frame, alongside exactly the native and foreign boxes present in that block.
-- source:
--   Lean project Theorems/RectangleTilingsPositiveSpineSingletonBlocks.lean, lines 18–151. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and positive local assembly (lines 194–204).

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
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_04.hex_e2.Def_RectangleTilingsSingletonParkedCollectorBlocks
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_e2.hex_04.Def_RectangleTilingsActualPhaseStationaryCatalogue
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual singleton collector blocks from a positive normal-first
spine, unchanged parked clips and the actual selected continuing boxes.
All solver-side regularity, paths and projected guards are derived from
literal original-coordinate geometry.
-/

set_option autoImplicit false
set_option maxHeartbeats 14000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings
open scoped Classical

theorem ContinuousRectangleTilings.PositivePhaseSpine.nativeFirst_singletonParkedBlocks
    {Q : Finset (Box 3)} (movie : Fin 4) (axis : Fin 3) (A : HalfOpenLatticeBox 3)
    (lo time : ℤ) (M : ℕ+) (n height minimum oldBound oldClear C mesh fine : ℕ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (hLateral : ∀ j ≠ axis, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j) :
    let hi := lo + ((n * (M : ℕ) : ℕ) : ℤ)
    let eMovie := phaseMovieFirstEquiv movie axis
    let f := phaseLateralEquiv movie axis eMovie (phaseMovieFirstEquiv_spec movie axis)
    let e := phaseNativeFirstEquiv axis f
    let normalized := A.reindex e
    ∀ {ν ε τ : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3) (physical outside : Finset (Site 3))
      (J : Finset ε) (E : ε → HalfOpenLatticeBox 3) (S : Finset τ)
      (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool),
    let native := fun p => (F p).reindex e.symm
    PositivePhaseSpine Q normalized lo hi M fine normalized.lower physical outside F →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      (∀ j ≠ axis, (C : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
      (∀ j ≠ axis, ((E p).lower j = A.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - A.lower j) ∧
        ((E p).upper j = A.upper j ∨ 4 * (C : ℤ) ≤ A.upper j - (E p).upper j)) ∧
      (∀ j ≠ axis, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) →
    ((J : Set ε).Pairwise fun p q => (E p).SeparatedBy (E q) (6 * (C : ℤ) + 1)) →
    (∀ p ∈ J, ∀ q, (E p).SeparatedBy (native q) (3 * (C : ℤ) + 1)) →
    (∀ p ∈ S, (clip p).footprint.IsNestedIn A ∧
      (time ≤ (clip p).start ∧ (clip p).start + ((clip p).width : ℤ) ≤ time + (height : ℤ)) ∧
      (if upper p then (clip p).start + ((clip p).width : ℤ) = time + (height : ℤ) else (clip p).start = time) ∧
      (minimum ≤ (clip p).width ∧ (clip p).width ≤ oldBound) ∧
      (∀ j ≠ (clip p).normal, (minimum : ℤ) ≤ (clip p).footprint.upper j - (clip p).footprint.lower j ∧
        (clip p).footprint.upper j - (clip p).footprint.lower j ≤ (oldBound : ℤ)) ∧
      (∀ j ≠ (clip p).normal, A.lower j + (oldClear : ℤ) ≤ (clip p).footprint.lower j ∧
        (clip p).footprint.upper j + (oldClear : ℤ) ≤ A.upper j)) →
    ((S : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q ∈ J, (clip p).footprint.SeparatedBy (E q)
      (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q, (clip p).footprint.SeparatedBy (native q)
      (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    let target := movie.succAbove axis
    let base := (projectedLatticeBox (extrudedBox movie time height A) target).reindex eMovie
    let projected := fun B => (projectedLatticeBox (extrudedBox movie time height B) target).reindex eMovie
    let packet := fun p => (projectedLatticeBox (clip p).box (clip p).axis).reindex eMovie
    let group := S.filter fun p => (clip p).axis = target ∧ (clip p).normalStart ≡ lo [ZMOD (M : ℤ)]
    ∀ k < n,
    let z := lo + ((k * (M : ℕ) : ℕ) : ℤ)
    let activeW := Finset.univ.filter fun p => (native p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (native p).upper axis
    let activeE := J.filter fun p => (E p).lower axis ≤ z ∧ z + (M : ℤ) ≤ (E p).upper axis
    let activeS := group.filter fun p => (clip p).normalStart ≤ z ∧ z < (clip p).normalStart + ((clip p).normalLength : ℤ)
    ActualBoundaryGroupedGeometry minimum 1 oldBound oldClear C mesh (oldBound + 2 * oldClear)
      base activeW activeE activeS (fun p => projected (native p)) (fun p => projected (E p))
      (fun p => activeS.filter fun q => q = p) packet (fun p => parkedTerminalFrame oldClear (packet p)) upper := by sorry

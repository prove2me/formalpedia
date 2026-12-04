-- Prove2me | Theorems.hex_6a.hex_c3.Thm_ContinuousRectangleTilings_PositivePhaseSpine_nativeFirst_singletonPlan
-- name    : ContinuousRectangleTilings.PositivePhaseSpine.nativeFirst_singletonPlan
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:55:22.059574+00:00
-- url     : https://prove2.me/theorems/6ac3a4e9-afb7-58c6-abcc-fc3cf806e727
-- title:
--   Singleton parking plan from an actual native-first spine
-- statement:
--   A positive native-first phase spine with the exact stationary and terminal clip geometry yields a singleton parked phase plan in the original coordinate order. It also supplies a positive projected cover of the cap and native wrapper outside the physical and padded stationary regions.
-- source:
--   Lean project Theorems/RectangleTilingsPositiveSpineSingletonPlan.lean, lines 19–135. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_5b.hex_b3.Def_RectangleTilingsSingletonParkedPhaseSolver
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_e2.hex_04.Def_RectangleTilingsActualPhaseStationaryCatalogue
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_23.hex_f4.Def_RectangleTilingsNativePhaseSliceReadback
import Definitions.hex_22.hex_91.Def_RectangleTilingsConstructedUnaryParkingSlot
import Definitions.hex_75.hex_69.Def_RectangleTilingsPositiveSelectedMixedSpine
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_1a.hex_bd.Def_RectangleTilingsProjectedGroupedSourceGuards
import Definitions.hex_b6.hex_cd.Def_RectangleTilingsPhaseMovieFirstProjection
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
import Definitions.hex_04.hex_e2.Def_RectangleTilingsSingletonParkedCollectorBlocks
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_78.hex_21.Def_RectangleTilingsPhaseTerminalNormalMargins
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_ad.hex_2d.Def_RectangleTilingsLiteralGroupedPhaseSolver
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Assemble the actual singleton parked collector plan from a positive
normalized spine.  Native topology, regular grids, original physical
ownership and the positive native cap-and-middle complement are all
read from that same spine; no projected filler is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 16000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings
open scoped Classical

theorem ContinuousRectangleTilings.PositivePhaseSpine.nativeFirst_singletonPlan
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (A : HalfOpenLatticeBox 3) (r : CollectorPhaseGroup M) (pad : ℕ)
    (window : SelectedLiteralPhaseWindow A r pad) (time : ℤ)
    (height minimum nativeCount carrierCount oldBound oldClear C mesh fine : ℕ)
    (hC : 0 < C) (hFine : 0 < fine) (hDiv : C ∣ fine)
    (hTime : ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ height)
    (hLateral : ∀ j ≠ r.1, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ A.upper j - A.lower j)
    (hA : ∀ j, A.lower j ≤ A.upper j) :
    let eMovie := phaseMovieFirstEquiv movie r.1
    let f := phaseLateralEquiv movie r.1 eMovie (phaseMovieFirstEquiv_spec movie r.1)
    let e := phaseNativeFirstEquiv r.1 f
    let normalized := A.reindex e
    ∀ {ν ε τ : Type} [Fintype ν] (F : ν → HalfOpenLatticeBox 3)
      (physical raw : Finset (Site 3)) (J : Finset ε) (E : ε → HalfOpenLatticeBox 3)
      (S : Finset τ) (clip : τ → PeriodicMovieClip M movie) (upper : τ → Bool),
    let native := fun p => (F p).reindex e.symm
    let padded := J.biUnion fun p => (E p).finsetCells
    PositivePhaseSpine (reindexPalette e (deleteAxisPalette P movie)) normalized
      window.start window.finish M fine normalized.lower (reindexRegion e physical) (reindexRegion e padded) F →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      max window.start ((E p).lower r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      min window.finish ((E p).upper r.1) ≡ window.start [ZMOD (M : ℤ)] ∧
      ∃ j ≠ r.1, (M : ℤ) ∣ (E p).upper j - (E p).lower j) →
    (∀ p ∈ J, (E p).IsNestedIn A ∧
      (∀ j ≠ r.1, (C : ℤ) ≤ (E p).upper j - (E p).lower j) ∧
      (∀ j ≠ r.1, ((E p).lower j = A.lower j ∨ 4 * (C : ℤ) ≤ (E p).lower j - A.lower j) ∧
        ((E p).upper j = A.upper j ∨ 4 * (C : ℤ) ≤ A.upper j - (E p).upper j)) ∧
      (∀ j ≠ r.1, A.lower j < (E p).lower j ∨ (E p).upper j < A.upper j)) →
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
    (∀ p ∈ S, (clip p).NormalWallMargins (extrudedBox movie time height A) (pad + (M : ℕ))) →
    ((S : Set τ).Pairwise fun p q => upper p = upper q →
      (clip p).footprint.SeparatedBy (clip q).footprint
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q ∈ J, (clip p).footprint.SeparatedBy (E q)
      (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    (∀ p ∈ S, ∀ q, (clip p).footprint.SeparatedBy (native q)
      (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    finiteRegionCharge (deleteAxisPalette P movie) (A.finsetCells \ physical) = 0 →
    (∀ p ∈ J, Disjoint physical (E p).finsetCells) → raw ⊆ padded →
    FiniteRegionTiling P (extrudedRegion movie time height (padded \ raw)) →
    Fintype.card ν ≤ nativeCount → J.card + S.card ≤ carrierCount →
    SingletonParkedPhasePlan P M movie r.1 A time height window.start window.n
      Finset.univ native J E physical raw S clip upper minimum nativeCount carrierCount oldBound oldClear C mesh ∧
    FiniteRegionTiling (deleteAxisPalette P movie)
      (((phaseCapCells A r.1 window.start window.finish ∪
        Finset.univ.biUnion (fun p => (native p).finsetCells)) \ physical) \ padded) := by sorry

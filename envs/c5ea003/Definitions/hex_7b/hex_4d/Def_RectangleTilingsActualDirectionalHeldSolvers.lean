-- Prove2me | Definitions.hex_7b.hex_4d.Def_RectangleTilingsActualDirectionalHeldSolvers
-- name    : RectangleTilingsActualDirectionalHeldSolvers
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:27:03.060409+00:00
-- url     : https://prove2.me/theorems/7b4dfe84-e2d0-5163-9c90-d83f2d310535
-- title:
--   RectangleTilingsActualDirectionalHeldSolvers

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_da.hex_21.Def_RectangleTilingsRestrictedHeldRoomAtlas
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_93.hex_e8.Def_RectangleTilingsActualMachineRoomBankScalars
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_fb.hex_1f.Def_RectangleTilingsCausalHoldingRoomCatalogue

/-! Choose the actual held-room compilers and read their gap and depth
requirements at the exact carrier counts used by the shared movie. -/

set_option autoImplicit false
set_option maxHeartbeats 19500000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray LiteralCohortTags
open scoped Classical

def ActualOrdinaryHeldAtlasAt (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (scale bound neededGap depth : ℕ) : Prop :=
  ∀ {events : ℕ} (B : HalfOpenLatticeBox 3)
    (compartments : MovieEndpointTag M events → HalfOpenLatticeBox 3)
    (mesh fat actualGap : ℕ) (held : ArrayBoundary P movie scale)
    (H : CausalHoldingRoomCatalogue compartments mesh actualGap held)
    (long : H.Slot → Fin 3),
    0 < mesh → fat ≤ mesh → (M : ℕ) ∣ mesh → neededGap ≤ actualGap → depth ≤ mesh →
    (∀ p, (H.template p).carriers.card ≤ bound) →
    (∀ tag j, B.lower j + (max fat 1 : ℕ) ≤ (compartments tag).lower j ∧
      (compartments tag).upper j + (max fat 1 : ℕ) ≤ B.upper j) →
    ∃ atlas : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B 0 mesh fat (mesh + 2)
      (fun p => (held.restrictKeys (H.template p).carriers).footprintSupport) long,
      atlas.box = H.room ∧
      Finset.univ.biUnion (fun p => (held.restrictKeys (H.template p).carriers).footprintSupport) = held.footprintSupport

def ActualCapHeldAtlasAt (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (scale capGap depth : ℕ) : Prop :=
  ∀ {ι : Type} {B : HalfOpenLatticeBox 3} {events : ℕ}
    {I : Finset ι} {obs : ι → HalfOpenLatticeBox 3} {side width depth' margin outerMargin guard : ℕ}
    (G : SharedMovieEndpointGrid M events B I obs side width depth' margin outerMargin guard)
    (tag : MovieEndpointTag M events) (U : ArrayBoundary P movie scale) (mesh : ℕ+) (fat : ℕ),
    let extra := max capGap (mesh : ℕ)
    let grow := extra + (mesh : ℕ)
    let short := scale * (M : ℕ) + 2 * grow
    let actual (p : ↥U.carriers) := (arrayFootprint movie (U.atom p.val) scale).finsetCells
    (M : ℕ) ∣ (mesh : ℕ) → fat ≤ (mesh : ℕ) → depth ≤ (mesh : ℕ) → grow ≤ margin → max fat 1 ≤ outerMargin →
    (∀ p ∈ U.carriers, (arrayFootprint movie (U.atom p) scale).IsNestedIn (G.room tag)) →
    ((U.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (U.atom p) scale).SeparatedBy (arrayFootprint movie (U.atom q) scale)
        ((2 * grow + 1 : ℕ) : ℤ)) →
    ∃ T : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B 0 mesh fat (short + 2) actual (fun _ => 0),
      Finset.univ.biUnion actual = U.footprintSupport ∧
      (∀ p, (T.box p).IsNestedIn G.machine) ∧
      (∀ p t, t ≠ tag → ∀ δ : ℕ, δ + grow ≤ margin → (G.room t).SeparatedBy (T.box p) (δ : ℤ)) ∧
      (∀ p (R : HalfOpenLatticeBox 3) (δ : ℕ),
        R.SeparatedBy (arrayFootprint movie (U.atom p.val) scale) ((δ + grow : ℕ) : ℤ) →
        R.SeparatedBy (T.box p) (δ : ℤ))

structure ActualDirectionalHeldSolvers (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4) (scale : ℕ) where
  ordinaryGap : ℕ → ℕ
  ordinaryDepth : ℕ → ℕ
  capGap : ℕ
  capDepth : ℕ
  ordinary : ∀ bound, ActualOrdinaryHeldAtlasAt P M movie scale bound (ordinaryGap bound) (ordinaryDepth bound)
  cap : ActualCapHeldAtlasAt P M movie scale capGap capDepth

def ActualDirectionalHeldSolvers.requests {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4} {scale : ℕ}
    (H : ActualDirectionalHeldSolvers P M movie scale) : ActualDirectionalPlanRequests where
  bankMesh := 1
  work := fun _ => 0
  work_mono := fun _ _ _ => le_rfl
  room := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  basePadding := 0
  sourceSpace := 0
  topGap := 0
  runGuard := 0
  runBuffer := 0
  ordinaryHeldGap := H.ordinaryGap
  ordinaryHeldDepth := H.ordinaryDepth
  capAtlasGap := H.capGap
  capAtlasDepth := H.capDepth
  extraStationary := 0
  extraCapNative := 0
  stationaryWidth := 0
  stationaryMinimum := 0
  stationaryGuard := 0
  far := 0



end ContinuousRectangleTilings



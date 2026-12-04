-- Prove2me | Theorems.hex_70.hex_e6.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_actualCapHeldAtlas_four
-- name    : ContinuousRectangleTilings.LiteralCohortTags.exists_actualCapHeldAtlas_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:23:02.336516+00:00
-- url     : https://prove2.me/theorems/70e651ce-70dd-54b5-9855-73c8bdabff20
-- title:
--   A stationary atlas for the actual held cap array
-- statement:
--   Enclose each held cap carrier separately inside the machine. Under the cap room, mesh and carrier-separation bounds, the enclosed array footprints have a stationary atlas with an exact union and positive complements. Clearance from other rooms and boxes loses at most the stated enclosure growth.
-- source:
--   Lean project Theorems/RectangleTilingsActualCapHeldAtlas.lean, lines 18–126. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_da.hex_21.Def_RectangleTilingsRestrictedHeldRoomAtlas
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Each actual cap array has a bounded positive grid enclosure. The cap
outlets can pass through their shared compartment while clearing every
array enclosure used by the attached ordinary birth. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray
open scoped Classical

theorem ContinuousRectangleTilings.LiteralCohortTags.exists_actualCapHeldAtlas_four {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ scale ≥ minimum,
    ∃ capGap depth : ℕ,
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
        R.SeparatedBy (T.box p) (δ : ℤ)) := by sorry

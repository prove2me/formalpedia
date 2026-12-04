-- Prove2me | Theorems.hex_20.hex_83.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_mixedCapCollars_of_footprints_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_mixedCapCollars_of_footprints_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:03:59.689487+00:00
-- url     : https://prove2.me/theorems/2083e6f6-0bf5-5443-9939-bb823432a593
-- title:
--   Mixed cap collars from scheduled footprints
-- statement:
--   The actual upper or lower cap inventory has mixed collars around its regular projections and scheduled run reserves. Their stock has zero residual projected charge, the total number of owner keys is at most the original hole count, and a scheduled run reserve has no collar ports.
-- source:
--   Lean project Theorems/RectangleTilingsScheduledMixedCapCollars.lean, lines 13–185. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Logic.Equiv.Fin.Basic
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
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Build mixed cap collars directly from the scheduled physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 5100000

noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_mixedCapCollars_of_footprints_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (radius : ℤ) (hRadius : 0 ≤ radius) (pad : ℕ) :
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ {ι β : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
      (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
      (band : β → EventInterval) (g0 B0 G bottom top expansion : ℕ)
      (pack : ∀ p : PhysicalRunIndex I kind,
        ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (band (assign p))),
    minimum ≤ g0 →
    (∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p)) →
    ((I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ)) →
    finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0 →
    ∀ (upper : Bool) (height W coarse : ℕ) (space : ℤ) (z : ℤ),
    minimum ≤ height → height < g0 → max minimum (max pad coarse) ≤ W → (M : ℕ) ∣ W → 0 ≤ space →
    space + 2 * radius + (M : ℤ) < (W : ℤ) →
    A.lower movie ≤ z ∧ z < A.upper movie →
    (if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
      else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ)) →
    (6 * coarse + 1) + 2 * (W + 4 * coarse) + 2 * expansion ≤ G →
    W + 4 * coarse + expansion ≤ G →
    W + max (4 * coarse) pad ≤ G →
    (∀ j ≠ movie, ((max B0 expansion + 2 * (W + 4 * coarse) + 1 : ℕ) : ℤ) ≤ A.upper j - A.lower j) →
    let start := if upper then A.upper movie - (height : ℤ) else A.lower movie
    let J := physicalCapInventory I A B movie upper
    let regular := J.filter (fun p => (kind p).isBaseRun = false)
    let runs := J.filter (fun p => (kind p).isBaseRun = true)
    let base := projectedLatticeBox A movie
    ∃ Q : ι → HalfOpenLatticeBox 3,
      (∀ p ∈ regular, Q p = projectedLatticeBox (B p) movie) ∧
      (∀ p (hp : p ∈ runs), let hi := Finset.mem_filter.mp hp
        let r : PhysicalRunIndex I kind := ⟨p, ((mem_physicalCapInventory I A B movie upper p).mp hi.1).1, hi.2⟩
        Q p = projectedLatticeBox (pack r).reserve movie) ∧
      (regular.disjSum runs).card ≤ I.card ∧
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P movie)
        (base.finsetCells \ (regular.disjSum runs).biUnion (fun p => ((Sum.elim Q Q) p).finsetCells)) = 0 ∧
      ∃ C : MixedCapCollars P M movie base (regular.disjSum runs) (Sum.elim Q Q)
        start height pad coarse radius space,
        (∀ p ∈ regular.disjSum runs, ∀ j,
          (projectedLatticeBox (B ((Sum.elim id id) p)) movie).lower j - (C.outer p).lower j ≤
            ((W + 4 * coarse + expansion : ℕ) : ℤ) ∧
          (C.outer p).upper j - (projectedLatticeBox (B ((Sum.elim id id) p)) movie).upper j ≤
            ((W + 4 * coarse + expansion : ℕ) : ℤ)) ∧
        ∀ p (hp : p ∈ runs), (C.collars ⟨.inr p, Finset.inr_mem_disjSum.mpr hp⟩).count = 0 := by sorry

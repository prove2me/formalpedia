-- Prove2me | Theorems.hex_4f.hex_d8.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_capReservations_forAttachedEvent_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_capReservations_forAttachedEvent_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:19:10.394465+00:00
-- url     : https://prove2.me/theorems/4fd86730-908e-581d-9bf5-b1fe6af8955b
-- title:
--   Upper cap reservations for the first attached event
-- statement:
--   Given a shared endpoint grid and compatible native upper collars, the theorem augments the cap registry with the three assigned bank boxes and one envelope per period residue of the attached event. These reservations have no physical cells or emitting outlets. The literal original collar boxes and their source counts are retained, and the selected cap room avoids every reservation.
-- source:
--   Lean project Theorems/RectangleTilingsAttachedCapReservedChart.lean, lines 17–165. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and protected routing geometry (lines 194–204).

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
import Definitions.hex_62.hex_c7.Def_RectangleTilingsPreselectedTransverseLanes
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_4f.hex_4a.Def_RectangleTilingsAttachedCapRoomReservations
import Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Protect the actual macro parking compartments and every possible
residue room of the attached event with the same positive zero-outlet
cap chart. All original physical cells are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 8500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_capReservations_forAttachedEvent_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ,
    ∀ {ι κ θ : Type} {movie : Fin 4} {base : HalfOpenLatticeBox 3}
      {I : Finset ι} {F : ι → HalfOpenLatticeBox 3} {start : ℤ} {height pad coarse : ℕ}
      {radius space : ℤ} (X : MixedCapCollars P M movie base I F start height pad coarse radius space)
      {mesh : ℕ+} {phase : Site 3} {bankOwners : Finset κ} {bankObstacle : κ → HalfOpenLatticeBox 3}
      {bankSide bankGap bankMargin : ℕ}
      (L : PreselectedTransverseLanes mesh phase base (Finset.univ : Finset Unit)
        bankOwners bankObstacle bankSide bankGap bankMargin)
      {events side width depth margin outerMargin guard : ℕ} {J : Finset θ} {O : θ → HalfOpenLatticeBox 3}
      (G : SharedMovieEndpointGrid M events base J O side width depth margin outerMargin guard)
      (event : Fin events) (reverse : Bool) (padding : ℕ) (tag : MovieEndpointTag M events),
    let bank := (Finset.univ : Finset (Unit × Fin 3))
    let added := bank.disjSum (Finset.univ : Finset (Fin (M : ℕ)))
    let E := Sum.elim L.box (G.eventRoomEnvelope event reverse padding)
    let large := max cutoff (max pad coarse)
    cutoff ≤ height → 0 ≤ space → 0 < coarse →
    6 * coarse + 1 + 2 * padding ≤ margin → 4 * coarse ≤ outerMargin →
    large ≤ side + 2 * padding → 2 * space ≤ ((side + 2 * padding : ℕ) : ℤ) →
    (M : ℕ) ∣ side → (M : ℕ) ∣ padding →
    large ≤ bankSide → 2 * space ≤ (bankSide : ℤ) → (M : ℕ) ∣ bankSide →
    (∀ j, (large : ℤ) ≤ base.upper j - base.lower j ∧ 2 * space ≤ base.upper j - base.lower j) →
    0 < bankMargin → 4 * coarse ≤ bankMargin → 6 * coarse + 1 ≤ bankGap →
    (∀ p ∈ I, G.machine.SeparatedBy (X.outer p) (6 * (coarse : ℤ) + 1)) →
    (∀ q : Unit × Fin 3, G.machine.SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    (∀ p ∈ I, ∀ q : Unit × Fin 3, (X.outer p).SeparatedBy (L.box q) (6 * (coarse : ℤ) + 1)) →
    tag.1 ≠ some event →
    ∃ blank : (Unit × Fin 3) ⊕ Fin (M : ℕ) → HalfOpenLatticeBox 3,
    ∃ C : MixedCapCollars P M movie base (I.disjSum added) (Sum.elim F blank) start height pad coarse radius space,
      added.card = 3 + (M : ℕ) ∧
      (I.disjSum added).biUnion (fun p => ((Sum.elim F blank) p).finsetCells) = I.biUnion (fun p => (F p).finsetCells) ∧
      (∀ p, C.outer (.inl p) = X.outer p) ∧
      (∀ q, C.outer (.inr q) = E q) ∧
      (∀ (q : ↥added), (C.collars ⟨.inr q.val, Finset.inr_mem_disjSum.mpr q.property⟩).count = 0) ∧
      (∀ p : ↥I, (C.collars ⟨.inl p.val, Finset.inl_mem_disjSum.mpr p.property⟩).count = (X.collars p).count) ∧
      (∀ p ∈ I.disjSum added, (G.room tag).SeparatedBy (C.outer p) (6 * (coarse : ℤ) + 1)) := by sorry

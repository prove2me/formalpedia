-- Prove2me | solution 1 for ContinuousRectangleTilings.actual_singletonParkedBlockGeometry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:07:55.159835+00:00
-- url     : https://prove2.me/submissions/b0fd842d-6e85-4d85-af3b-021b95e78023

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_04.hex_e2.Def_RectangleTilingsSingletonParkedCollectorBlocks
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8f.hex_f5.Def_RectangleTilingsActualGroupedBlockData
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Once the actual sources have been parked at the required spacing,
each old terminal has its own frame. Enlarge just its lateral footprint
by the early local clearance and keep the original terminal unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior
open scoped Classical



theorem actual_singletonParkedBlockGeometry_p2mProof_4b57d7e225af {ν ε τ : Type}
    (minimum oldBound oldClear C mesh : ℕ)
    (B : HalfOpenLatticeBox 3) (N : Finset ν) (F : Finset ε) (T : Finset τ)
    (W : ν → HalfOpenLatticeBox 3) (foreign : ε → HalfOpenLatticeBox 3)
    (old : τ → HalfOpenLatticeBox 3) (upper : τ → Bool) :
    let members := fun p => T.filter fun q => q = p
    let frame := fun p => parkedTerminalFrame oldClear (old p)
    (∀ j : Fin 2, ((5 * mesh + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ) →
    ((2 * mesh + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0 →
    (∀ v ∈ N, HasRegularEndpoints B C (W v)) →
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((N.biUnion fun v => (W v).finsetCells) : Set (Site 3))) →
    (B.finsetCells \ N.biUnion (fun v => (W v).finsetCells)).Nonempty →
    (∀ p ∈ F, (foreign p).IsNestedIn B ∧ NonspanningTwo B (foreign p) ∧
      (∀ j, (C : ℤ) ≤ (foreign p).upper j - (foreign p).lower j) ∧
      (∀ j, ((foreign p).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (foreign p).lower j - B.lower j) ∧
        ((foreign p).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (foreign p).upper j))) →
    ((F : Set ε).Pairwise fun p q => (foreign p).SeparatedBy (foreign q) (6 * (C : ℤ) + 1)) →
    (∀ p ∈ F, ∀ v ∈ N, (foreign p).SeparatedBy (W v) (3 * (C : ℤ) + 1)) →
    (∀ p ∈ T, (old p).IsNestedIn B ∧
      (if upper p then (old p).upper 0 = B.upper 0 else (old p).lower 0 = B.lower 0) ∧
      (∀ j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) ∧
      (∀ j : Fin 2, B.lower j.succ + (oldClear : ℤ) ≤ (old p).lower j.succ ∧
        (old p).upper j.succ + (oldClear : ℤ) ≤ B.upper j.succ)) →
    ((T : Set τ).Pairwise fun p q => upper p = upper q →
      (tailLatticeBox (old p)).SeparatedBy (tailLatticeBox (old q))
        (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ) + (oldClear : ℤ))) →
    (∀ p ∈ T, ∀ q ∈ F, (tailLatticeBox (old p)).SeparatedBy (tailLatticeBox (foreign q))
      (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    (∀ p ∈ T, ∀ q ∈ N, (tailLatticeBox (old p)).SeparatedBy (tailLatticeBox (W q))
      (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1 + (oldClear : ℤ))) →
    ActualBoundaryGroupedGeometry minimum 1 oldBound oldClear C mesh (oldBound + 2 * oldClear)
      B N F T W foreign members old frame upper := by
  intro members frame hLat hMovie hReg hConn hNe hFor hForPair hForW hOld hOldPair hOldFor hOldW
  have hExpand (p : τ) (j : Fin 2) :
      (tailLatticeBox (old p)).lower j - (frame p).lower j ≤ (oldClear : ℤ) ∧
      (frame p).upper j - (tailLatticeBox (old p)).upper j ≤ (oldClear : ℤ) := by
    change (old p).lower j.succ - ((old p).lower j.succ - (oldClear : ℤ)) ≤ (oldClear : ℤ) ∧
      (old p).upper j.succ + (oldClear : ℤ) - (old p).upper j.succ ≤ (oldClear : ℤ)
    omega
  have hMember (g p : τ) (hp : p ∈ members g) : p = g := (Finset.mem_filter.mp hp).2
  refine {
    lateral := hLat
    movie := hMovie
    regular := hReg
    connected := hConn
    nonempty := hNe
    foreign_nested := fun p hp => (hFor p hp).1
    foreign_inner := fun p hp => (hFor p hp).2.2.1
    foreign_nonspanning := fun p hp => (hFor p hp).2.1
    foreign_lower := fun p hp j => ((hFor p hp).2.2.2 j).1
    foreign_upper := fun p hp j => ((hFor p hp).2.2.2 j).2
    foreign_pair := hForPair
    foreign_avoid := hForW
    frame_nested := ?_
    frame_width := ?_
    frame_pair := ?_
    frame_foreign := ?_
    frame_network := ?_
    old_count := ?_
    old_nested := ?_
    old_face := ?_
    old_width := ?_
    old_lateral := ?_
    old_pair := ?_ }
  · intro p hp j
    have hl := (hOld p hp).2.2.2 j
    have hN := (hOld p hp).1 j.succ
    have hNonneg : (0 : ℤ) ≤ oldClear := Int.natCast_nonneg _
    change B.lower j.succ ≤ (old p).lower j.succ - (oldClear : ℤ) ∧
      (old p).lower j.succ - (oldClear : ℤ) ≤ (old p).upper j.succ + (oldClear : ℤ) ∧
      (old p).upper j.succ + (oldClear : ℤ) ≤ B.upper j.succ
    omega
  · intro p hp j
    have h := ((hOld p hp).2.2.1 j.succ).2
    change (old p).upper j.succ + (oldClear : ℤ) - ((old p).lower j.succ - (oldClear : ℤ)) ≤
      ((oldBound + 2 * oldClear : ℕ) : ℤ)
    push_cast
    omega
  · intro p hp q hq hne hSame
    exact HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (hOldPair hp hq hne hSame) (hExpand p) (hExpand q)
  · intro p hp q hq
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetC := 0) _ (hExpand p)
      (fun _ => ⟨sub_self _ |>.le, sub_self _ |>.le⟩)
    simpa only [add_zero] using hOldFor p hp q hq
  · intro p hp q hq
    apply HalfOpenLatticeBox.SeparatedBy.of_bounded_expansions (budgetC := 0) _ (hExpand p)
      (fun _ => ⟨sub_self _ |>.le, sub_self _ |>.le⟩)
    simpa only [add_zero] using hOldW p hp q hq
  · intro g _
    exact Finset.card_le_one.mpr (fun p hp q hq => (hMember g p hp).trans (hMember g q hq).symm)
  · intro g hg p hp
    rw [hMember g p hp]
    exact (hOld g hg).1
  · intro g hg p hp
    rw [hMember g p hp]
    exact (hOld g hg).2.1
  · intro g hg p hp j
    rw [hMember g p hp]
    exact (hOld g hg).2.2.1 j
  · intro g _ p hp j
    rw [hMember g p hp]
    change (oldClear : ℤ) ≤ (old g).lower j.succ - ((old g).lower j.succ - (oldClear : ℤ)) ∧
      (oldClear : ℤ) ≤ (old g).upper j.succ + (oldClear : ℤ) - (old g).upper j.succ
    omega
  · intro g _ p hp q hq hne
    exact (hne ((hMember g p hp).trans (hMember g q hq).symm)).elim

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.actual_singletonParkedBlockGeometry_p2mProof_4b57d7e225af := @ContinuousRectangleTilings.actual_singletonParkedBlockGeometry_p2mProof_4b57d7e225af

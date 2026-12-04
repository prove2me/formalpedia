-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positiveSingleMoveChart_three
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:18:52.049115+00:00
-- url     : https://prove2.me/submissions/72d94a52-8a70-4d8c-b9b5-bae0b461ea38

import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Init
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_a9.hex_8d.Def_RectangleTilingsIncidenceRouting
import Definitions.hex_c1.hex_fd.Def_RectangleTilingsLocallyBoundedRoutedChart
import Definitions.hex_4a.hex_53.Def_RectangleTilingsSingleMoveChargeReadback
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Theorems.hex_ed.hex_3c.Thm_ContinuousRectangleTilings_oneChargeChart_residual_balance
import Theorems.hex_a5.hex_c7.Thm_ContinuousRectangleTilings_route_one_charge_on_simple_path
import Theorems.hex_7d.hex_b2.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveRoutedChart_of_localDegree_three

/-! Fill an arbitrarily large rectangular chart with two opposite
terminal charges. All geometric requirements are fixed by the local
hole catalogue and the charge on a single path. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_positiveOneChargeChart_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum a : ℕ,
    0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
    ∀ oldCount oldBound : ℕ, ∀ charges : Finset (RectangleChargeRing P),
    ∃ K gap room : ℕ, 0 < room ∧
    ∀ {V ι : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
      (old : V → Finset ι) (H : V → ι → HalfOpenLatticeBox 3)
      (G : SimpleGraph V) (start finish : V) (q : RectangleChargeRing P),
    G.Reachable start finish → q ∈ charges →
    (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
    (∀ v j, (room : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
    (∀ v, (old v).card ≤ oldCount) →
    (∀ v p, p ∈ old v → (H v p).IsNestedIn (cell v)) →
    (∀ v p, p ∈ old v → ∀ j, (minimum : ℤ) ≤ (H v p).upper j - (H v p).lower j ∧
      (H v p).upper j - (H v p).lower j ≤ (oldBound : ℤ)) →
    (∀ v p, p ∈ old v → ∀ j,
      ((H v p).lower j = (cell v).lower j ∨ (gap : ℤ) ≤ (H v p).lower j - (cell v).lower j) ∧
      ((H v p).upper j = (cell v).upper j ∨ (gap : ℤ) ≤ (cell v).upper j - (H v p).upper j)) →
    (∀ v, (old v : Set ι).Pairwise fun p q => (H v p).SeparatedBy (H v q) (gap : ℤ)) →
    (∀ v, finiteRegionCharge P ((cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells)) =
      (if v = finish then q else 0) - (if v = start then q else 0)) →
    ∀ frame : ∀ u v, u < v → G.Adj u v → OrientedFatFaceFrame cell (a * M + gap) u v,
    (∀ u v hu ha j, j ≠ (frame u v hu ha).frame.axis →
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        (frame u v hu ha).frame.box.upper j - (frame u v hu ha).frame.box.lower j) →
    (∀ u v hu ha, Disjoint (frame u v hu ha).frame.box.finsetCells
      ((old u).biUnion (fun p => (H u p).finsetCells) ∪
        (old v).biUnion (fun p => (H v p).finsetCells))) →
    FiniteRegionTiling P (Finset.univ.biUnion (fun v =>
      (cell v).finsetCells \ (old v).biUnion (fun p => (H v p).finsetCells))) := by
  classical
  obtain ⟨D, hD, chooseRoom⟩ := hP.exists_positiveRoutedChart_of_localDegree_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, a, hMin, hMinA, haM, chooseRoom⟩ := chooseRoom M hM hDM
  refine ⟨minimum, a, hMin, hMinA, haM, fun oldCount oldBound charges => ?_⟩
  let Q := charges ∪ charges.image Neg.neg
  obtain ⟨K, gap, room, hRoom, fill⟩ := chooseRoom 2 oldCount oldBound Q
  refine ⟨K, gap, room, hRoom, ?_⟩
  intro V ι _ _ cell old H G start finish q hReach hq hDis hWide hCount hNest
    hThickness hBoundary hOldSep hBalance frame hSlot hClear
  obtain ⟨f, hSupport, hValues, hDegree, hDiv⟩ := route_one_charge_on_simple_path G start finish hReach q
  have hAlphabet (e : V × V) (he : f e.1 e.2 ≠ 0) : f e.1 e.2 ∈ Q := by
    rcases hValues e.1 e.2 he with h | h
    · exact h.symm ▸ Finset.mem_union_left _ hq
    · exact h.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem Neg.neg hq)
  let F (e : V × V) (h : f e.1 e.2 ≠ 0) :=
    frame e.1 e.2 (hSupport e.1 e.2 h).1 (hSupport e.1 e.2 h).2
  exact fill cell old H f hDis hWide hCount hNest hThickness hBoundary hOldSep
    (fun u v h => (hSupport u v h).1) hAlphabet hDegree (fun v => (hDiv v).trans (hBalance v).symm)
    F (fun e h j hj => hSlot e.1 e.2 (hSupport e.1 e.2 h).1 (hSupport e.1 e.2 h).2 j hj)
    (fun e h => hClear e.1 e.2 (hSupport e.1 e.2 h).1 (hSupport e.1 e.2 h).2)

end ContinuousRectangleTilings

end

/-! Positively fill a fixed-mesh periodic chart with the two actual
endpoints of one channel move. The room requirements depend on the
size of a terminal and its charge catalogue, independently of the
number of stationary rods and the length of the route. -/

set_option autoImplicit false
set_option maxHeartbeats 7500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem TwoAxisCondition.exists_positiveSingleMoveChart_three_p2mProof_99bd5b5e42d6 {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    D ≤ (M : ℕ) → ∃ minimum a : ℕ,
    0 < minimum ∧ minimum ≤ a ∧ Nat.ModEq (M : ℕ) a 1 ∧
    ∀ oldBound : ℕ, ∃ K gap room : ℕ, 0 < room ∧
    ∀ {V : Type} [Fintype V] [LinearOrder V] (cell : V → HalfOpenLatticeBox 3)
      (G : SimpleGraph V) (start finish : V) (movie : Fin 3)
      (input output : HalfOpenLatticeBox 3) (active : Prop),
    let old := fun v => (Finset.univ : Finset Bool).filter fun b =>
      active ∧ v = (if b then finish else start)
    let H := fun b : Bool => if b then output else input
    let both := if active then input.finsetCells ∪ output.finsetCells else ∅
    G.Reachable start finish →
    (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
    (∀ v, (M : ℤ) ∣ (cell v).upper movie - (cell v).lower movie) →
    (∀ v j, (room : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
    (active → finiteRegionCharge Q input.finsetCells + finiteRegionCharge Q output.finsetCells = 0) →
    (input.SeparatedBy output (gap : ℤ)) →
    (∀ b : Bool, active →
      let B := cell (if b then finish else start)
      (H b).IsNestedIn B ∧
      (∀ j, (minimum : ℤ) ≤ (H b).upper j - (H b).lower j ∧
        (H b).upper j - (H b).lower j ≤ (oldBound : ℤ)) ∧
      (∀ j, ((H b).lower j = B.lower j ∨ (gap : ℤ) ≤ (H b).lower j - B.lower j) ∧
        ((H b).upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - (H b).upper j))) →
    ∀ frame : ∀ u v, u < v → G.Adj u v → OrientedFatFaceFrame cell (a * M + gap) u v,
    (∀ u v hu ha j, j ≠ (frame u v hu ha).frame.axis →
      2 * (gap : ℤ) + ((K * (a * M + M + gap) : ℕ) : ℤ) ≤
        (frame u v hu ha).frame.box.upper j - (frame u v hu ha).frame.box.lower j) →
    (∀ u v hu ha, Disjoint (frame u v hu ha).frame.box.finsetCells both) →
    FiniteRegionTiling Q ((Finset.univ.biUnion fun v => (cell v).finsetCells) \ both) := by
  classical
  obtain ⟨D, hD, build⟩ := hQ.exists_positiveOneChargeChart_three
  refine ⟨D, hD, fun M hM hDM => ?_⟩
  obtain ⟨minimum, a, hm, hma, hp, build⟩ := build M hM hDM
  refine ⟨minimum, a, hm, hma, hp, fun oldBound => ?_⟩
  let charges := insert 0 (boxChargeCatalogueThree Q M)
  obtain ⟨K, gap, room, hr, fill⟩ := build 2 oldBound charges
  refine ⟨K, gap, room, hr, ?_⟩
  intro V _ _ cell G start finish movie input output active old H both hReach hCells
    hPeriod hRoom hCancel hSeparation hGeometry frame hSlot hAvoid
  let q := if active then finiteRegionCharge Q input.finsetCells else 0
  have hq : q ∈ charges := by
    by_cases h : active
    · rw [show q = finiteRegionCharge Q input.finsetCells from if_pos h]
      exact Finset.mem_insert_of_mem (hQ.latticeBoxCharge_mem_catalogue_three M M.pos hM input)
    · rw [show q = 0 from if_neg h]
      exact Finset.mem_insert_self _ _
  have h0 (v : V) : finiteRegionCharge Q (cell v).finsetCells = 0 := by
    apply hQ.finiteRegionCharge_periodicSide_three M hM (cell v) _ movie (hPeriod v)
    intro j
    have h := hRoom v j
    have hNonneg : (0 : ℤ) ≤ room := Int.natCast_nonneg _
    omega
  have hFit (b : Bool) (h : active) :
      (H b).finsetCells ⊆ (cell (if b then finish else start)).finsetCells :=
    (hGeometry b h).1.finsetCells_subset
  have hKnown (v : V) (b : Bool) (hb : b ∈ old v) :
      active ∧ v = (if b then finish else start) := (Finset.mem_filter.mp hb).2
  have hSub (v : V) : (old v).biUnion (fun p => (H p).finsetCells) ⊆ both := by
    intro u hu
    obtain ⟨b, hb, hu⟩ := Finset.mem_biUnion.mp hu
    rw [show both = input.finsetCells ∪ output.finsetCells from if_pos (hKnown v b hb).1]
    cases b
    · exact Finset.mem_union_left _ hu
    · exact Finset.mem_union_right _ hu
  have hOldSeparates (v : V) : (old v : Set Bool).Pairwise fun p q => (H p).SeparatedBy (H q) (gap : ℤ) := by
    intro b _ c _ hne
    cases b <;> cases c
    · exact (hne rfl).elim
    · exact hSeparation
    · obtain ⟨j, h⟩ := hSeparation
      exact ⟨j, h.symm⟩
    · exact (hne rfl).elim
  have hBal (v : V) : finiteRegionCharge Q ((cell v).finsetCells \
      (old v).biUnion (fun b => (H b).finsetCells)) =
      (if v = finish then q else 0) - (if v = start then q else 0) := by
    have h := oneChargeChart_residual_balance cell start finish input output active old
      (fun v b => by simp only [old, Finset.mem_filter, Finset.mem_univ, true_and]) h0 hCancel
      (hSeparation.disjoint_finsetCells (Int.natCast_nonneg _)) (fun h => ⟨hFit false h, hFit true h⟩) v
    by_cases hs : v = start <;> by_cases hf : v = finish <;>
      simpa only [q, H, hs, hf, if_pos, if_neg] using h
  have hFill := fill cell old (fun _ p => H p) G start finish q hReach hq hCells hRoom
    (fun v => by simpa using (Finset.card_le_univ (old v)))
    (fun v b hb => by obtain ⟨ha, he⟩ := hKnown v b hb; rw [he]; exact (hGeometry b ha).1)
    (fun v b hb => (hGeometry b (hKnown v b hb).1).2.1)
    (fun v b hb j => by obtain ⟨ha, he⟩ := hKnown v b hb; rw [he]; exact (hGeometry b ha).2.2 j)
    hOldSeparates hBal frame hSlot
    (fun u v hu ha => (hAvoid u v hu ha).mono_right (Finset.union_subset (hSub u) (hSub v)))
  have hRead : (Finset.univ.biUnion (fun v => (cell v).finsetCells \
      (old v).biUnion (fun p => (H p).finsetCells))) =
      (Finset.univ.biUnion fun v => (cell v).finsetCells) \ both := by
    ext u
    constructor
    · intro hu
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hv, hnot⟩ := Finset.mem_sdiff.mp hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hv⟩, ?_⟩
      intro hb
      by_cases h : active
      · rw [show both = input.finsetCells ∪ output.finsetCells from if_pos h] at hb
        have hFind : ∃ b : Bool, u ∈ (H b).finsetCells := by
          rcases Finset.mem_union.mp hb with hl | hr
          · exact ⟨false, hl⟩
          · exact ⟨true, hr⟩
        obtain ⟨b, hb⟩ := hFind
        let owner := if b then finish else start
        have he : v = owner := by
          by_contra hn
          exact Set.disjoint_left.mp (hCells hn) (((cell v).mem_finsetCells_iff _).mp hv)
            (((cell owner).mem_finsetCells_iff _).mp (hFit b h hb))
        exact hnot (Finset.mem_biUnion.mpr ⟨b,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, he⟩, hb⟩)
      · exact Finset.notMem_empty u ((if_neg h : both = ∅) ▸ hb)
    · intro hu
      obtain ⟨hu, hnot⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hv, fun h => hnot (hSub v h)⟩⟩
  exact hRead ▸ hFill

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveSingleMoveChart_three_p2mProof_99bd5b5e42d6 := @ContinuousRectangleTilings.TwoAxisCondition.exists_positiveSingleMoveChart_three_p2mProof_99bd5b5e42d6

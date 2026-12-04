-- Prove2me | solution 1 for ContinuousRectangleTilings.LiteralCohortTags.cohortPrefixBase_charge_zero_of_adjacentSlices
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:41:38.458379+00:00
-- url     : https://prove2.me/submissions/468568c0-d802-4a36-af51-7a24e3371f61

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
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_05.hex_ed.Def_RectangleTilingsActualEventTagModes
import Definitions.hex_88.hex_c6.Def_RectangleTilingsCohortPhysicalOverlay
import Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_c7.hex_58.Def_RectangleTilingsLiteralCohortTags
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Charge of the actual cohort at each literal internal event cut. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings.LiteralCohortTags

open scoped BigOperators

/-- The difference of two consecutive native slices is the exact
cohort charge at the intervening cut. Starting complements contribute
the negatives of their raw footprints because their carriers are neutral. -/
theorem cohortPrefixBase_charge_zero_of_adjacentSlices_p2mProof_88ab3dd9f05a {Q : Finset (Box 3)} {ι : Type}
    (S : Finset ι) (level : ι → ℤ) (len : ι → ℕ) (start top : ℤ)
    (F carrier : ι → Finset (Site 3)) (z : Cut S level len start top)
    (hF : ∀ p ∈ S, F p ⊆ carrier p)
    (hC : ∀ p ∈ S, finiteRegionCharge Q (carrier p) = 0)
    (hPair : (S : Set ι).PairwiseDisjoint carrier)
    (hBalance : finiteRegionCharge Q ((activeProjectedPorts S level len (z.val - 1)).biUnion F) =
      finiteRegionCharge Q ((activeProjectedPorts S level len z.val).biUnion F)) :
    finiteRegionCharge Q (cohortPrefixBase S level len start top F carrier z) = 0 := by
  classical
  let before := activeProjectedPorts S level len (z.val - 1)
  let after := activeProjectedPorts S level len z.val
  let common := before ∩ after
  let finish := S.filter fun p => level p + (len p : ℤ) = z.val ∧ 0 < len p
  let begin := S.filter fun p => level p = z.val ∧ 0 < len p
  let charge (p : ι) := finiteRegionCharge Q (F p)
  have hB : before \ common = finish := by
    ext p
    simp only [before, after, common, finish, activeProjectedPorts, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : p ∈ S <;> simp [h] <;> omega
  have hA : after \ common = begin := by
    ext p
    simp only [before, after, common, begin, activeProjectedPorts, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : p ∈ S <;> simp [h] <;> omega
  have hStrict := cut_inside S level len start top z
  have hBefore : finiteRegionCharge Q (before.biUnion F) = ∑ p ∈ before, charge p := by
    unfold finiteRegionCharge
    apply Finset.sum_biUnion
    intro p hp r hr hne
    have hp' := (Finset.mem_filter.mp hp).1
    have hr' := (Finset.mem_filter.mp hr).1
    exact (hPair hp' hr' hne).mono (hF p hp') (hF r hr')
  have hAfter : finiteRegionCharge Q (after.biUnion F) = ∑ p ∈ after, charge p := by
    unfold finiteRegionCharge
    apply Finset.sum_biUnion
    intro p hp r hr hne
    have hp' := (Finset.mem_filter.mp hp).1
    have hr' := (Finset.mem_filter.mp hr).1
    exact (hPair hp' hr' hne).mono (hF p hp') (hF r hr')
  have hSums : (∑ p ∈ finish, charge p) = ∑ p ∈ begin, charge p := by
    rw [← hB, ← hA]
    apply add_right_cancel (b := ∑ p ∈ common, charge p)
    rw [Finset.sum_sdiff Finset.inter_subset_left, Finset.sum_sdiff Finset.inter_subset_right, ← hBefore, ← hAfter]
    exact hBalance
  let part (t : Slot S level len start top) := if t.val.2 then F t.val.1 else carrier t.val.1 \ F t.val.1
  let owners := groups S level len start top z
  have hEnd (p : ι) (hp : p ∈ finish) : (p, true) ∈ tags S level len start top := by
    obtain ⟨hp', he, hn⟩ := Finset.mem_filter.mp hp
    exact mem_tags.mpr ⟨hp', hn, by simp [height, he, hStrict.1], by simp [height, he, hStrict.2]⟩
  have hBegin (p : ι) (hp : p ∈ begin) : (p, false) ∈ tags S level len start top := by
    obtain ⟨hp', he, hn⟩ := Finset.mem_filter.mp hp
    exact mem_tags.mpr ⟨hp', hn, by simp [height, he, hStrict.1], by simp [height, he, hStrict.2]⟩
  have hEndGroup : Finset.image (fun t : Slot S level len start top => t.val.1)
      (owners.filter (fun t => t.val.2 = true)) = finish := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, finish]
    constructor
    · intro h
      obtain ⟨⟨⟨u, b⟩, hu⟩, ⟨hU, hB⟩, rfl⟩ := h
      simp only at hB
      subst b
      exact ⟨(mem_tags.mp hu).1, (mem_groups S level len start top).mp hU, (mem_tags.mp hu).2.1⟩
    · rintro ⟨hp, he, hn⟩
      let t : Slot S level len start top := ⟨(p, true), hEnd p (Finset.mem_filter.mpr ⟨hp, he, hn⟩)⟩
      exact ⟨t, ⟨(mem_groups S level len start top).mpr he, rfl⟩, rfl⟩
  have hBeginGroup : Finset.image (fun t : Slot S level len start top => t.val.1)
      (owners.filter (fun t => t.val.2 = false)) = begin := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, begin]
    constructor
    · intro h
      obtain ⟨⟨⟨u, b⟩, hu⟩, ⟨hU, hB⟩, rfl⟩ := h
      simp only at hB
      subst b
      exact ⟨(mem_tags.mp hu).1, (mem_groups S level len start top).mp hU, (mem_tags.mp hu).2.1⟩
    · rintro ⟨hp, he, hn⟩
      let t : Slot S level len start top := ⟨(p, false), hBegin p (Finset.mem_filter.mpr ⟨hp, he, hn⟩)⟩
      exact ⟨t, ⟨(mem_groups S level len start top).mpr he, rfl⟩, rfl⟩
  have hFin : (finish : Set ι).PairwiseDisjoint F := by
    intro p hp r hr hne
    have hp' := (Finset.mem_filter.mp hp).1
    have hr' := (Finset.mem_filter.mp hr).1
    exact (hPair hp' hr' hne).mono (hF p hp') (hF r hr')
  let G (p : ι) := carrier p \ F p
  have hGin : (begin : Set ι).PairwiseDisjoint G := by
    intro p hp r hr hne
    exact (hPair (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr).1 hne).mono
      Finset.sdiff_subset Finset.sdiff_subset
  have hInput : cohortPrefixBase S level len start top F carrier z = finish.biUnion F ∪ begin.biUnion G := by
    ext x
    simp only [cohortPrefixBase, Finset.mem_biUnion, Finset.mem_union, ← hEndGroup, ← hBeginGroup,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨t, ht, hx⟩
      cases he : t.val.2
      · exact Or.inr ⟨t.val.1, ⟨t, ⟨ht, he⟩, rfl⟩, by simpa [G, he] using hx⟩
      · exact Or.inl ⟨t.val.1, ⟨t, ⟨ht, he⟩, rfl⟩, by simpa [he] using hx⟩
    · rintro (⟨_, ⟨t, ⟨ht, he⟩, rfl⟩, hx⟩ | ⟨_, ⟨t, ⟨ht, he⟩, rfl⟩, hx⟩)
      · exact ⟨t, ht, by simpa [he] using hx⟩
      · exact ⟨t, ht, by simpa [G, he] using hx⟩
  have hDis : Disjoint (finish.biUnion F) (begin.biUnion G) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hy
    by_cases he : p = r
    · subst r
      exact (Finset.mem_sdiff.mp hxr).2 hxp
    · exact Finset.disjoint_left.mp (hPair (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr).1 he)
        (hF p (Finset.mem_filter.mp hp).1 hxp) (Finset.mem_sdiff.mp hxr).1
  have hEndQ : finiteRegionCharge Q (finish.biUnion F) = ∑ p ∈ finish, charge p := by
    unfold finiteRegionCharge
    exact Finset.sum_biUnion hFin
  have hBeginQ : finiteRegionCharge Q (begin.biUnion G) = ∑ p ∈ begin, -charge p := by
    calc
      _ = ∑ p ∈ begin, finiteRegionCharge Q (G p) := by unfold finiteRegionCharge; exact Finset.sum_biUnion hGin
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).1
        rw [show G p = carrier p \ F p from rfl, finiteRegionCharge_sdiff_of_subset _ _ _ (hF p hp'), hC p hp', zero_sub]
  rw [hInput, finiteRegionCharge_union _ _ _ hDis, hEndQ, hBeginQ, Finset.sum_neg_distrib, hSums, add_neg_cancel]



end ContinuousRectangleTilings.LiteralCohortTags

end

theorem solution : type_of% @ContinuousRectangleTilings.LiteralCohortTags.cohortPrefixBase_charge_zero_of_adjacentSlices_p2mProof_88ab3dd9f05a := @ContinuousRectangleTilings.LiteralCohortTags.cohortPrefixBase_charge_zero_of_adjacentSlices_p2mProof_88ab3dd9f05a

-- Prove2me | solution 1 for ContinuousRectangleTilings.openCornerEndpointTags_exact
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:04:50.255628+00:00
-- url     : https://prove2.me/submissions/a4d3fd79-3062-460a-ab0c-5911705fa222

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Open-corner absorption arenas

The two actual terminals of a hole use disjoint open arms. The
orientation can change independently on each base coordinate, allowing
literal contact at mixed upper and lower outer faces.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

















namespace OpenCornerArenas













set_option maxHeartbeats 600000 in
theorem Partitions.terminalBoxes_disjoint {A : OpenCornerArenas} (h : A.Partitions) :
    (Set.univ : Set (Fin 3)).PairwiseDisjoint (fun k => (A.terminalBoxes k).finsetCells) := by
  have hfg : Disjoint A.footprint.finsetCells A.gTerminal := by
    rw [h.gTerminal_eq]
    exact Finset.disjoint_left.mpr fun _ hu hv => (Finset.mem_sdiff.mp hv).2 hu
  have h0 := hfg.mono_right (Finset.subset_union_left (s₁ := (A.gPiece 0).finsetCells)
    (s₂ := (A.gPiece 1).finsetCells))
  have h1 := hfg.mono_right (Finset.subset_union_right (s₁ := (A.gPiece 0).finsetCells)
    (s₂ := (A.gPiece 1).finsetCells))
  intro i _ j _ hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h0
  · exact h1
  · exact h0.symm
  · exact (hij rfl).elim
  · exact h.gPiece_disjoint
  · exact h1.symm
  · exact h.gPiece_disjoint.symm
  · exact (hij rfl).elim

end OpenCornerArenas













































/-- The actual three-rectangle terminal list is disjoint and its union
is exactly the sum of the ending F and starting G regions. -/
theorem openCornerEndpointTags_exact_p2mProof_722633235b7b {ι : Type*} (ports : Finset ι) (A : ι → OpenCornerArenas)
    (level : ι → ℤ) (len : ι → ℕ) (z : ℤ)
    (hPart : ∀ p ∈ ports, (A p).Partitions)
    (hDisj : (ports : Set ι).PairwiseDisjoint (fun p => (A p).carrier.finsetCells)) :
    let tags := openCornerEndpointTags ports level len z
    let box := fun t : ι × Fin 3 => ((A t.1).terminalBoxes t.2).finsetCells
    let ending := (ports.filter fun p => level p + (len p : ℤ) = z ∧ 0 < len p).biUnion
      (fun p => (A p).footprint.finsetCells)
    let starting := (ports.filter fun p => level p = z ∧ 0 < len p).biUnion
      (fun p => (A p).gTerminal)
    (tags : Set (ι × Fin 3)).PairwiseDisjoint box ∧ tags.biUnion box = ending ∪ starting ∧
      Disjoint ending starting := by
  classical
  let tags := openCornerEndpointTags ports level len z
  let box (t : ι × Fin 3) := ((A t.1).terminalBoxes t.2).finsetCells
  let finish := ports.filter fun p => level p + (len p : ℤ) = z ∧ 0 < len p
  let begin := ports.filter fun p => level p = z ∧ 0 < len p
  have htag (p : ι) (k : Fin 3) :
      (p, k) ∈ tags ↔ p ∈ ports ∧ 0 < len p ∧
        (if k = 0 then level p + (len p : ℤ) = z else level p = z) := by
    simp [tags, openCornerEndpointTags]
  have hG (p : ι) (hp : p ∈ ports) : (A p).gTerminal ⊆ (A p).carrier.finsetCells := by
    rw [(hPart p hp).gTerminal_eq]
    exact Finset.sdiff_subset
  have hSub (p : ι) (hp : p ∈ ports) (k : Fin 3) : box (p, k) ⊆ (A p).carrier.finsetCells := by
    fin_cases k
    · exact (hPart p hp).footprint_inCarrier
    · exact Finset.subset_union_left.trans (hG p hp)
    · exact Finset.subset_union_right.trans (hG p hp)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, k⟩ hp ⟨q, j⟩ hq hne
    have hp' := (htag p k).mp hp
    have hq' := (htag q j).mp hq
    by_cases he : p = q
    · subst q
      exact (hPart p hp'.1).terminalBoxes_disjoint trivial trivial (fun h => hne (by cases h; rfl))
    · exact (hDisj hp'.1 hq'.1 he).mono (hSub p hp'.1 k) (hSub q hq'.1 j)
  · change tags.biUnion box = finish.biUnion _ ∪ begin.biUnion _
    ext u
    constructor
    · intro hu
      obtain ⟨⟨p, k⟩, hp, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hP, hLen, he⟩ := (htag p k).mp hp
      fin_cases k
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨hP, by simpa using he, hLen⟩, hu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨hP, by simpa using he, hLen⟩, Finset.mem_union_left _ hu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨hP, by simpa using he, hLen⟩, Finset.mem_union_right _ hu⟩)
    · intro hu
      rcases Finset.mem_union.mp hu with he | hs
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp he
        obtain ⟨hp', hTime, hLen⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_biUnion.mpr ⟨(p, 0), (htag p 0).mpr ⟨hp', hLen, by simpa using hTime⟩, hu⟩
      · obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hs
        obtain ⟨hp', hTime, hLen⟩ := Finset.mem_filter.mp hp
        rcases Finset.mem_union.mp hu with hu | hu
        · exact Finset.mem_biUnion.mpr ⟨(p, 1), (htag p 1).mpr ⟨hp', hLen, by simpa using hTime⟩, hu⟩
        · exact Finset.mem_biUnion.mpr ⟨(p, 2), (htag p 2).mpr ⟨hp', hLen, by simpa using hTime⟩, hu⟩
  · change Disjoint (finish.biUnion _) (begin.biUnion _)
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, hv⟩ := Finset.mem_biUnion.mp hv
    have hp' := (Finset.mem_filter.mp hp).1
    have hq' := (Finset.mem_filter.mp hq).1
    by_cases he : p = q
    · subst q
      have h := (hPart p hp').gTerminal_eq ▸ hv
      exact (Finset.mem_sdiff.mp h).2 hu
    · exact Finset.disjoint_left.mp (hDisj hp' hq' he) ((hPart p hp').footprint_inCarrier hu) (hG q hq' hv)









end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.openCornerEndpointTags_exact_p2mProof_722633235b7b := @ContinuousRectangleTilings.openCornerEndpointTags_exact_p2mProof_722633235b7b

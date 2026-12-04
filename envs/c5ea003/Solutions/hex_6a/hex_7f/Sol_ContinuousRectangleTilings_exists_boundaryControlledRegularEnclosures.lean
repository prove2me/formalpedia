-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_boundaryControlledRegularEnclosures
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:55:06.129281+00:00
-- url     : https://prove2.me/submissions/1a67dbab-fde8-4d49-ac11-f496b7048053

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Regular enclosures with explicit expansion, for unbounded rods. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- No upper bound on any side length is needed. Each actual endpoint is
kept when it contacts the ambient boundary, and otherwise moved outward
by between C and 3C to a literal regular-grid cut. -/
theorem exists_boundaryControlledRegularEnclosures_p2mProof_32a373429a35 {d C : ℕ} {ι : Type*} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (I : Finset ι) (R : ι → HalfOpenLatticeBox d)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hR : ∀ r ∈ I, (R r).IsNestedIn B)
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (R r).upper j) :
    ∃ lo hi : ι → Fin d → ℕ,
      (∀ r j, lo r j ≤ regularBoxWidth B j / C) ∧
      (∀ r j, hi r j ≤ regularBoxWidth B j / C) ∧
      let E := fun r => regularBoxEnclosure B C (lo r) (hi r)
      (∀ r ∈ I, (R r).IsNestedIn (E r)) ∧
      (∀ r ∈ I, ∀ j,
        ((R r).lower j - (E r).lower j = 0 ∨ (C : ℤ) ≤ (R r).lower j - (E r).lower j) ∧
          (R r).lower j - (E r).lower j ≤ 3 * (C : ℤ)) ∧
      (∀ r ∈ I, ∀ j,
        ((E r).upper j - (R r).upper j = 0 ∨ (C : ℤ) ≤ (E r).upper j - (R r).upper j) ∧
          (E r).upper j - (R r).upper j ≤ 3 * (C : ℤ)) ∧
      (∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ (C : ℤ) ≤ (R r).lower j - (E r).lower j) ∧
      (∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ (C : ℤ) ≤ (E r).upper j - (R r).upper j) := by
  classical
  let cut (j : Fin d) := regularIntervalCut (B.lower j) (regularBoxWidth B j) C
  have hEnd (j : Fin d) : B.lower j + (regularBoxWidth B j : ℤ) = B.upper j := by
    rw [regularBoxWidth_cast B C hB j]
    omega
  have lower (r : ι) (j : Fin d) : ∃ k ≤ regularBoxWidth B j / C, r ∈ I →
      ((R r).lower j - cut j k = 0 ∨ (C : ℤ) ≤ (R r).lower j - cut j k) ∧
        (R r).lower j - cut j k ≤ 3 * (C : ℤ) ∧
        ((R r).lower j = B.lower j ∨ (C : ℤ) ≤ (R r).lower j - cut j k) := by
    by_cases hr : r ∈ I
    · have hU : (R r).lower j ≤ B.lower j + (regularBoxWidth B j : ℤ) := by
        rw [hEnd j]
        exact (hR r hr j).2.1.trans (hR r hr j).2.2
      obtain ⟨k, hk, hcut⟩ := exists_regularLowerCut _ _ _ hC (regularBoxWidth_ge B C hB j)
        _ hU (hLower r hr j)
      refine ⟨k, hk, fun _ => ?_⟩
      rcases hcut with ⟨hc, he⟩ | hg
      · change cut j k = (R r).lower j at he
        rw [he, sub_self]
        exact ⟨Or.inl rfl, by positivity, Or.inl hc⟩
      · exact ⟨Or.inr hg.1, hg.2, Or.inr hg.1⟩
    · exact ⟨0, Nat.zero_le _, fun h => (hr h).elim⟩
  have upper (r : ι) (j : Fin d) : ∃ k ≤ regularBoxWidth B j / C, r ∈ I →
      (cut j k - (R r).upper j = 0 ∨ (C : ℤ) ≤ cut j k - (R r).upper j) ∧
        cut j k - (R r).upper j ≤ 3 * (C : ℤ) ∧
        ((R r).upper j = B.upper j ∨ (C : ℤ) ≤ cut j k - (R r).upper j) := by
    by_cases hr : r ∈ I
    · have hL := (hR r hr j).1.trans (hR r hr j).2.1
      have hGap := hUpper r hr j
      rw [← hEnd j] at hGap
      obtain ⟨k, hk, hcut⟩ := exists_regularUpperCut _ _ _ hC (regularBoxWidth_ge B C hB j)
        _ hL hGap
      refine ⟨k, hk, fun _ => ?_⟩
      rcases hcut with ⟨hc, he⟩ | hg
      · change cut j k = (R r).upper j at he
        rw [he, sub_self]
        exact ⟨Or.inl rfl, by positivity, Or.inl (hc.trans (hEnd j))⟩
      · exact ⟨Or.inr hg.1, hg.2, Or.inr hg.1⟩
    · exact ⟨0, Nat.zero_le _, fun h => (hr h).elim⟩
  choose lo hlo hlg using lower
  choose hi hhi hhg using upper
  refine ⟨lo, hi, hlo, hhi, ?_, (fun r hr j => ⟨(hlg r j hr).1, (hlg r j hr).2.1⟩),
    (fun r hr j => ⟨(hhg r j hr).1, (hhg r j hr).2.1⟩),
    (fun r hr j => (hlg r j hr).2.2), (fun r hr j => (hhg r j hr).2.2)⟩
  intro r hr j
  have hl := (hlg r j hr).1
  have hh := (hhg r j hr).1
  change cut j (lo r j) ≤ (R r).lower j ∧ (R r).lower j ≤ (R r).upper j ∧
    (R r).upper j ≤ cut j (hi r j)
  refine ⟨?_, (hR r hr j).2.1, ?_⟩
  · rcases hl with h | h <;> omega
  · rcases hh with h | h <;> omega







end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_boundaryControlledRegularEnclosures_p2mProof_32a373429a35 := @ContinuousRectangleTilings.exists_boundaryControlledRegularEnclosures_p2mProof_32a373429a35

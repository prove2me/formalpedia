-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.positive_twoPeriodicCapBox_at_annulusCutoff_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:00:55.350782+00:00
-- url     : https://prove2.me/submissions/40581d6f-e90e-421e-9bf2-f1e6e3308ef7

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_5d.hex_b1.Def_RectangleTilingsTwoPeriodicCapAnnulus
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restore neutral cap reservations through the actual cap height.
The inner box, outer face increments, and all annular pieces have the
same two periodic transverse directions. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

namespace ContinuousRectangleTilings



theorem TwoAxisCondition.positive_twoPeriodicCapBox_at_annulusCutoff_four_p2mProof_f2508f5589f2 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (start : ℤ) (height : ℕ) (B : HalfOpenLatticeBox 3)
    (i j : Fin 3) (hij : i ≠ j) :
    let cutoff := (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose
    cutoff ≤ height →
    (∀ k, (cutoff : ℤ) ≤ B.upper k - B.lower k) →
    (M : ℤ) ∣ B.upper i - B.lower i → (M : ℤ) ∣ B.upper j - B.lower j →
    FiniteRegionTiling P (extrudedRegion movie start height B.finsetCells) := by
  intro cutoff hHeight hFat hi hj
  obtain ⟨k, hki, hkj⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j) i j hij
  let E := B.axisSlab k (B.lower k) (B.upper k + (cutoff : ℤ))
  let F := B.axisSlab k (B.upper k) (B.upper k + (cutoff : ℤ))
  have hK : E.lower k = B.lower k ∧ F.lower k = B.upper k ∧ E.upper k = B.upper k + (cutoff : ℤ) ∧
      F.upper k = B.upper k + (cutoff : ℤ) := by simp [E, F, HalfOpenLatticeBox.axisSlab]
  have hOther (t : Fin 3) (ht : t ≠ k) : E.lower t = B.lower t ∧ E.upper t = B.upper t ∧
      F.lower t = B.lower t ∧ F.upper t = B.upper t := by
    simp [E, F, HalfOpenLatticeBox.axisSlab, Function.update_of_ne ht]
  have hn : F.IsNestedIn E := by
    intro t
    rcases eq_or_ne t k with rfl | ht
    · rw [hK.1, hK.2.1, hK.2.2.1, hK.2.2.2]
      have hf := hFat t
      omega
    · obtain ⟨heL, heU, hfL, hfU⟩ := hOther t ht
      rw [heL, heU, hfL, hfU]
      have hf := hFat t
      omega
  have hExact : E.finsetCells \ F.finsetCells = B.finsetCells := by
    ext u
    simp only [Finset.mem_sdiff, HalfOpenLatticeBox.mem_finsetCells_iff]
    constructor
    · rintro ⟨hu, hnF⟩
      have hk := hu k
      rw [hK.1, hK.2.2.1] at hk
      have htK : u k < B.upper k := by
        by_contra h
        apply hnF
        intro t
        rcases eq_or_ne t k with rfl | ht
        · rw [hK.2.1, hK.2.2.2]
          omega
        · obtain ⟨heL, heU, hfL, hfU⟩ := hOther t ht
          rw [hfL, hfU]
          simpa only [heL, heU] using hu t
      intro t
      rcases eq_or_ne t k with rfl | ht
      · exact ⟨hk.1, htK⟩
      · simpa only [(hOther t ht).1, (hOther t ht).2.1] using hu t
    · intro hu
      constructor
      · intro t
        rcases eq_or_ne t k with rfl | ht
        · rw [hK.1, hK.2.2.1]
          have hk := hu t
          omega
        · rw [(hOther t ht).1, (hOther t ht).2.1]
          exact hu t
      · intro h
        exact (not_le_of_gt (hu k).2) (hK.2.1 ▸ (h k).1)
  rw [← hExact]
  apply (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose_spec movie start height E F i j
    hHeight hij hn
  · intro t
    rcases eq_or_ne t k with rfl | ht
    · rw [hK.2.1, hK.2.2.2]
      omega
    · rw [(hOther t ht).2.2.1, (hOther t ht).2.2.2]
      exact hFat t
  · intro t b
    rcases eq_or_ne t k with rfl | ht
    · cases b
      · simp only [annularGridInterval, hK.1, hK.2.1]
        exact Or.inr (hFat t)
      · simp [annularGridInterval, hK.2.2.1, hK.2.2.2]
    · obtain ⟨heL, heU, hfL, hfU⟩ := hOther t ht
      cases b <;> simp [annularGridInterval, heL, heU, hfL, hfU]
  · intro t ht c
    have hne : t ≠ k := ht.elim (fun h => h.symm ▸ hki.symm) (fun h => h.symm ▸ hkj.symm)
    obtain ⟨heL, heU, hfL, hfU⟩ := hOther t hne
    cases c with
    | none =>
      simp only [annularGridInterval, hfL, hfU]
      rcases ht with rfl | rfl
      · exact hi
      · exact hj
    | some b => cases b <;> simp [annularGridInterval, heL, heU, hfL, hfU]

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.positive_twoPeriodicCapBox_at_annulusCutoff_four_p2mProof_f2508f5589f2 := @ContinuousRectangleTilings.TwoAxisCondition.positive_twoPeriodicCapBox_at_annulusCutoff_four_p2mProof_f2508f5589f2

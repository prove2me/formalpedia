-- Prove2me | solution 1 for ContinuousRectangleTilings.RawWholeFingerGeometry.coarsen_normal_rooms
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:19:00.760091+00:00
-- url     : https://prove2.me/submissions/6fc5af59-3b88-49aa-9948-f1b3979ed280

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
import Definitions.hex_7b.hex_2c.Def_RectangleTilingsCoarseWholeFingerRooms
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restore whole cap contacts after the actual central normal intervals are enlarged to coarse cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings



theorem RawWholeFingerGeometry.coarsen_normal_rooms_p2mProof_0be52dff2724 {κ : Type}
    {mesh : ℕ+} {bound capDepth normalPeriod : ℕ} {ambient : HalfOpenLatticeBox 3}
    {physical room : κ → HalfOpenLatticeBox 3} {lo hi phase : ℤ}
    (G : RawWholeFingerGeometry mesh bound capDepth ambient physical room lo hi phase normalPeriod)
    (hNormalLoss : ∀ i, (physical i).lower 0 - (room i).lower 0 < (wholeFingerExpansion mesh capDepth : ℤ) ∧
      (room i).upper 0 - (physical i).upper 0 < (wholeFingerExpansion mesh capDepth : ℤ))
    (hPhysicalWidth : ∀ i, (physical i).upper 0 - (physical i).lower 0 ≤ (bound : ℤ))
    (hLo : ambient.lower 0 ≤ lo) (hHi : hi ≤ ambient.upper 0)
    (left right : κ → ℤ)
    (hLeft : ∀ i, lo ≤ left i ∧ left i ≤ max lo ((room i).lower 0))
    (hRight : ∀ i, min hi ((room i).upper 0) ≤ right i ∧ right i ≤ hi)
    (hWidth : ∀ i, (mesh : ℤ) ≤ right i - left i)
    (hLowerLoss : ∀ i, max lo ((room i).lower 0) - left i ≤ 3 * (mesh : ℤ))
    (hUpperLoss : ∀ i, right i - min hi ((room i).upper 0) ≤ 3 * (mesh : ℤ))
    (hLeftPhase : ∀ i, left i ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hRightPhase : ∀ i, right i ≡ phase [ZMOD (normalPeriod : ℤ)])
    (hStrictLo : ∀ i, (physical i).lower 0 ≠ ambient.lower 0 → lo < left i)
    (hStrictHi : ∀ i, (physical i).upper 0 ≠ ambient.upper 0 → right i < hi) :
    RawWholeFingerGeometry mesh bound capDepth ambient physical
      (coarseWholeFingerRoom ambient physical room left right) lo hi phase normalPeriod ∧
      (∀ i, max lo ((coarseWholeFingerRoom ambient physical room left right i).lower 0) = left i ∧
        min hi ((coarseWholeFingerRoom ambient physical room left right i).upper 0) = right i) := by
  classical
  let newRoom := coarseWholeFingerRoom ambient physical room left right
  have hLowerContact (i) (hc : (physical i).lower 0 = ambient.lower 0) : (room i).lower 0 = ambient.lower 0 := by
    have hh := G.contains i 0
    have hi' := G.inside i 0
    omega
  have hUpperContact (i) (hc : (physical i).upper 0 = ambient.upper 0) : (room i).upper 0 = ambient.upper 0 := by
    have hh := G.contains i 0
    have hi' := G.inside i 0
    omega
  have hOldLo (i) (hn : (physical i).lower 0 ≠ ambient.lower 0) : lo < (room i).lower 0 := by
    have hh := (hLeft i).2
    have hs := hStrictLo i hn
    by_contra! h
    rw [max_eq_left h] at hh
    omega
  have hOldHi (i) (hn : (physical i).upper 0 ≠ ambient.upper 0) : (room i).upper 0 < hi := by
    have hh := (hRight i).1
    have hs := hStrictHi i hn
    by_contra! h
    rw [min_eq_left h] at hh
    omega
  have hLowerEnlarge (i) : (newRoom i).lower 0 ≤ (room i).lower 0 := by
    simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self]
    split_ifs with hc
    · exact (hLowerContact i hc).ge
    · simpa only [max_eq_right (hOldLo i hc).le] using (hLeft i).2
  have hUpperEnlarge (i) : (room i).upper 0 ≤ (newRoom i).upper 0 := by
    simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self]
    split_ifs with hc
    · exact (hUpperContact i hc).le
    · simpa only [min_eq_right (hOldHi i hc).le] using (hRight i).1
  have hLowerInside (i) : ambient.lower 0 ≤ (newRoom i).lower 0 := by
    simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self]
    split_ifs
    · exact le_rfl
    · exact hLo.trans (hLeft i).1
  have hUpperInside (i) : (newRoom i).upper 0 ≤ ambient.upper 0 := by
    simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self]
    split_ifs
    · exact le_rfl
    · exact (hRight i).2.trans hHi
  have hClip (i) : max lo ((newRoom i).lower 0) = left i ∧ min hi ((newRoom i).upper 0) = right i := by
    constructor
    · by_cases hc : (physical i).lower 0 = ambient.lower 0
      · have hh := (hLeft i).2
        rw [hLowerContact i hc, max_eq_left hLo] at hh
        have he : left i = lo := le_antisymm hh (hLeft i).1
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc,
          max_eq_left hLo, he]
      · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc] using
          max_eq_right (hLeft i).1
    · by_cases hc : (physical i).upper 0 = ambient.upper 0
      · have hh := (hRight i).1
        rw [hUpperContact i hc, min_eq_left hHi] at hh
        have he : right i = hi := le_antisymm (hRight i).2 hh
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc,
          min_eq_left hHi, he]
      · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc] using
          min_eq_right (hRight i).2
  have hLoss (i) : (physical i).lower 0 - (newRoom i).lower 0 ≤
        (wholeFingerExpansion mesh capDepth : ℤ) + 3 * (mesh : ℤ) ∧
      (newRoom i).upper 0 - (physical i).upper 0 ≤ (wholeFingerExpansion mesh capDepth : ℤ) + 3 * (mesh : ℤ) := by
    constructor
    · by_cases hc : (physical i).lower 0 = ambient.lower 0
      · simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc]
        rw [hc, sub_self]
        positivity
      · have hh := hLowerLoss i
        rw [max_eq_right (hOldLo i hc).le] at hh
        have hn := (hNormalLoss i).1
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc]
        omega
    · by_cases hc : (physical i).upper 0 = ambient.upper 0
      · simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc]
        rw [hc, sub_self]
        positivity
      · have hh := hUpperLoss i
        rw [min_eq_right (hOldHi i hc).le] at hh
        have hn := (hNormalLoss i).2
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc]
        omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hClip⟩
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hh := G.contains i 0
      exact ⟨(hLowerEnlarge i).trans hh.1, hh.2.1, hh.2.2.trans (hUpperEnlarge i)⟩
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.contains i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hh := G.inside i 0
      exact ⟨hLowerInside i, (hLowerEnlarge i).trans (hh.2.1.trans (hUpperEnlarge i)), hUpperInside i⟩
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.inside i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hh := G.fat i 0
      have hl := hLowerEnlarge i
      have hu := hUpperEnlarge i
      change (mesh : ℤ) ≤ (newRoom i).upper 0 - (newRoom i).lower 0
      omega
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.fat i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hh := hPhysicalWidth i
      have hl := hLoss i
      change (newRoom i).upper 0 - (newRoom i).lower 0 ≤ (wholeFingerWidth bound mesh capDepth : ℤ)
      dsimp only [wholeFingerWidth]
      push_cast
      omega
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.width i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      have hh := hLoss i
      change (newRoom i).upper 0 - (physical i).upper 0 ≤ 3 * (wholeFingerExpansion mesh capDepth : ℤ) ∧
        (physical i).lower 0 - (newRoom i).lower 0 ≤ 3 * (wholeFingerExpansion mesh capDepth : ℤ)
      have hDelta : 3 * (mesh : ℤ) ≤ (wholeFingerExpansion mesh capDepth : ℤ) := by
        dsimp only [wholeFingerExpansion]
        push_cast
        omega
      exact ⟨by omega, by omega⟩
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.expansion i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      by_cases hc : (physical i).lower 0 = ambient.lower 0
      · left
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc]
        exact ⟨hc, True.intro⟩
      · right
        have hh := (G.lowerClear i 0).resolve_left (by rintro ⟨he, ha⟩; exact hc (he.trans ha))
        have hl := hLowerEnlarge i
        change (mesh : ℤ) ≤ (physical i).lower 0 - (newRoom i).lower 0
        omega
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.lowerClear i j
  · intro i j
    by_cases hj : j = 0
    · subst j
      by_cases hc : (physical i).upper 0 = ambient.upper 0
      · left
        simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc]
        exact ⟨hc, True.intro⟩
      · right
        have hh := (G.upperClear i 0).resolve_left (by rintro ⟨he, ha⟩; exact hc (he.trans ha))
        have hu := hUpperEnlarge i
        change (mesh : ℤ) ≤ (newRoom i).upper 0 - (physical i).upper 0
        omega
    · simpa only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using G.upperClear i j
  · intro i
    rw [(hClip i).1]
    exact hLeftPhase i
  · intro i
    rw [(hClip i).2]
    exact hRightPhase i
  · intro i
    rw [(hClip i).1, (hClip i).2]
    exact hWidth i
  · intro i
    by_cases hc : (physical i).lower 0 = ambient.lower 0
    · simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc,
        hc, if_true, true_and]
    · have hs := hStrictLo i hc
      simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc, hc,
        false_and, iff_false]
      exact hs.not_gt
  · intro i
    by_cases hc : (physical i).upper 0 = ambient.upper 0
    · simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_pos hc,
        hc, if_true, true_and]
    · have hs := hStrictHi i hc
      simp only [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, Function.update_self, if_neg hc, hc,
        false_and, iff_false]
      exact hs.not_gt
  · intro i j
    obtain ⟨l, hl, r, hr, hL, hU⟩ := G.lateralEndpoints i j
    refine ⟨l, hl, r, hr, ?_, ?_⟩
    · simpa [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, RodPrivateColumns.transverse] using hL
    · simpa [newRoom, coarseWholeFingerRoom, HalfOpenLatticeBox.axisSlab, RodPrivateColumns.transverse] using hU



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.RawWholeFingerGeometry.coarsen_normal_rooms_p2mProof_0be52dff2724 := @ContinuousRectangleTilings.RawWholeFingerGeometry.coarsen_normal_rooms_p2mProof_0be52dff2724

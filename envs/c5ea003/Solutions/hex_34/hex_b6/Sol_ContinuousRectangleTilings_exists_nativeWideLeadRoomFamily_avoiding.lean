-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_nativeWideLeadRoomFamily_avoiding
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:09:58.654485+00:00
-- url     : https://prove2.me/submissions/02495b33-0da9-43b5-a6ec-714f023170cc

import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_a4.hex_ac.Def_RectangleTilingsReindexNativeLead
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Aligned first rooms at literal physical exit cuts

An outward straight link uses a bounded longitudinal span and
two transverse offsets. Rounding the three lengths or offsets
puts the next room on the common grid without shifting the
original exit cut, including for a reflected exit.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem exists_gridAlignedOrientedInterval (a : ℤ) (reverse : Bool) (T m : ℕ) (hT : 0 < T) :
    ∃ q : ℕ, ∃ k : ℤ, m ≤ q ∧ q < m + 4 * T ∧
      (if reverse then a - q - 3 * (T : ℤ) else a + q) = k * gridPitch T := by
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  have hp : 0 < gridPitch T := by dsimp only [gridPitch]; omega
  let b : ℤ := if reverse then a - m - 3 * (T : ℤ) else -a - m
  let r := b % gridPitch T
  have h0 : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have hlt : r < gridPitch T := Int.emod_lt_of_pos _ hp
  have he : (r.toNat : ℤ) = r := Int.toNat_of_nonneg h0
  have hlt' : r.toNat < 4 * T := by
    have h' : (r.toNat : ℤ) < ((4 * T : ℕ) : ℤ) := by
      rw [he, Nat.cast_mul]
      exact hlt
    exact_mod_cast h'
  have hmod := Int.emod_add_mul_ediv b (gridPitch T)
  change r + gridPitch T * (b / gridPitch T) = b at hmod
  refine ⟨m + r.toNat, if reverse then b / gridPitch T else -(b / gridPitch T),
    Nat.le_add_right _ _, by omega, ?_⟩
  cases hb : reverse
  · simp only [Bool.false_eq_true, if_false, Nat.cast_add, he, neg_mul]
    rw [mul_comm (b / gridPitch T)]
    have hB : b = -a - m := by simp [b, hb]
    omega
  · simp only [if_true, Nat.cast_add, he]
    rw [mul_comm (b / gridPitch T)]
    have hB : b = a - m - 3 * (T : ℤ) := by simp [b, hb]
    omega

/-- A bounded set of previously used grid indices needs only one
additional pitch for each index. -/
theorem exists_gridAlignedOrientedInterval_avoiding (a : ℤ) (reverse : Bool) (T m : ℕ) (hT : 0 < T)
    (used : Finset ℤ) :
    ∃ q : ℕ, ∃ k : ℤ, m ≤ q ∧ q < m + (used.card + 1) * (4 * T) ∧ k ∉ used ∧
      (if reverse then a - q - 3 * (T : ℤ) else a + q) = k * gridPitch T := by
  obtain ⟨q, k, hlo, hhi, hEq⟩ := exists_gridAlignedOrientedInterval a reverse T m hT
  let f (t : ℕ) : ℤ := if reverse then k - t else k + t
  have hInjective : Function.Injective f := by
    intro x y hxy
    cases hs : reverse <;> simp [f, hs] at hxy <;> omega
  let cand := (Finset.range (used.card + 1)).image f
  have hCard : cand.card = used.card + 1 := by
    simp [cand, Finset.card_image_of_injective _ hInjective]
  obtain ⟨v, hv, hUnused⟩ : ∃ v ∈ cand, v ∉ used := by
    by_contra! h
    have hLe := Finset.card_le_card h
    omega
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
  have ht' : t ≤ used.card := by simpa using Finset.mem_range.mp ht
  have hMul := Nat.mul_le_mul_right (4 * T) ht'
  have hLT : q + t * (4 * T) < m + (used.card + 1) * (4 * T) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨q + t * (4 * T), f t, hlo.trans (Nat.le_add_right _ _), hLT, hUnused, ?_⟩
  cases hs : reverse
  · simp only [hs, Bool.false_eq_true, if_false] at hEq
    simp only [f, hs, Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [add_mul]
    have hp' : (4 : ℤ) * T = gridPitch T := rfl
    rw [hp', ← hEq]
    ring
  · simp only [hs, if_true] at hEq
    simp only [f, hs, if_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [sub_mul]
    have hp' : (4 : ℤ) * T = gridPitch T := rfl
    rw [hp', ← hEq]
    ring















end ContinuousRectangleTilings

end

/-! A real coarse tube keeps the native and regular nodes separated. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

















/-- The late room and its lead are chosen on the original regular
mesh, with bounded outward reach. Its two prescribed transverse
labels remain unchanged and the outward coordinate avoids the finite
forbidden list. -/
theorem exists_nativeWideLeadRoom_in_ambient (B R : HalfOpenLatticeBox 3) (T m : ℕ)
    (old : Site 3) (reflected : Bool) (used : Finset ℤ) (hT : 0 < T) (hR : R.IsNestedIn B)
    (hTang : ∀ j ≠ (2 : Fin 3), B.lower j ≤ (placedGridRoom T old).lower j ∧
      (placedGridRoom T old).upper j ≤ B.upper j)
    (hDepth : let cap := ((m + (used.card + 1) * (4 * T) + 3 * T : ℕ) : ℤ)
      if reflected then cap ≤ R.lower 2 - B.lower 2 else cap ≤ B.upper 2 - R.upper 2) :
    ∃ coarse : Site 3, coarse 2 ∉ used ∧ (∀ j ≠ (2 : Fin 3), coarse j = old j) ∧
      (placedGridRoom T coarse).IsNestedIn B ∧
      (nativeWideLeadTube R T coarse reflected false).IsNestedIn B ∧
      (m : ℤ) ≤ (nativeWideLeadEnds R T coarse reflected).2 - (nativeWideLeadEnds R T coarse reflected).1 := by
  let plane := if reflected then R.lower 2 else R.upper 2
  obtain ⟨n, z, hMin, hMax, hFree, hPhase⟩ := exists_gridAlignedOrientedInterval_avoiding plane reflected T m hT used
  let coarse := Function.update old 2 z
  have hc (j : Fin 3) (hj : j ≠ 2) : coarse j = old j := Function.update_of_ne hj _ _
  have hZ : coarse 2 = z := Function.update_self _ _ _
  have hb := hR 2
  have hT' := Int.natCast_nonneg T
  have hMin' := Int.ofNat_le.mpr hMin
  have hMax' : (n : ℤ) < (m : ℤ) + ((used.card : ℤ) + 1) * (4 * (T : ℤ)) := by
    exact_mod_cast hMax
  refine ⟨coarse, by simpa only [hZ], hc, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = 2
    · subst j
      cases hs : reflected <;>
        simp [hs, plane, placedGridRoom, hZ, ← hPhase] at hDepth ⊢ <;>
        omega
    · obtain ⟨hl, hu⟩ := hTang j hj
      refine ⟨?_, ?_, ?_⟩
      · simpa only [placedGridRoom, hc j hj] using hl
      · simp only [placedGridRoom]
        omega
      · simpa only [placedGridRoom, hc j hj] using hu
  · intro j
    by_cases hj : j = 2
    · subst j
      cases hs : reflected <;>
        simp [hs, plane, nativeWideLeadTube, nativeWideLeadEnds, HalfOpenLatticeBox.axisSlab,
          placedGridRoom, hZ, ← hPhase] at hDepth ⊢ <;>
        omega
    · obtain ⟨hl, hu⟩ := hTang j hj
      refine ⟨?_, ?_, ?_⟩
      · simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
          placedGridRoom, hc j hj] using hl
      · simp [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, placedGridRoom]
      · simpa [nativeWideLeadTube, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj,
          placedGridRoom, hc j hj] using hu
  · cases hs : reflected <;>
      simp [hs, plane, nativeWideLeadEnds, placedGridRoom, hZ, ← hPhase] <;> omega

end ContinuousRectangleTilings

end

/-! Choose actual late normal labels after the native guards are frozen. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The early transverse labels stay fixed. The actual late room and
the entire lead stay in their assigned physical neighborhoods while
the normal label avoids the frozen list and all previously chosen
normal labels. The local reach is bounded before the allocation. -/
theorem exists_nativeWideLeadRoomFamily_avoiding_p2mProof_8b456f3d161a {I : Type} [Fintype I]
    (guard R : I → HalfOpenLatticeBox 3) (T minimum : ℕ)
    (old : I → Site 3) (reflected : I → Bool) (used : Finset ℤ)
    (hT : 0 < T) (hNest : ∀ i, (R i).IsNestedIn (guard i))
    (hTangent : ∀ i j, j ≠ (2 : Fin 3) →
      (guard i).lower j ≤ (placedGridRoom T (old i)).lower j ∧
      (placedGridRoom T (old i)).upper j ≤ (guard i).upper j)
    (hDepth : ∀ i, let reach := ((minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T : ℕ) : ℤ)
      if reflected i then reach ≤ (R i).lower 2 - (guard i).lower 2
      else reach ≤ (guard i).upper 2 - (R i).upper 2) :
    ∃ q : I → Site 3, Function.Injective (fun i => q i 2) ∧ ∀ i,
      q i 2 ∉ used ∧
      (∀ j ≠ (2 : Fin 3), q i j = old i j) ∧
      (placedGridRoom T (q i)).IsNestedIn (guard i) ∧
      (nativeWideLeadTube (R i) T (q i) (reflected i) false).IsNestedIn (guard i) ∧
      (minimum : ℤ) ≤ (nativeWideLeadEnds (R i) T (q i) (reflected i)).2 -
        (nativeWideLeadEnds (R i) T (q i) (reflected i)).1 := by
  classical
  let Local (i : I) (q : Site 3) :=
    q 2 ∉ used ∧ (∀ j ≠ (2 : Fin 3), q j = old i j) ∧
      (placedGridRoom T q).IsNestedIn (guard i) ∧
      (nativeWideLeadTube (R i) T q (reflected i) false).IsNestedIn (guard i) ∧
      (minimum : ℤ) ≤ (nativeWideLeadEnds (R i) T q (reflected i)).2 -
        (nativeWideLeadEnds (R i) T q (reflected i)).1
  have place (i : I) (previous : Finset ℤ) (hCount : previous.card ≤ Fintype.card I) :
      ∃ q, Local i q ∧ q 2 ∉ previous := by
    let ban := used ∪ previous
    have hn : ban.card ≤ used.card + Fintype.card I :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hCount _)
    have hBound : minimum + (ban.card + 1) * (4 * T) + 3 * T ≤
        minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right hn _)) _) _
    have hDepth' : let reach := ((minimum + (ban.card + 1) * (4 * T) + 3 * T : ℕ) : ℤ)
      if reflected i then reach ≤ (R i).lower 2 - (guard i).lower 2
      else reach ≤ (guard i).upper 2 - (R i).upper 2 := by
      have h := hDepth i
      cases hs : reflected i <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at h ⊢
      all_goals exact (Int.ofNat_le.mpr hBound).trans h
    obtain ⟨q, hq, hSame, hR, hTube, hLength⟩ :=
      exists_nativeWideLeadRoom_in_ambient (guard i) (R i) T minimum (old i) (reflected i) ban
        hT (hNest i) (hTangent i) hDepth'
    exact ⟨q, ⟨fun h => hq (Finset.mem_union_left _ h), hSame, hR, hTube, hLength⟩,
      fun h => hq (Finset.mem_union_right _ h)⟩
  have build (S : Finset I) : ∃ q : I → Site 3,
      (S : Set I).InjOn (fun i => q i 2) ∧ ∀ i ∈ S, Local i (q i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun i => old i, by simp, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨q, hInj, hLocal⟩ := ih
      let used' := S.image (fun i => q i 2)
      obtain ⟨p, hp, hpNew⟩ := place i used' (Finset.card_image_le.trans (Finset.card_le_univ S))
      let next := Function.update q i p
      refine ⟨next, ?_, ?_⟩
      · intro u hu v hv hSame
        change u ∈ insert i S at hu
        change v ∈ insert i S at hv
        have hApart (u : I) (hS : u ∈ S) : p 2 ≠ q u 2 :=
          fun he => hpNew (Finset.mem_image.mpr ⟨u, hS, he.symm⟩)
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          rcases Finset.mem_insert.mp hv with hv | hv
          · exact hv.symm
          · have hne : v ≠ i := fun h => hi (h ▸ hv)
            exact (hApart v hv (by simpa [next, Function.update_of_ne hne] using hSame)).elim
        · rcases Finset.mem_insert.mp hv with hv | hv
          · subst v
            have hne : u ≠ i := fun h => hi (h ▸ hu)
            exact (hApart u hu (by simpa [next, Function.update_of_ne hne] using hSame.symm)).elim
          · have hU : u ≠ i := fun h => hi (h ▸ hu)
            have hV : v ≠ i := fun h => hi (h ▸ hv)
            exact hInj hu hv (by simpa [next, Function.update_of_ne hU, Function.update_of_ne hV] using hSame)
      · intro u hu
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          simpa [next] using hp
        · have hne : u ≠ i := fun h => hi (h ▸ hu)
          simpa [next, Function.update_of_ne hne] using hLocal u hu
  obtain ⟨q, hInj, hLocal⟩ := build Finset.univ
  exact ⟨q, (fun _ _ h => hInj (Finset.mem_univ _) (Finset.mem_univ _) h),
    fun i => hLocal i (Finset.mem_univ _)⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_nativeWideLeadRoomFamily_avoiding_p2mProof_8b456f3d161a := @ContinuousRectangleTilings.exists_nativeWideLeadRoomFamily_avoiding_p2mProof_8b456f3d161a

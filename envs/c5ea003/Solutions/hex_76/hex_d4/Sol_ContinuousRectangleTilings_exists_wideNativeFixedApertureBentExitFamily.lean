-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_wideNativeFixedApertureBentExitFamily
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:29:01.861922+00:00
-- url     : https://prove2.me/submissions/f4f71e32-de46-4bc9-acbe-7d98d92f4bc0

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
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_17.hex_e0.Thm_ContinuousRectangleTilings_exists_wideNativeFixedApertureBentExit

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

/-! Fixed transverse F/G apertures with independent longitudinal escape budgets. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton



/-- Each native exit retains a fat buffer at both edges of its aperture.
Only the longitudinal span depends on the number of forbidden labels.
The two local exits of a node use distinct literal vertical bands. -/
theorem exists_fixedApertureStackedExit (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ)
    (s : Fin 3 → Bool) (axis : Fin 3) (T fat minSpan extra : ℕ) (hT : 0 < T)
    (banned : Finset ℤ)
    (hBudget : minSpan + (banned.card + 1) * (4 * T) + 3 * T ≤ extra)
    (hFit : ∀ j ≠ axis, openCornerNativeOffset T fat axis j + 7 * T + fat ≤ f j) :
    ∃ E : StackedPhysicalExit T minSpan extra F f L s axis,
      E.site axis ∉ banned ∧
      E.span < minSpan + (banned.card + 1) * (4 * T) ∧
      ∀ j ≠ axis, openCornerNativeOffset T fat axis j ≤ E.offset j ∧
        E.offset j < openCornerNativeOffset T fat axis j + 4 * T ∧ E.offset j + 3 * T + fat ≤ f j := by
  classical
  let a := openCornerAnchor F s
  let cut : ℤ := openCornerReach f L axis
  let b : Site 3 := fun j => if j = axis then (if s axis then a axis - cut else a axis + cut) else a j
  let m (j : Fin 3) := if j = axis then minSpan else openCornerNativeOffset T fat axis j
  let used (j : Fin 3) := if j = axis then banned else ∅
  choose offset site hMin hMax hSafe hLevel using
    fun j => exists_gridAlignedOrientedInterval_avoiding (b j) (s j) T (m j) hT (used j)
  have hSpanLower : minSpan ≤ offset axis := by simpa [m] using hMin axis
  have hSpanUpper : offset axis < minSpan + (banned.card + 1) * (4 * T) := by
    simpa [m, used] using hMax axis
  have hAperture (j : Fin 3) (hj : j ≠ axis) :
      openCornerNativeOffset T fat axis j ≤ offset j ∧
        offset j < openCornerNativeOffset T fat axis j + 4 * T ∧ offset j + 3 * T + fat ≤ f j := by
    have hlo : openCornerNativeOffset T fat axis j ≤ offset j := by simpa [m, hj] using hMin j
    have hhi : offset j < openCornerNativeOffset T fat axis j + 4 * T := by simpa [m, used, hj] using hMax j
    have hBounds := hFit j hj
    exact ⟨hlo, hhi, by omega⟩
  let E : StackedPhysicalExit T minSpan extra F f L s axis :=
    ⟨offset, site, offset axis, hSpanLower, by omega, fun j hj => by have := (hAperture j hj).2.2; omega, by
      constructor
      · have hx := hLevel axis
        dsimp only [b] at hx
        cases hs : s axis <;>
          simp [a, cut, hs, openCornerGridExitLink, openCornerBox, placedGridRoom] at hx ⊢ <;> omega
      · intro j hj
        have hx := hLevel j
        dsimp only [b] at hx
        simp only [if_neg hj] at hx
        have hWidth : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
        cases hs : s j <;>
          simp [a, openCornerGridExitLink, openCornerBox, placedGridRoom, placedGridCore,
            openCornerExitOffset, hs, hj, hWidth] at hx ⊢ <;> omega⟩
  exact ⟨E, by simpa [E, used] using hSafe axis, hSpanUpper, hAperture⟩















end ContinuousRectangleTilings

end

/-! Allocate a finite family of widened exits on distinct late comb labels. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- The complete finite family keeps count-independent transverse
apertures. Its outward travel budget is sufficient to hit one common
late phase and avoid both previous labels and every fixed exclusion. -/
theorem exists_wideNativeFixedApertureBentExitFamily_p2mProof_b6a954ce8b82 {I : Type} [Fintype I]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra enlargement banBound : ℕ)
    (F : I → HalfOpenLatticeBox 3) (f L : I → Fin 3 → ℕ) (s : I → Fin 3 → Bool)
    (axis : I → Fin 3) (cut : I → ℤ)
    (hT : 0 < T) (hBanned : ∀ j, (banned j).card ≤ banBound)
    (hAxis : ∀ t, axis t ≠ 2)
    (hFit : ∀ t j, j ≠ axis t → openCornerNativeOffset T pad (axis t) j + 7 * T + pad ≤ f t j)
    (hCut : ∀ t, (f t (openCornerTurnAxis (axis t)) : ℤ) ≤ cut t)
    (hBudget : minSpan + (banBound + Fintype.card I + 1) *
      (4 * wideNativeGridScale T enlargement) + 3 * T ≤ extra) :
    let count := (banBound + Fintype.card I + 1) * (8 * enlargement + 1)
    let J := Fin (count + Fintype.card I)
    ∃ X : ∀ t, FixedApertureBentExit J banned T pad minSpan turnMargin extra (F t) (f t) (L t) (s t) (axis t) (cut t),
      ∃ coarse : I → Site 3,
        (∀ t j, j ≠ (2 : Fin 3) → (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧
          (X t).far j ∉ banned j) ∧
        ∀ j ≠ (2 : Fin 3), Function.Injective (fun t => coarse t j) := by
  classical
  intro count J
  let Local (t : I) := FixedApertureBentExit J banned T pad minSpan turnMargin extra
    (F t) (f t) (L t) (s t) (axis t) (cut t)
  have place (t : I) (used : Fin 3 → Finset ℤ) (hUsed : ∀ j, (used j).card ≤ Fintype.card I) :
      ∃ (X : Local t) (coarse : Site 3),
        ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j ∪ used j := by
    let Ban (j : Fin 3) := banned j ∪ used j
    have hCard (j : Fin 3) : (Ban j).card ≤ (banned j).card + Fintype.card I :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (hUsed j) _)
    have hCount (j : Fin 3) : (Ban j).card + 1 ≤ banBound + Fintype.card I + 1 :=
      Nat.add_le_add_right ((hCard j).trans (Nat.add_le_add_right (hBanned j) _)) _
    have hSlots (j : Fin 3) (_hj : j ≠ 2) :
        ((Ban j).card + 1) * (8 * enlargement + 1) ≤ (Ban j).card + Fintype.card (Fin count) + 1 := by
      have h := Nat.mul_le_mul_right (8 * enlargement + 1) (hCount j)
      rw [Fintype.card_fin]
      change _ ≤ (Ban j).card + count + 1
      omega
    have hBudget' : minSpan + ((Ban (axis t)).card + 1) * (4 * wideNativeGridScale T enlargement) + 3 * T ≤ extra := by
      have h := Nat.mul_le_mul_right (4 * wideNativeGridScale T enlargement) (hCount (axis t))
      exact (Nat.add_le_add_right (Nat.add_le_add_left h _) _).trans hBudget
    obtain ⟨old, _, _, hOld⟩ := exists_fixedApertureStackedExit (F t) (f t) (L t) (s t)
      (axis t) T pad minSpan (minSpan + 4 * T + 3 * T) hT ∅ (by simp) (hFit t)
    obtain ⟨Y, coarse, _, hY⟩ := exists_wideNativeFixedApertureBentExit (J := Fin count)
      Ban T pad minSpan turnMargin extra enlargement (F t) (f t) (L t) (s t) (axis t) (cut t)
      old hT (hAxis t) hOld (hCut t) hSlots hBudget'
    have hFinish (j : Fin 3) : (Ban j).card + Fintype.card (Fin count) + 1 ≤
        (banned j).card + Fintype.card J + 1 := by
      change _ ≤ (banned j).card + Fintype.card (Fin (count + Fintype.card I)) + 1
      simp only [Fintype.card_fin]
      have h := hCard j
      omega
    have tighten (j : Fin 3) (m : ℕ) :
        m + ((Ban j).card + Fintype.card (Fin count) + 1) * (4 * T) ≤
          m + ((banned j).card + Fintype.card J + 1) * (4 * T) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (hFinish j)) _
    let X : Local t :=
      ⟨Y.native, Y.far, Y.turn, Y.transverse, Y.same,
        Y.span_lt.trans_le (tighten _ _), Y.turn_min, Y.turn_lt.trans_le (tighten _ _),
        Y.turn_plane, Y.turn_width⟩
    exact ⟨X, coarse, hY⟩
  have build (S : Finset I) : ∃ (X : ∀ t, Local t) (coarse : I → Site 3),
      (∀ t ∈ S, ∀ j ≠ (2 : Fin 3),
        (X t).far j = wideNativeFineLabel enlargement (coarse t j) ∧ (X t).far j ∉ banned j) ∧
      (∀ j ≠ (2 : Fin 3), (S : Set I).InjOn (fun t => (X t).far j)) := by
    induction S using Finset.induction_on with
    | empty =>
      have h0 (t : I) : Nonempty (Local t) := by
        obtain ⟨Y, _, _⟩ := place t (fun _ => ∅) (by simp)
        exact ⟨Y⟩
      exact ⟨fun t => Classical.choice (h0 t), fun _ => 0, by simp, by simp⟩
    | @insert t S ht ih =>
      obtain ⟨X, coarse, hSafe, hInj⟩ := ih
      let used (j : Fin 3) := S.image (fun u => (X u).far j)
      have hUsed (j : Fin 3) : (used j).card ≤ Fintype.card I :=
        Finset.card_image_le.trans (Finset.card_le_univ S)
      obtain ⟨Y, c, hY⟩ := place t used hUsed
      let next := Function.update X t Y
      let coarse' := Function.update coarse t c
      have hNew (j : Fin 3) (hj : j ≠ 2) :
          Y.far j = wideNativeFineLabel enlargement (c j) ∧ Y.far j ∉ banned j :=
        ⟨(hY j hj).1, fun h => (hY j hj).2 (Finset.mem_union_left _ h)⟩
      refine ⟨next, coarse', ?_, ?_⟩
      · intro u hu j hj
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simpa [next, coarse'] using hNew j hj
        · have he : u ≠ t := fun h => ht (h ▸ hu)
          simpa [next, coarse', Function.update_of_ne he] using hSafe u hu j hj
      · intro j hj u hu v hv hSame
        change u ∈ insert t S at hu
        change v ∈ insert t S at hv
        have hApart (w : I) (hw : w ∈ S) : Y.far j ≠ (X w).far j := by
          intro he
          exact (hY j hj).2 (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨w, hw, he.symm⟩))
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          rcases Finset.mem_insert.mp hv with hv | hv
          · exact hv.symm
          · have he : v ≠ t := fun h => ht (h ▸ hv)
            exact (hApart v hv (by simpa [next, Function.update_of_ne he] using hSame)).elim
        · rcases Finset.mem_insert.mp hv with hv | hv
          · subst v
            have he : u ≠ t := fun h => ht (h ▸ hu)
            exact (hApart u hu (by simpa [next, Function.update_of_ne he] using hSame.symm)).elim
          · have he : u ≠ t := fun h => ht (h ▸ hu)
            have hf : v ≠ t := fun h => ht (h ▸ hv)
            exact hInj j hj hu hv (by simpa [next, Function.update_of_ne he, Function.update_of_ne hf] using hSame)
  obtain ⟨X, coarse, hSafe, hInj⟩ := build Finset.univ
  refine ⟨X, coarse, fun t => hSafe t (Finset.mem_univ _), ?_⟩
  intro j hj u v hSame
  apply hInj j hj (Finset.mem_univ _) (Finset.mem_univ _)
  change (X u).far j = (X v).far j
  change coarse u j = coarse v j at hSame
  rw [(hSafe u (Finset.mem_univ _) j hj).1, (hSafe v (Finset.mem_univ _) j hj).1, hSame]

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_wideNativeFixedApertureBentExitFamily_p2mProof_b6a954ce8b82 := @ContinuousRectangleTilings.exists_wideNativeFixedApertureBentExitFamily_p2mProof_b6a954ce8b82

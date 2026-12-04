-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_wideNativeFixedApertureBentExit
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:12:03.308859+00:00
-- url     : https://prove2.me/submissions/c75dac45-4f4b-4785-afac-01e1f8730d46

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_50.hex_65.Def_RectangleTilingsWideNativeGridPhase
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_28.hex_69.Thm_ContinuousRectangleTilings_exists_wideNativeFineRoom_outward_avoiding

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton





theorem openCornerTurnAxis_ne_vertical (i : Fin 3) : openCornerTurnAxis i ≠ 2 := by
  fin_cases i <;> decide

theorem horizontal_eq_normal_or_turn {i : Fin 3} (hi : i ≠ 2) {j : Fin 3} (hj : j ≠ 2) :
    j = i ∨ j = openCornerTurnAxis i := by
  fin_cases i <;> fin_cases j <;> simp_all [openCornerTurnAxis]







namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)





end FixedApertureBentExit



end ContinuousRectangleTilings

end

/-! Select actual fixed-aperture exits whose widened rooms land on the late mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

/-- Retain an already chosen native aperture, and choose both
longitudinal labels so that the widened delivery lands on the actual
late comb mesh. The two selected labels avoid the supplied finite
exclusions. Only the outward travel budget uses the late mesh. -/
theorem exists_wideNativeFixedApertureBentExit_p2mProof_268bb79c2a0b {J : Type} [Fintype J]
    (banned : Fin 3 → Finset ℤ) (T pad minSpan turnMargin extra enlargement : ℕ)
    (F : HalfOpenLatticeBox 3) (f L : Fin 3 → ℕ) (s : Fin 3 → Bool) (axis : Fin 3) (cut : ℤ)
    {oldMin oldExtra : ℕ} (old : StackedPhysicalExit T oldMin oldExtra F f L s axis)
    (hT : 0 < T) (hAxis : axis ≠ 2)
    (hFit : ∀ j ≠ axis, openCornerNativeOffset T pad axis j ≤ old.offset j ∧
      old.offset j < openCornerNativeOffset T pad axis j + 4 * T ∧ old.offset j + 3 * T + pad ≤ f j)
    (hCut : (f (openCornerTurnAxis axis) : ℤ) ≤ cut)
    (hSlots : ∀ j ≠ (2 : Fin 3),
      ((banned j).card + 1) * (8 * enlargement + 1) ≤ (banned j).card + Fintype.card J + 1)
    (hBudget : minSpan + ((banned axis).card + 1) * (4 * wideNativeGridScale T enlargement) + 3 * T ≤ extra) :
    ∃ X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut,
      ∃ coarse : Site 3, X.native.offset = old.offset ∧
        ∀ j ≠ (2 : Fin 3), X.far j = wideNativeFineLabel enlargement (coarse j) ∧ X.far j ∉ banned j := by
  let a := openCornerAnchor F s
  let j := openCornerTurnAxis axis
  have hJ : j ≠ axis := openCornerTurnAxis_ne axis
  have hJ2 : j ≠ 2 := openCornerTurnAxis_ne_vertical axis
  let base := if s axis then a axis - (openCornerReach f L axis : ℤ) else a axis + (openCornerReach f L axis : ℤ)
  obtain ⟨p, x, hFree, hLower, hUpper, hX⟩ :=
    exists_wideNativeFineRoom_outward_avoiding T enlargement hT base minSpan (s axis) (banned axis)
  obtain ⟨q, y, hFree', hLower', hUpper', hY⟩ :=
    exists_wideNativeFineRoom_outward_avoiding T enlargement hT
      (if s j then a j - cut else a j + cut) turnMargin (s j) (banned j)
  let site := Function.update old.site axis (wideNativeFineLabel enlargement p)
  let far := Function.update site j (wideNativeFineLabel enlargement q)
  let span := x.toNat
  let turn := y.toNat
  have hx : (span : ℤ) = x := Int.toNat_of_nonneg ((Int.natCast_nonneg minSpan).trans hLower)
  have hy : (turn : ℤ) = y := Int.toNat_of_nonneg ((Int.natCast_nonneg turnMargin).trans hLower')
  have hNatBudget (tag : Fin 3) (minimum value : ℕ) (w : ℤ) (hw : (value : ℤ) = w)
      (h : w < (minimum : ℤ) + (((banned tag).card : ℤ) + 1) * gridPitch (wideNativeGridScale T enlargement)) :
      value < minimum + ((banned tag).card + 1) * (4 * wideNativeGridScale T enlargement) := by
    rw [← hw] at h
    exact_mod_cast (show (value : ℤ) < ((minimum + ((banned tag).card + 1) *
      (4 * wideNativeGridScale T enlargement) : ℕ) : ℤ) by
        push_cast
        simpa only [gridPitch] using h)
  have hSpanB := hNatBudget axis minSpan span x hx hUpper
  have hTurnB := hNatBudget j turnMargin turn y hy hUpper'
  have hSlots' (k : Fin 3) (hk : k ≠ 2) :
      ((banned k).card + 1) * (4 * wideNativeGridScale T enlargement) ≤
        ((banned k).card + Fintype.card J + 1) * (4 * T) := by
    calc
      _ = (((banned k).card + 1) * (8 * enlargement + 1)) * (4 * T) := by
        unfold wideNativeGridScale
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (hSlots k hk)
  have hEnd : if s axis then (placedGridRoom T site).upper axis = base - x
      else (placedGridRoom T site).lower axis = base + x :=
    hX site axis (Function.update_self _ _ _)
  let E : StackedPhysicalExit T minSpan extra F f L s axis :=
    { offset := old.offset
      site := site
      span := span
      span_min := Int.ofNat_le.mp (by rw [hx]; exact hLower)
      span_max := by omega
      transverse := old.transverse
      profile := by
        constructor
        · cases hs : s axis <;>
            simp [base, a, hs, openCornerGridExitLink, openCornerBox, hx] at hEnd ⊢ <;> omega
        · intro k hk
          have ht := old.profile.transverse k hk
          change (placedGridRoom T old.site).lower k = old.outerLink.lower k ∧
            (placedGridRoom T old.site).upper k = old.outerLink.upper k ∧ _ at ht
          cases hs : s k <;> simpa [site, Function.update_of_ne hk, placedGridRoom, placedGridCore,
            StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox, hk, hs] using ht }
  have hTurnPlane : if s j then (placedGridRoom T far).upper j = a j - cut - (turn : ℤ)
      else (placedGridRoom T far).lower j = a j + cut + (turn : ℤ) := by
    have h := hY far j (Function.update_self _ _ _)
    cases hs : s j <;> simp [hs, hy] at h ⊢ <;> omega
  have hWidth : (turnMargin : ℤ) ≤
      (placedGridBend T E.site far j (s j) false).upper j - (placedGridBend T E.site far j (s j) false).lower j := by
    obtain ⟨hl, hu, _, _⟩ := E.profile.transverse j hJ
    have hF : (old.offset j : ℤ) + 3 * (T : ℤ) ≤ f j := by exact_mod_cast old.transverse j hJ
    have hMin : (turnMargin : ℤ) ≤ turn := by rwa [hy]
    have hT3 : ((3 * T : ℕ) : ℤ) = 3 * (T : ℤ) := by push_cast; rfl
    cases hs : s j
    · have hu' : (placedGridRoom T E.site).upper j = a j + ((old.offset j : ℤ) + 3 * (T : ℤ)) := by
        simpa [E, a, openCornerGridExitLink, openCornerBox, hs, hJ, hT3] using hu
      simp only [hs, Bool.false_eq_true, if_false] at hTurnPlane
      simp [placedGridBend, HalfOpenLatticeBox.axisSlab, hu', hTurnPlane]
      dsimp only [j] at hF hCut ⊢
      omega
    · have hl' : (placedGridRoom T E.site).lower j = a j - ((old.offset j : ℤ) + 3 * (T : ℤ)) := by
        simpa [E, a, openCornerGridExitLink, openCornerBox, hs, hJ, hT3] using hl
      simp only [hs, if_true] at hTurnPlane
      simp [placedGridBend, HalfOpenLatticeBox.axisSlab, hl', hTurnPlane]
      dsimp only [j] at hF hCut ⊢
      omega
  let X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut :=
    { native := E
      far := far
      turn := turn
      transverse := hFit
      same := fun k hk => Function.update_of_ne hk _ _
      span_lt := hSpanB.trans_le (Nat.add_le_add_left (hSlots' axis hAxis) _)
      turn_min := Int.ofNat_le.mp (by rw [hy]; exact hLower')
      turn_lt := hTurnB.trans_le (Nat.add_le_add_left (hSlots' j hJ2) _)
      turn_plane := hTurnPlane
      turn_width := hWidth }
  let coarse : Site 3 := fun k => if k = axis then p else q
  refine ⟨X, coarse, rfl, ?_⟩
  intro k hk
  rcases horizontal_eq_normal_or_turn hAxis hk with h | h
  · subst k
    simpa [X, far, site, coarse, Function.update_of_ne hJ.symm] using hFree
  · rw [h]
    change far j = wideNativeFineLabel enlargement (coarse j) ∧ far j ∉ banned j
    simpa [far, coarse, hJ] using hFree'

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_wideNativeFixedApertureBentExit_p2mProof_268bb79c2a0b := @ContinuousRectangleTilings.exists_wideNativeFixedApertureBentExit_p2mProof_268bb79c2a0b

-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedApertureBentExit.trackBoxes_eligible
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:41:12.675513+00:00
-- url     : https://prove2.me/submissions/c208a9c3-e01c-413f-a664-c24d1d0b4026

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e6.hex_50.Def_RectangleTilingsNativeCoreDeliveryChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_70.hex_f5.Def_RectangleTilingsEarlyWallReserveCompression
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Extend the actual chart atlas by its two ambient walls and keep every eligible endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

namespace ContinuousRectangleTilings



theorem EarlyWallReserve.eligibleBox_of_inset {d : ℕ} {A R : HalfOpenLatticeBox d} {reserve : ℤ}
    (h : ∀ j, A.lower j + reserve < R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j < A.upper j - reserve) :
    EligibleBox A R reserve := by
  intro j
  obtain ⟨hl, ho, hu⟩ := h j
  exact ⟨Or.inr (Or.inr ⟨hl, ho.trans_lt hu⟩), Or.inr (Or.inr ⟨hl.trans_le ho, hu⟩)⟩

namespace EarlyWallReserve











end EarlyWallReserve

end ContinuousRectangleTilings

end

/-! Read the actual early track endpoints against both literal outer walls. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem EarlyWallReserve.eligibleBox_of_inwardPlacement (A R B : HalfOpenLatticeBox 3)
    (a : Site 3) (s : Fin 3 → Bool) (reserve : ℤ) (hReserve : 0 ≤ reserve)
    (hNear : ∀ j, if s j then a j = A.upper j ∨ a j < A.upper j - reserve
      else a j = A.lower j ∨ A.lower j + reserve < a j)
    (hFar : ∀ j, if s j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hInside : B.IsNestedIn R)
    (hInward : ∀ j, if s j then B.upper j + reserve < a j else a j + reserve < B.lower j) :
    EligibleBox A B reserve := by
  apply eligibleBox_of_inset
  intro j
  have hn := hNear j
  have hf := hFar j
  have hi := hInside j
  have hs := hInward j
  cases he : s j <;> simp only [he, Bool.false_eq_true, if_true, if_false] at hn hf hs <;>
    rcases hn with hn | hn <;> omega

/-- Every actual early padded elbow component starts strictly inside
the near-wall reserve and stays before the already protected far wall. -/
theorem FixedApertureBentExit.trackBoxes_eligible_p2mProof_f983a84fa8a4
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s axis cut)
    (A R : HalfOpenLatticeBox 3) (reserve : ℤ) (hReserve : 0 ≤ reserve)
    (hPad : reserve < (pad : ℤ)) (hF : ∀ j, reserve < (f j : ℤ)) (hL : ∀ j, f j ≤ L j)
    (hCut : reserve < cut)
    (hNear : ∀ j, let a := openCornerAnchor F s
      if s j then a j = A.upper j ∨ a j < A.upper j - reserve else a j = A.lower j ∨ A.lower j + reserve < a j)
    (hFar : ∀ j, if s j then A.lower j + reserve < R.lower j else R.upper j < A.upper j - reserve)
    (hNest : ∀ k : Fin 4, (X.native.trackBox X.far (openCornerTurnAxis axis) k).IsNestedIn R) :
    ∀ k : Fin 4, EarlyWallReserve.EligibleBox A (X.native.trackBox X.far (openCornerTurnAxis axis) k) reserve := by
  let a := openCornerAnchor F s
  let turn := openCornerTurnAxis axis
  let O := X.native.outerLink
  let N := placedGridRoom T X.native.site
  let Q := placedGridRoom T X.far
  let B := placedGridBend T X.native.site X.far turn (s turn) false
  let inward (H : HalfOpenLatticeBox 3) := ∀ j,
    if s j then H.upper j + reserve < a j else a j + reserve < H.lower j
  have hReach (j : Fin 3) : reserve < (openCornerReach f L j : ℤ) := by
    apply (hF j).trans_le
    apply Int.ofNat_le.mpr
    fin_cases j
    · exact hL 0
    · exact Nat.le_add_left _ _
    · exact hL 2
  have hOuter : inward O := by
    intro j
    by_cases hj : j = axis
    · subst j
      have hr := hReach axis
      cases hs : s axis <;>
        simp [O, a, StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox, hs] <;> omega
    · have hoff := Int.ofNat_le.mpr ((Nat.le_add_right _ _).trans (X.transverse j hj).1 : pad ≤ X.native.offset j)
      cases hs : s j <;>
        simp [O, a, StackedPhysicalExit.outerLink, openCornerGridExitLink, openCornerBox, hs, hj] <;> omega
  have hNative : inward N := by
    intro j
    have ho := hOuter j
    by_cases hj : j = axis
    · subst j
      have he := X.native.profile.end_face
      change (if s axis then N.upper axis = O.lower axis else O.upper axis = N.lower axis) at he
      have hw := (hNest 0 axis).2.1
      change O.lower axis ≤ O.upper axis at hw
      cases hs : s axis <;> simp only [hs, Bool.false_eq_true, if_false, if_true] at he ho ⊢ <;> omega
    · obtain ⟨hl, hu, _, _⟩ := X.native.profile.transverse j hj
      change N.lower j = O.lower j at hl
      change N.upper j = O.upper j at hu
      rwa [hl, hu]
  have hRoom : inward Q := by
    intro j
    by_cases hj : j = turn
    · subst j
      have he := X.turn_plane
      have hn := Int.natCast_nonneg X.turn
      change (if s turn then Q.upper turn = a turn - cut - X.turn
        else Q.lower turn = a turn + cut + X.turn) at he
      cases hs : s turn <;> simp only [hs, Bool.false_eq_true, if_true, if_false] at he ⊢ <;> omega
    · have hSame := X.same j hj
      simpa only [Q, N, placedGridRoom, hSame] using hNative j
  have hBend : inward B := by
    intro j
    have hN := hNative j
    have hQ := hRoom j
    by_cases hj : j = turn
    · subst j
      have hNOrder := (hNest 1 turn).2.1
      have hQOrder := (hNest 3 turn).2.1
      change N.lower turn ≤ N.upper turn at hNOrder
      change Q.lower turn ≤ Q.upper turn at hQOrder
      cases hs : s turn <;>
        simp only [hs, Bool.false_eq_true, if_false, if_true] at hN hQ ⊢ <;>
        simp only [B, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_self, hs,
          Bool.false_eq_true, if_false, if_true] <;>
        (first | change a turn + reserve < N.upper turn | change N.lower turn + reserve < a turn) <;> omega
    · simpa [B, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, N] using hN
  intro k
  apply EarlyWallReserve.eligibleBox_of_inwardPlacement A R _ a s reserve hReserve hNear hFar (hNest k)
  fin_cases k
  · exact hOuter
  · exact hNative
  · exact hBend
  · exact hRoom

end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.FixedApertureBentExit.trackBoxes_eligible_p2mProof_f983a84fa8a4 := @ContinuousRectangleTilings.FixedApertureBentExit.trackBoxes_eligible_p2mProof_f983a84fa8a4

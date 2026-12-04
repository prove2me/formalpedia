-- Prove2me | solution 1 for ContinuousRectangleTilings.FixedApertureBentExit.track_subset_guard
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:01:06.826527+00:00
-- url     : https://prove2.me/submissions/c06fa6c7-9f04-4e9a-8c29-26b9dbc4b428

import Mathlib.Data.Finset.Sort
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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_ac.hex_2c.Def_RectangleTilingsCohortEscapeGuards
import Definitions.hex_40.hex_b0.Def_RectangleTilingsCohortPhysicalPlacement
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_c2.hex_2c.Def_RectangleTilingsStackedCohortPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_b9.hex_f5.Def_RectangleTilingsOpenCornerGridPorts
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_39.hex_5a.Def_RectangleTilingsFixedApertureExits
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_42.hex_84.Def_RectangleTilingsOpenCornerExitLinks
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-! Literal guards for the initial open-corner links and first rooms. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton



/-- The first link and its first room stay within the literal outward
prism. Its extra reach is at most the selected link-span bound plus
one room width, independently of the later private comb. -/
theorem openCorner_exitLinkWithRoom_subset_guard (a : Site 3) (s : Fin 3 → Bool)
    (i : Fin 3) (cut : ℤ) (q width : Fin 3 → ℕ) (p : Site 3) (T span maxSpan : ℕ)
    (hSpan : span ≤ maxSpan) (hFit : ∀ j ≠ i, q j + 3 * T ≤ width j)
    (hProfile : CorridorRoomProfile (openCornerGridExitLink a s i cut q (3 * T) span)
      (openCornerGridExitLink a s i cut (openCornerExitOffset q T) T span)
      (placedGridRoom T p) (placedGridCore T p) i (s i)) :
    (openCornerGridExitLink a s i cut q (3 * T) span).finsetCells ∪
        (placedGridRoom T p).finsetCells ⊆
      (openCornerExitGuard a s i cut width T maxSpan).finsetCells := by
  intro u hu
  rw [openCornerExitGuard, mem_openCornerBox]
  have hs : (span : ℤ) ≤ maxSpan := by exact_mod_cast hSpan
  have hT : (0 : ℤ) ≤ T := Int.natCast_nonneg _
  intro j
  by_cases hj : j = i
  · subst j
    rcases Finset.mem_union.mp hu with hu | hu
    · rw [openCornerGridExitLink, mem_openCornerBox] at hu
      have h := hu i
      simp at h ⊢
      omega
    · have hU := ((placedGridRoom T p).mem_finsetCells_iff u).mp hu i
      have hWidth : (placedGridRoom T p).upper i - (placedGridRoom T p).lower i = 3 * (T : ℤ) := by
        simp only [placedGridRoom]
        omega
      have hEnd := hProfile.end_face
      cases hSide : s i <;>
        simp [openCornerGridExitLink, openCornerCoordinate, openCornerBox, hSide] at hEnd ⊢ <;> omega
  · have hFit' : (q j : ℤ) + 3 * (T : ℤ) ≤ width j := by exact_mod_cast hFit j hj
    have hq : (0 : ℤ) ≤ q j := Int.natCast_nonneg _
    have h' : (q j : ℤ) ≤ openCornerCoordinate a s u j ∧
        openCornerCoordinate a s u j < (q j : ℤ) + 3 * (T : ℤ) := by
      have hSeg : u ∈ (openCornerGridExitLink a s i cut q (3 * T) span).finsetCells ∨
          u ∈ (placedGridRoom T p).finsetCells := Finset.mem_union.mp hu
      rcases hSeg with hU | hU
      · rw [openCornerGridExitLink, mem_openCornerBox] at hU
        simpa [hj] using hU j
      · obtain ⟨hLo, hHi, _, _⟩ := hProfile.transverse j hj
        have h := ((placedGridRoom T p).mem_finsetCells_iff u).mp hU j
        rw [hLo, hHi] at h
        cases hh : s j <;>
          simp [openCornerGridExitLink, openCornerCoordinate, openCornerBox, hh, hj] at h ⊢ <;> omega
    simp only [if_neg hj]
    omega





end ContinuousRectangleTilings

end

/-! Literal clearances for assembling physical F/G terminals and a protected comb. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace ContinuousRectangleTilings

open RectilinearNetworkSkeleton

namespace HalfOpenLatticeBox





end HalfOpenLatticeBox

namespace PrivateCohortComb

variable {n : ℕ} (W : PrivateCohortComb n)

















end PrivateCohortComb













theorem openCornerExitGuard_subset_paddedHull (a : Site 3) (s : Fin 3 → Bool)
    (f L : Fin 3 → ℕ) (axis : Fin 3) (hAxis : axis ≠ 2) (T maxSpan : ℕ)
    (hL : ∀ j, f j ≤ openCornerReach f L j) :
    (openCornerExitGuard a s axis (openCornerReach f L axis) f T maxSpan).finsetCells ⊆
      (openCornerHull a s (openCornerPaddedReach f L (maxSpan + 3 * T))).finsetCells := by
  intro u hu
  simp only [openCornerExitGuard, openCornerHull, mem_openCornerBox] at hu ⊢
  intro j
  specialize hu j
  by_cases hj : j = axis
  · subst j
    simp [openCornerPaddedReach, hAxis, Nat.cast_add, Nat.cast_mul] at hu ⊢
    have ha : (0 : ℤ) ≤ openCornerReach f L axis := Int.natCast_nonneg _
    exact ⟨by omega, by omega⟩
  · simp [hj, openCornerPaddedReach, Nat.cast_add] at hu ⊢
    have hs : (f j : ℤ) ≤ openCornerReach f L j := Int.ofNat_le.mpr (hL j)
    have hp : (0 : ℤ) ≤ ((if j = 2 then 0 else maxSpan + 3 * T : ℕ) : ℤ) := Int.natCast_nonneg _
    exact ⟨hu.1, by omega⟩









end ContinuousRectangleTilings

end

/-! Jointly select private far columns after fixed-width native F/G exits. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings
open RectilinearNetworkSkeleton





theorem openCornerTurnAxis_ne_vertical (i : Fin 3) : openCornerTurnAxis i ≠ 2 := by
  fin_cases i <;> decide









namespace FixedApertureBentExit

variable {I : Type*} [Fintype I] {banned : Fin 3 → Finset ℤ}
  {T fat minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
  {s : Fin 3 → Bool} {axis : Fin 3} {cut : ℤ}
  (X : FixedApertureBentExit I banned T fat minSpan turnMargin extra F f L s axis cut)

/-- The entire bent track stays in the same padded guard as its initial
link when its outward turn fits the remaining tangent span. -/
theorem track_subset_guard_p2mProof_d14833f52aaa (hT : 0 < T) (hAxis : axis ≠ 2)
    (hL : ∀ j, f j ≤ openCornerReach f L j) (hCut : 0 ≤ cut)
    (hTurn : let j := openCornerTurnAxis axis
      cut + X.turn + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra) :
    X.native.bentTrackCells X.far (openCornerTurnAxis axis) ⊆
      (openCornerHull (openCornerAnchor F s) s (openCornerPaddedReach f L extra)).finsetCells := by
  let j := openCornerTurnAxis axis
  let a := openCornerAnchor F s
  let E := X.native
  let G := openCornerHull a s (openCornerPaddedReach f L extra)
  let R₀ := placedGridRoom T E.site
  let R₁ := placedGridRoom T X.far
  let B := placedGridBend T E.site X.far j (s j) false
  have hT' : (0 : ℤ) < T := Int.ofNat_lt.mpr hT
  have hJ : j ≠ 2 := openCornerTurnAxis_ne_vertical _
  have hWire : E.outerLink.finsetCells ∪ R₀.finsetCells ⊆ G.finsetCells := by
    have hb := openCorner_exitLinkWithRoom_subset_guard a s axis (openCornerReach f L axis)
      E.offset f E.site T E.span E.span le_rfl E.transverse E.profile
    have hc := openCornerExitGuard_subset_paddedHull a s f L axis hAxis T E.span hL
    apply (hb.trans hc).trans
    intro u hu
    simp only [G, openCornerHull, mem_openCornerBox] at hu ⊢
    intro k
    refine ⟨(hu k).1, (hu k).2.trans_le ?_⟩
    by_cases hk : k = 2
    · simp [openCornerPaddedReach, hk]
    · have hs : (E.span : ℤ) + 3 * (T : ℤ) ≤ extra := by exact_mod_cast E.span_max
      simp only [openCornerPaddedReach, if_neg hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      omega
  have hR₀pos (k : Fin 3) : R₀.lower k < R₀.upper k := by
    dsimp [R₀, placedGridRoom]
    omega
  have hR₀ : R₀.IsNestedIn G := by
    intro k
    obtain ⟨hl, hu⟩ := HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hR₀pos
      (Finset.subset_union_right.trans hWire) k
    exact ⟨hl, (hR₀pos k).le, hu⟩
  have hR₁pos (k : Fin 3) : R₁.lower k < R₁.upper k := by
    dsimp [R₁, placedGridRoom]
    omega
  have hR₁ : R₁.IsNestedIn G := by
    intro k
    by_cases hk : k = j
    · subst k
      have ht := X.turn_plane
      change cut + (X.turn : ℤ) + 3 * (T : ℤ) ≤ (openCornerReach f L j : ℤ) + extra at hTurn
      have hw : R₁.upper j = R₁.lower j + 3 * (T : ℤ) := rfl
      have ht0 : (0 : ℤ) ≤ X.turn := Int.natCast_nonneg _
      change (if s j then R₁.upper j = a j - cut - X.turn else R₁.lower j = a j + cut + X.turn) at ht
      cases hs : s j <;>
        simp [G, openCornerHull, openCornerBox, openCornerPaddedReach, Nat.cast_add, hs, hJ] at ht ⊢ <;> omega
    · have hl : R₁.lower k = R₀.lower k := by simp [R₁, R₀, E, placedGridRoom, X.same k hk]
      have hu : R₁.upper k = R₀.upper k := by simp [R₁, R₀, E, placedGridRoom, X.same k hk]
      rw [hl, hu]
      exact hR₀ k
  have hB : B.IsNestedIn G := by
    intro k
    by_cases hk : k = j
    · subst k
      have h₁ := hR₀ j
      have h₂ := hR₁ j
      have hw : B.lower j ≤ B.upper j := by
        have h : (turnMargin : ℤ) ≤ B.upper j - B.lower j := X.turn_width
        omega
      refine ⟨?_, hw, ?_⟩
      · cases hs : s j
        · have hB₀ : B.lower j = R₀.upper j := by simp [B, R₀, placedGridBend, HalfOpenLatticeBox.axisSlab, hs]
          rw [hB₀]
          exact h₁.1.trans h₁.2.1
        · have hB₁ : B.lower j = R₁.upper j := by simp [B, R₁, placedGridBend, HalfOpenLatticeBox.axisSlab, hs]
          rw [hB₁]
          exact h₂.1.trans h₂.2.1
      · cases hs : s j
        · have hB₁ : B.upper j = R₁.lower j := by simp [B, R₁, placedGridBend, HalfOpenLatticeBox.axisSlab, hs]
          rw [hB₁]
          exact h₂.2.1.trans h₂.2.2
        · have hB₀ : B.upper j = R₀.lower j := by simp [B, R₀, placedGridBend, HalfOpenLatticeBox.axisSlab, hs]
          rw [hB₀]
          exact h₁.2.1.trans h₁.2.2
    · simpa [B, placedGridBend, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk, R₀] using hR₀ k
  exact Finset.union_subset (Finset.union_subset hWire hB.finsetCells_subset) hR₁.finsetCells_subset



end FixedApertureBentExit



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.FixedApertureBentExit.track_subset_guard_p2mProof_d14833f52aaa := @ContinuousRectangleTilings.FixedApertureBentExit.track_subset_guard_p2mProof_d14833f52aaa

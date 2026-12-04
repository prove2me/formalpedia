-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_windowEnteringContinuingBox
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:25:35.695482+00:00
-- url     : https://prove2.me/submissions/95f9f56e-8a5c-4c0b-9628-4e1032790c64

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem extrudedRegion_sdiff_set (i : Fin 4) (start : ℤ) (length : ℕ) (S T : Finset (Site 3)) :
    extrudedRegion i start length (S \ T) =
      extrudedRegion i start length S \ extrudedRegion i start length T := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_sdiff]
  tauto



end ContinuousRectangleTilings

end

/-! Positive phase extension of literal foreign carriers. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



/-- Two unmodified periodic axes fill the left and right padding
around a literal normal interval. An endpoint may remain fixed. -/
theorem axisSlab_positive_padding_four {P : Finset (Box 4)} (M : ℕ+) (C : ℕ)
    (fill : ∀ (B : HalfOpenLatticeBox 4), (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j : Fin 4, i ≠ j ∧ (M : ℤ) ∣ B.upper i - B.lower i ∧ (M : ℤ) ∣ B.upper j - B.lower j) →
      FiniteRegionTiling P B.finsetCells)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) (lo hi : ℤ)
    (hB : B.lower i ≤ B.upper i) (hLo : lo ≤ B.lower i) (hHi : B.upper i ≤ hi)
    (hL : lo = B.lower i ∨ (C : ℤ) ≤ B.lower i - lo)
    (hU : hi = B.upper i ∨ (C : ℤ) ≤ hi - B.upper i)
    (hWidth : ∀ j ≠ i, (C : ℤ) ≤ B.upper j - B.lower j)
    (hPeriod : ∃ p q : Fin 4, p ≠ q ∧ p ≠ i ∧ q ≠ i ∧
      (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q) :
    FiniteRegionTiling P ((B.axisSlab i lo hi).finsetCells \ B.finsetCells) := by
  let left := B.axisSlab i lo (B.lower i)
  let right := B.axisSlab i (B.upper i) hi
  have hFill (a b : ℤ) (h : a = b ∨ (C : ℤ) ≤ b - a) :
      FiniteRegionTiling P (B.axisSlab i a b).finsetCells := by
    rcases h with rfl | h
    · have he : (B.axisSlab i a a).finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hx' := (B.mem_axisSlab_finsetCells i a a x).mp hx
        exact hx'.2.1.not_ge hx'.1
      rw [he]
      exact FiniteRegionTiling.empty P
    · apply fill
      · intro j
        by_cases hj : j = i
        · subst j
          simpa [HalfOpenLatticeBox.axisSlab] using h
        · simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hWidth j hj
      obtain ⟨p, q, hpq, hpi, hqi, hp, hq⟩ := hPeriod
      exact ⟨p, q, hpq,
        by simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hpi] using hp,
        by simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hqi] using hq⟩
  have hDisj : Disjoint left.finsetCells right.finsetCells := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' := (B.mem_axisSlab_finsetCells i lo (B.lower i) x).mp hx
    have hy' := (B.mem_axisSlab_finsetCells i (B.upper i) hi x).mp hy
    exact hx'.2.1.not_ge (hB.trans hy'.1)
  have hCover : left.finsetCells ∪ right.finsetCells = (B.axisSlab i lo hi).finsetCells \ B.finsetCells := by
    ext x
    simp only [left, right, Finset.mem_union, Finset.mem_sdiff, HalfOpenLatticeBox.mem_axisSlab_finsetCells]
    have hMiddle : x ∈ B.finsetCells ↔ B.lower i ≤ x i ∧ x i < B.upper i ∧
        ∀ j ≠ i, B.lower j ≤ x j ∧ x j < B.upper j := by
      simpa only [HalfOpenLatticeBox.axisSlab_eq_self] using
        B.mem_axisSlab_finsetCells i (B.lower i) (B.upper i) x
    rw [hMiddle]
    constructor
    · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
      · exact ⟨⟨h₁, h₂.trans_le (hB.trans hHi), h₃⟩, fun hh => h₂.not_ge hh.1⟩
      · exact ⟨⟨(hLo.trans hB).trans h₁, h₂, h₃⟩, fun hh => hh.2.1.not_ge h₁⟩
    · rintro ⟨⟨h₁, h₂, h₃⟩, hh⟩
      by_cases hx : x i < B.lower i
      · exact Or.inl ⟨h₁, hx, h₃⟩
      · exact Or.inr ⟨le_of_not_gt (fun h => hh ⟨le_of_not_gt hx, h, h₃⟩), h₂, h₃⟩
  rw [← hCover]
  exact (hFill lo (B.lower i) hL).union (hFill (B.upper i) hi (hU.imp Eq.symm id)) hDisj



end ContinuousRectangleTilings

end

/-! Enter a literal phase window before alignment, including a continuing
carrier initially wholly inside either phase cap. The raw hole stays fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
namespace ContinuousRectangleTilings

private theorem extrudedBox_axisSlab_commute (R : HalfOpenLatticeBox 3) (movie : Fin 4) (time : ℤ) (height : ℕ)
    (j : Fin 3) (lo hi : ℤ) :
    (extrudedBox movie time height R).axisSlab (movie.succAbove j) lo hi =
      extrudedBox movie time height (R.axisSlab j lo hi) := by
  apply HalfOpenLatticeBox.ext <;> funext k
  all_goals
    obtain rfl | ⟨q, rfl⟩ := Fin.eq_self_or_eq_succAbove movie k
    · simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne (Fin.succAbove_ne k j).symm,
        extrudedBox_normal_lower, extrudedBox_normal_upper]
    · by_cases h : q = j
      · subst q
        simp only [HalfOpenLatticeBox.axisSlab, Function.update_self, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
      · have hj : movie.succAbove q ≠ movie.succAbove j := fun he => h (Fin.succAbove_right_injective he)
        simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, Function.update_of_ne hj,
          extrudedBox_transverse_lower, extrudedBox_transverse_upper]

private theorem extruded_axisSlab_positive_rodPadding {P : Finset (Box 4)} (M : ℕ+) (C : ℕ)
    (fill : ∀ (B : HalfOpenLatticeBox 4), (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j : Fin 4, i ≠ j ∧ (M : ℤ) ∣ B.upper i - B.lower i ∧ (M : ℤ) ∣ B.upper j - B.lower j) →
      FiniteRegionTiling P B.finsetCells)
    (R : HalfOpenLatticeBox 3) (movie : Fin 4) (time : ℤ) (height : ℕ)
    (j helper : Fin 3) (lo hi : ℤ) (hne : helper ≠ j)
    (hR : R.lower j ≤ R.upper j) (hLo : lo ≤ R.lower j) (hHi : R.upper j ≤ hi)
    (hL : lo = R.lower j ∨ (C : ℤ) ≤ R.lower j - lo)
    (hU : hi = R.upper j ∨ (C : ℤ) ≤ hi - R.upper j)
    (hWidth : ∀ k ≠ j, (C : ℤ) ≤ R.upper k - R.lower k)
    (hHeight : C ≤ height) (hMovie : (M : ℕ) ∣ height) (hHelper : (M : ℤ) ∣ R.upper helper - R.lower helper) :
    FiniteRegionTiling P (extrudedRegion movie time height ((R.axisSlab j lo hi).finsetCells \ R.finsetCells)) := by
  let B := extrudedBox movie time height R
  let J := movie.succAbove j
  have hLower (k : Fin 3) : B.lower (movie.succAbove k) = R.lower k := extrudedBox_transverse_lower _ _ _ _ _
  have hUpper (k : Fin 3) : B.upper (movie.succAbove k) = R.upper k := extrudedBox_transverse_upper _ _ _ _ _
  have hFat (k : Fin 4) (hk : k ≠ J) : (C : ℤ) ≤ B.upper k - B.lower k := by
    obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove movie k
    · simpa only [B, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left]
        using (Int.ofNat_le.mpr hHeight)
    · rw [hLower, hUpper]
      exact hWidth l (fun he => hk (congrArg movie.succAbove he))
  have hPeriod : ∃ p q : Fin 4, p ≠ q ∧ p ≠ J ∧ q ≠ J ∧
      (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q := by
    refine ⟨movie, movie.succAbove helper, (Fin.succAbove_ne _ _).symm, (Fin.succAbove_ne _ _).symm,
      fun he => hne (Fin.succAbove_right_injective he), ?_, ?_⟩
    · simpa only [B, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left]
        using (Int.natCast_dvd_natCast.mpr hMovie)
    · rwa [hLower, hUpper]
  have hh := axisSlab_positive_padding_four M C fill B J lo hi
    (by rwa [show J = movie.succAbove j from rfl, hLower, hUpper])
    (by rwa [show J = movie.succAbove j from rfl, hLower])
    (by rwa [show J = movie.succAbove j from rfl, hUpper])
    (by rwa [show J = movie.succAbove j from rfl, hLower])
    (by rwa [show J = movie.succAbove j from rfl, hUpper]) hFat hPeriod
  rwa [extrudedRegion_sdiff_set, extrudedRegion_box, extrudedRegion_box, ← extrudedBox_axisSlab_commute]



theorem exists_windowEnteringContinuingBox_p2mProof_bdb0f2167e57 {P : Finset (Box 4)} (M : ℕ+) (cutoff : ℕ)
    (fill : ∀ B : HalfOpenLatticeBox 4, (∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j : Fin 4, i ≠ j ∧ (M : ℤ) ∣ B.upper i - B.lower i ∧
        (M : ℤ) ∣ B.upper j - B.lower j) → FiniteRegionTiling P B.finsetCells)
    (A R : HalfOpenLatticeBox 3) (movie : Fin 4) (target helper : Fin 3)
    (time : ℤ) (height : ℕ) (start finish : ℤ) (step margin capDepth : ℕ)
    (hHelper : helper ≠ target) (hRA : R.IsNestedIn A)
    (hWidth : ∀ j ≠ target, (cutoff : ℤ) ≤ R.upper j - R.lower j)
    (hHeight : cutoff ≤ height) (hMovie : (M : ℕ) ∣ height)
    (hPeriod : (M : ℤ) ∣ R.upper helper - R.lower helper)
    (hStep : 0 < step) (hStepCutoff : cutoff ≤ step) (hStepMargin : margin ≤ step)
    (hStart : A.lower target ≤ start) (hFinish : finish ≤ A.upper target)
    (hWindow : 2 * (step : ℤ) ≤ finish - start)
    (hGapL : R.lower target ≤ start ∨ (margin : ℤ) ≤ R.lower target - start)
    (hGapU : finish ≤ R.upper target ∨ (margin : ℤ) ≤ finish - R.upper target)
    (hDepthL : start - A.lower target ≤ (capDepth : ℤ))
    (hDepthU : A.upper target - finish ≤ (capDepth : ℤ)) :
    ∃ E : HalfOpenLatticeBox 3, R.IsNestedIn E ∧ E.IsNestedIn A ∧
      E.lower target < finish ∧ start < E.upper target ∧
      (E.lower target ≤ start ∨ (margin : ℤ) ≤ E.lower target - start) ∧
      (finish ≤ E.upper target ∨ (margin : ℤ) ≤ finish - E.upper target) ∧
      (E.lower target < start → E.lower target = R.lower target) ∧
      (finish < E.upper target → E.upper target = R.upper target) ∧
      (∀ j ≠ target, E.lower j = R.lower j ∧ E.upper j = R.upper j) ∧
      (∀ j, R.lower j - E.lower j ≤ ((capDepth + step : ℕ) : ℤ) ∧
        E.upper j - R.upper j ≤ ((capDepth + step : ℕ) : ℤ)) ∧
      FiniteRegionTiling P (extrudedRegion movie time height (E.finsetCells \ R.finsetCells)) := by
  classical
  let lo := if finish ≤ R.lower target then finish - (step : ℤ) else R.lower target
  let hi := if R.upper target ≤ start then start + (step : ℤ) else R.upper target
  let E := R.axisSlab target lo hi
  have hs := Int.natCast_pos.mpr hStep
  have hc := Int.ofNat_le.mpr hStepCutoff
  have hm := Int.ofNat_le.mpr hStepMargin
  have hn := hRA target
  have hLo : A.lower target ≤ lo ∧ lo ≤ R.lower target ∧ lo < finish ∧
      (lo = R.lower target ∨ (cutoff : ℤ) ≤ R.lower target - lo) ∧
      (lo ≤ start ∨ (margin : ℤ) ≤ lo - start) ∧
      (lo < start → lo = R.lower target) ∧
      R.lower target - lo ≤ ((capDepth + step : ℕ) : ℤ) := by
    by_cases h : finish ≤ R.lower target
    · simp only [lo, if_pos h]
      push_cast
      exact ⟨by omega, by omega, by omega, Or.inr (by omega), Or.inr (by omega),
        (by intro he; omega), by omega⟩
    · simp only [lo, if_neg h, sub_self]
      exact ⟨hn.1, le_rfl, by omega, Or.inl trivial, hGapL, (fun _ => trivial), by omega⟩
  have hHi : R.upper target ≤ hi ∧ hi ≤ A.upper target ∧ start < hi ∧
      (hi = R.upper target ∨ (cutoff : ℤ) ≤ hi - R.upper target) ∧
      (finish ≤ hi ∨ (margin : ℤ) ≤ finish - hi) ∧
      (finish < hi → hi = R.upper target) ∧
      hi - R.upper target ≤ ((capDepth + step : ℕ) : ℤ) := by
    by_cases h : R.upper target ≤ start
    · simp only [hi, if_pos h]
      push_cast
      exact ⟨by omega, by omega, by omega, Or.inr (by omega), Or.inr (by omega),
        (by intro he; omega), by omega⟩
    · simp only [hi, if_neg h, sub_self]
      exact ⟨le_rfl, hn.2.2, by omega, Or.inl trivial, hGapU, (fun _ => trivial), by omega⟩
  have hInner : R.IsNestedIn E := by
    intro j
    by_cases h : j = target
    · subst j
      simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLo.2.1 (And.intro hn.2.1 hHi.1)
    · simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, le_refl,
        true_and, and_true] using (hRA j).2.1
  have hOuter : E.IsNestedIn A := by
    intro j
    by_cases h : j = target
    · subst j
      simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLo.1 (And.intro (hLo.2.1.trans (hn.2.1.trans hHi.1)) hHi.2.1)
    · simpa only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne h] using hRA j
  have hTang (j : Fin 3) (hj : j ≠ target) : E.lower j = R.lower j ∧ E.upper j = R.upper j := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hEnds : E.lower target = lo ∧ E.upper target = hi := by
    simp only [E, HalfOpenLatticeBox.axisSlab, Function.update_self, and_self]
  refine ⟨E, hInner, hOuter, ?_, ?_, ?_, ?_, ?_, ?_, hTang, ?_, ?_⟩
  · rw [hEnds.1]
    exact hLo.2.2.1
  · rw [hEnds.2]
    exact hHi.2.2.1
  · rw [hEnds.1]
    exact hLo.2.2.2.2.1
  · rw [hEnds.2]
    exact hHi.2.2.2.2.1
  · rw [hEnds.1]
    exact hLo.2.2.2.2.2.1
  · rw [hEnds.2]
    exact hHi.2.2.2.2.2.1
  · intro j
    by_cases h : j = target
    · subst j
      rw [hEnds.1, hEnds.2]
      exact ⟨hLo.2.2.2.2.2.2, hHi.2.2.2.2.2.2⟩
    · rw [(hTang j h).1, (hTang j h).2]
      exact ⟨by omega, by omega⟩
  · exact extruded_axisSlab_positive_rodPadding M cutoff fill R movie time height target helper lo hi
      hHelper hn.2.1 hLo.2.1 hHi.1 hLo.2.2.2.1 hHi.2.2.2.1
      hWidth hHeight hMovie hPeriod

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_windowEnteringContinuingBox_p2mProof_bdb0f2167e57 := @ContinuousRectangleTilings.exists_windowEnteringContinuingBox_p2mProof_bdb0f2167e57

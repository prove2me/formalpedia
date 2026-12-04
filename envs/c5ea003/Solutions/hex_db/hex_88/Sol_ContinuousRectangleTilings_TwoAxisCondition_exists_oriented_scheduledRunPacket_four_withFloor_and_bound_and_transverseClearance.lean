-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_oriented_scheduledRunPacket_four_withFloor_and_bound_and_transverseClearance
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:06:07.92707+00:00
-- url     : https://prove2.me/submissions/29306063-b36a-4f82-b791-1d76b5cf1827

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_40.hex_bd.Def_RectangleTilingsOrientedScheduledRuns
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_8d.hex_9f.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_lower_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance
import Theorems.hex_0c.hex_e1.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_upper_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance
import Theorems.hex_67.hex_de.Thm_ContinuousRectangleTilings_directionalRunWindow_geometry

/-! Literal reservation geometry for the complete family of scheduled runs. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace ContinuousRectangleTilings









theorem directionalRunWindow_in_runBand (A B : HalfOpenLatticeBox 4) (movie : Fin 4)
    (bottom top padding : ℕ) (band : EventInterval)
    (hL : A.lower movie + (bottom : ℤ) ≤ band.lower)
    (hU : band.upper ≤ A.upper movie - (top : ℤ))
    (hLow : if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
      else band.lower + (padding : ℤ) ≤ B.lower movie)
    (hUp : if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
      else B.upper movie + (padding : ℤ) ≤ band.upper) :
    runBandLower A movie bottom band ≤ directionalRunWindowLower A B movie band ∧
      directionalRunWindowUpper A B movie band ≤ runBandUpper A movie top band := by
  constructor
  · by_cases h : B.lower movie = A.lower movie
    · rw [if_pos h] at hLow
      simp [runBandLower, directionalRunWindowLower, hLow, h]
    · rw [directionalRunWindowLower, if_neg h, runBandLower]
      split <;> omega
  · by_cases h : B.upper movie = A.upper movie
    · rw [if_pos h] at hUp
      simp [runBandUpper, directionalRunWindowUpper, hUp, h]
    · rw [directionalRunWindowUpper, if_neg h, runBandUpper]
      split <;> omega









end ContinuousRectangleTilings

end

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_oriented_scheduledRunPacket_four_withFloor_and_bound_and_transverseClearance_p2mProof_71cb1333bfba {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie normal : Fin 4) (hne : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K extra : ℕ, 0 < minimum ∧ floor ≤ minimum ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ basePadding margin bound clearance : ℕ, padding ≤ basePadding →
      basePadding + (M : ℕ) + margin ≤ clearance →
    ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal hne) →
      (∀ j ≠ normal, (bound : ℤ) < A.upper j - A.lower j) →
    ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
    ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
      ∃ R : OrientedScheduledRunPacket P A B movie normal M bottom top
          (bound + 2 * basePadding + (M : ℕ)) a K band forward,
        (∀ p j, j ≠ normal → (R.port p).upper j - (R.port p).lower j ≤ (extra : ℤ)) ∧
        (Pairwise fun p q => (R.port p).SeparatedBy (R.port q) (gapFloor : ℤ)) ∧
        (∀ p j, j ≠ normal → j ≠ movie →
          (gapFloor : ℤ) ≤ (R.port p).lower j - A.lower j ∧
          (gapFloor : ℤ) ≤ A.upper j - (R.port p).upper j) ∧
        (∀ p q j, j ≠ normal → j ≠ movie →
          (R.port p).upper j - (R.port q).lower j ≤ (padding : ℤ)) := by
  obtain ⟨D₁, hD₁, up⟩ := hP.exists_upper_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance movie normal hne
  obtain ⟨D₂, _, down⟩ := hP.exists_lower_directionalRunWrapper_four_withFloor_and_bound_and_transverseClearance movie normal hne
  refine ⟨max D₁ D₂, hD₁.trans_le (le_max_left _ _), fun M hM hThreshold floor => ?_⟩
  obtain ⟨g₁, a₁, K₁, hg₁, hFloor₁, ha₁, up⟩ := up M hM ((le_max_left _ _).trans hThreshold) floor
  obtain ⟨g₂, a₂, K₂, hg₂, hFloor₂, ha₂, down⟩ := down M hM ((le_max_right _ _).trans hThreshold) floor
  let minimum := max g₁ g₂
  let a := min a₁ a₂
  let K := max K₁ K₂
  let extra := 2 * (max a₁ a₂ * (M : ℕ))
  have boundExtra (d : ℕ) (hd : d ≤ max a₁ a₂) : 2 * ((d * (M : ℕ) : ℕ) : ℤ) ≤ (extra : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (M : ℕ) hd)
  have h₁ : g₁ ≤ minimum := le_max_left _ _
  have h₂ : g₂ ≤ minimum := le_max_right _ _
  have hA₁ : (a : ℤ) ≤ a₁ := Int.ofNat_le.mpr (min_le_left _ _)
  have hA₂ : (a : ℤ) ≤ a₂ := Int.ofNat_le.mpr (min_le_right _ _)
  refine ⟨minimum, a, K, extra, hg₁.trans_le h₁, hFloor₁.trans h₁,
    le_min (hFloor₁.trans ha₁) (hFloor₂.trans ha₂), lt_min (hg₁.trans_le ha₁) (hg₂.trans_le ha₂), fun gapFloor => ?_⟩
  obtain ⟨pad₁, up⟩ := up gapFloor
  obtain ⟨pad₂, down⟩ := down gapFloor
  let padding := max pad₁ pad₂
  have hp₁ : pad₁ ≤ padding := le_max_left _ _
  have hp₂ : pad₂ ≤ padding := le_max_right _ _
  refine ⟨padding, ?_⟩
  intro basePadding margin bound clearance hPad hClear A B hGeom hWide bottom top band hStart hEnd hLo hHi forward hAllowed
  let start := directionalRunWindowLower A B movie band
  let finish := directionalRunWindowUpper A B movie band
  obtain ⟨hL, _, _, hU, _, _, _, hWindow⟩ := directionalRunWindow_geometry A B movie normal hne M minimum
    bound clearance bottom top padding band hGeom (hWide movie hne.symm) ⟨hStart, hEnd⟩ hLo hHi
  have hBand := directionalRunWindow_in_runBand A B movie bottom top padding band hStart hEnd hLo hHi
  change runBandLower A movie bottom band ≤ start ∧ finish ≤ runBandUpper A movie top band at hBand
  have hOrd (j : Fin 4) (hj : j ≠ normal) (_ : j ≠ movie) := hWide j hj
  cases forward
  · change B.lower movie ≠ A.lower movie at hAllowed
    have hFront : start + (pad₂ : ℤ) ≤ B.lower movie := by
      have hh := hLo
      rw [if_neg hAllowed] at hh
      change start + (pad₂ : ℤ) ≤ _
      have hs : start = band.lower := if_neg hAllowed
      rw [hs]
      have hp : (pad₂ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₂
      omega
    have hBack : finish = B.upper movie ∨ B.upper movie + (pad₂ : ℤ) ≤ finish := by
      by_cases ht : B.upper movie = A.upper movie
      · exact Or.inl ((show finish = A.upper movie from if_pos ht).trans ht.symm)
      · rw [if_neg ht] at hWindow
        exact Or.inr (by have hp : (pad₂ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₂; omega)
    obtain ⟨W, r, port, hW, hB, hWL, hWU, hNL, hNU, hPer, hWidth, hR, hPort, hPortBound, hProtected, hWall, hSpread,
      hPair, hApart, hSub, hPositive⟩ :=
      down basePadding margin bound clearance (hp₂.trans hPad) hClear A B
        (hGeom.weaken h₂ le_rfl le_rfl) hOrd start finish hL hFront hBack hU
    rw [← hWL, ← hWU] at hBand
    refine ⟨⟨W, r, port, ⟨hW, hB, ⟨hWL, hWU⟩, hBand, ⟨hNL, hNU⟩, hWidth⟩,
      hPer, hR.trans (le_max_right _ _), ?_, hPair, hApart, hSub, hPositive⟩, ?_, hProtected, hWall, ?_⟩
    · intro p
      obtain ⟨hl, hu, ht, hw⟩ := hPort p
      exact ⟨hl, hu, by simpa only [Bool.false_eq_true, if_false, hWL] using ht,
        fun j hj => hA₂.trans (hw j hj)⟩
    · intro p j hj
      have he := boundExtra a₂ (le_max_right _ _)
      exact (hPortBound p j hj).trans he
    · intro p q j hn hm
      exact (hSpread p q j hn hm).trans (Int.ofNat_le.mpr hp₂)
  · change B.upper movie ≠ A.upper movie at hAllowed
    rw [if_neg hAllowed] at hWindow
    have hFront : start = B.lower movie ∨ start + (pad₁ : ℤ) ≤ B.lower movie :=
      hWindow.1.imp id (fun h => by have hp : (pad₁ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₁; omega)
    have hBack : B.upper movie + (pad₁ : ℤ) ≤ finish :=
      by have hp : (pad₁ : ℤ) ≤ padding := Int.ofNat_le.mpr hp₁; omega
    obtain ⟨W, r, port, hW, hB, hWL, hWU, hNL, hNU, hPer, hWidth, hR, hPort, hPortBound, hProtected, hWall, hSpread,
      hPair, hApart, hSub, hPositive⟩ :=
      up basePadding margin bound clearance (hp₁.trans hPad) hClear A B
        (hGeom.weaken h₁ le_rfl le_rfl) hOrd start finish hL hFront hBack hU
    rw [← hWL, ← hWU] at hBand
    refine ⟨⟨W, r, port, ⟨hW, hB, ⟨hWL, hWU⟩, hBand, ⟨hNL, hNU⟩, hWidth⟩,
      hPer, hR.trans (le_max_left _ _), ?_, hPair, hApart, hSub, hPositive⟩, ?_, hProtected, hWall, ?_⟩
    · intro p
      obtain ⟨hl, hu, ht, hw⟩ := hPort p
      exact ⟨hl, hu, by simpa only [if_true, hWU] using ht, fun j hj => hA₁.trans (hw j hj)⟩
    · intro p j hj
      have he := boundExtra a₁ (le_max_left _ _)
      exact (hPortBound p j hj).trans he
    · intro p q j hn hm
      exact (hSpread p q j hn hm).trans (Int.ofNat_le.mpr hp₁)





end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_oriented_scheduledRunPacket_four_withFloor_and_bound_and_transverseClearance_p2mProof_71cb1333bfba := @ContinuousRectangleTilings.TwoAxisCondition.exists_oriented_scheduledRunPacket_four_withFloor_and_bound_and_transverseClearance_p2mProof_71cb1333bfba

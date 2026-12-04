-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_lateBuffered_orientedRunPacket_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T13:16:10.307844+00:00
-- url     : https://prove2.me/submissions/e20608bb-957a-4f72-9446-f3ab95a7f5c5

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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_10.hex_e5.Def_RectangleTilingsNonspanningOrientedRunPackets
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_62.hex_08.Def_RectangleTilingsRunPortSupportGroups
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_40.hex_bd.Def_RectangleTilingsOrientedScheduledRuns
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_db.hex_88.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_oriented_scheduledRunPacket_four_withFloor_and_bound_and_transverseClearance
import Theorems.hex_67.hex_de.Thm_ContinuousRectangleTilings_directionalRunWindow_geometry
import Theorems.hex_cd.hex_2f.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_scheduled_splitUpperRunPacket_four
import Theorems.hex_bd.hex_97.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_scheduled_splitLowerRunPacket_four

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
set_option maxHeartbeats 5000000
noncomputable section
namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_lateBuffered_orientedRunPacket_four_p2mProof_4c872123e0f6
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie normal : Fin 4) (hn : normal ≠ movie) :
    ∃ threshold : ℕ, 0 < threshold ∧
    ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), threshold ≤ (M : ℕ) → ∀ floor : ℕ,
    ∃ minimum a K sideBound : ℕ,
      0 < minimum ∧ floor ≤ minimum ∧ floor ≤ a ∧ 0 < a ∧
    ∀ gapFloor : ℕ, ∃ padding : ℕ,
    ∀ guard buffer : ℕ, 0 < buffer → ∃ baseMinimum : ℕ,
    ∀ basePadding margin bound clearance : ℕ,
      baseMinimum ≤ basePadding → basePadding + (M : ℕ) + margin ≤ clearance →
    ∀ (A B : HalfOpenLatticeBox 4),
      DirectionalHoleAdmissible A B movie M minimum bound clearance (.baseRun normal hn) →
      (∀ j, (bound : ℤ) < A.upper j - A.lower j) →
      2 * (minimum : ℤ) + 4 * (buffer : ℤ) + (M : ℤ) ≤ A.upper normal - A.lower normal →
    ∀ (bottom top : ℕ) (band : EventInterval),
      A.lower movie + (bottom : ℤ) ≤ band.lower → band.upper ≤ A.upper movie - (top : ℤ) →
      (if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
        else band.lower + (padding : ℤ) ≤ B.lower movie) →
      (if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
        else B.upper movie + (padding : ℤ) ≤ band.upper) →
    ∀ forward : Bool, (if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) →
      Nonempty (NonspanningOrientedRunPacket P A B movie normal M bottom top
        (bound + 2 * basePadding + (M : ℕ)) a (2 * K) band forward
        buffer gapFloor guard sideBound padding) := by
  obtain ⟨Dr, hDr, regular⟩ := hP.exists_oriented_scheduledRunPacket_four_withFloor_and_bound_and_transverseClearance movie normal hn
  obtain ⟨Du, _, upper⟩ := hP.exists_uniform_scheduled_splitUpperRunPacket_four movie normal hn
  obtain ⟨Dl, _, lower⟩ := hP.exists_uniform_scheduled_splitLowerRunPacket_four movie normal hn
  refine ⟨max Dr (max Du Dl), hDr.trans_le (le_max_left _ _), fun M hM hD floor => ?_⟩
  obtain ⟨mr, ar, Kr, er, hmr, hfr, hfar, har, regular⟩ := regular M hM ((le_max_left _ _).trans hD) floor
  obtain ⟨mu, au, Ku, hmu, hfu, hmau, upper⟩ := upper M hM ((le_max_left _ _).trans ((le_max_right _ _).trans hD)) floor
  obtain ⟨ml, al, Kl, hml, hfl, hmal, lower⟩ := lower M hM ((le_max_right _ _).trans ((le_max_right _ _).trans hD)) floor
  let minimum := max mr (max mu ml)
  let a := min (max 1 floor) (min ar (min au al))
  let K := max Kr (max Ku Kl)
  let sideBound := max er (2 * (max au al * (M : ℕ)))
  have hmr' : mr ≤ minimum := le_max_left _ _
  have hmu' : mu ≤ minimum := (le_max_left _ _).trans (le_max_right _ _)
  have hml' : ml ≤ minimum := (le_max_right _ _).trans (le_max_right _ _)
  have har' : a ≤ ar := (min_le_right _ _).trans (min_le_left _ _)
  have hau' : a ≤ au := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hal' : a ≤ al := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have haMr : a ≤ mr := (min_le_left _ _).trans (max_le (Nat.succ_le_of_lt hmr) hfr)
  have haMu : a ≤ mu := (min_le_left _ _).trans (max_le (Nat.succ_le_of_lt hmu) hfu)
  have haMl : a ≤ ml := (min_le_left _ _).trans (max_le (Nat.succ_le_of_lt hml) hfl)
  have hKr : Kr ≤ 2 * K := by have h : Kr ≤ K := le_max_left _ _; omega
  have hKu : 2 * Ku ≤ 2 * K := Nat.mul_le_mul_left 2 ((le_max_left _ _).trans (le_max_right _ _))
  have hKl : 2 * Kl ≤ 2 * K := Nat.mul_le_mul_left 2 ((le_max_right _ _).trans (le_max_right _ _))
  have sideUpper (b : ℕ) (hb : b ≤ max au al) :
      2 * ((b * (M : ℕ) : ℕ) : ℤ) ≤ (sideBound : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (M : ℕ) hb)).trans (le_max_right er _)
  refine ⟨minimum, a, K, sideBound, hmr.trans_le hmr', hfr.trans hmr',
    le_min (le_max_right _ _) (le_min hfar (le_min (hfu.trans hmau) (hfl.trans hmal))),
    lt_min (Nat.zero_lt_one.trans_le (le_max_left _ _))
      (lt_min har (lt_min (hmu.trans_le hmau) (hml.trans_le hmal))), fun gapFloor => ?_⟩
  obtain ⟨pr, regular⟩ := regular gapFloor
  obtain ⟨pu, upper⟩ := upper gapFloor
  obtain ⟨pl, lower⟩ := lower gapFloor
  let padding := max pr (max pu pl)
  have hpr : pr ≤ padding := le_max_left _ _
  have hpu : pu ≤ padding := (le_max_left _ _).trans (le_max_right _ _)
  have hpl : pl ≤ padding := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨padding, fun guard buffer hb => ?_⟩
  obtain ⟨bu, upper⟩ := upper guard
  obtain ⟨bl, lower⟩ := lower guard
  let baseMinimum := max padding (max bu bl)
  refine ⟨baseMinimum, ?_⟩
  intro basePadding margin bound clearance hBase hClear A B hGeom hWide hLong bottom top band hStart hEnd hLo hHi forward hAllowed
  have hPad : padding ≤ basePadding := (le_max_left _ _).trans hBase
  have hLoR : if B.lower movie = A.lower movie then band.lower = A.lower movie + (bottom : ℤ)
      else band.lower + (pr : ℤ) ≤ B.lower movie := by
    split_ifs at hLo ⊢ with h
    · exact hLo
    · have hp := Int.ofNat_le.mpr hpr; omega
  have hHiR : if B.upper movie = A.upper movie then band.upper = A.upper movie - (top : ℤ)
      else B.upper movie + (pr : ℤ) ≤ band.upper := by
    split_ifs at hHi ⊢ with h
    · exact hHi
    · have hp := Int.ofNat_le.mpr hpr; omega
  by_cases hNear : ¬ ((buffer : ℤ) ≤ B.lower normal - A.lower normal ∨
      (buffer : ℤ) ≤ A.upper normal - B.upper normal)
  · let start := directionalRunWindowLower A B movie band
    let finish := directionalRunWindowUpper A B movie band
    obtain ⟨hL, _, _, hU, _, _, _, hWindow⟩ := directionalRunWindow_geometry A B movie normal hn M minimum
      bound clearance bottom top padding band hGeom (hWide movie) ⟨hStart, hEnd⟩ hLo hHi
    have hBand := directionalRunWindow_in_runBand A B movie bottom top padding band hStart hEnd hLo hHi
    change runBandLower A movie bottom band ≤ start ∧ finish ≤ runBandUpper A movie top band at hBand
    have hShortLo : B.lower normal - A.lower normal < (buffer : ℤ) :=
      lt_of_not_ge (fun h => hNear (Or.inl h))
    have hShortHi : A.upper normal - B.upper normal < (buffer : ℤ) :=
      lt_of_not_ge (fun h => hNear (Or.inr h))
    have longFor (m : ℕ) (hm : m ≤ minimum) :
        2 * (max (m : ℤ) (buffer : ℤ)) + (M : ℤ) ≤ B.upper normal - B.lower normal := by
      have hmc := Int.ofNat_le.mpr hm
      have hz : (0 : ℤ) ≤ buffer := Int.natCast_nonneg buffer
      have hnz : (0 : ℤ) ≤ minimum := Int.natCast_nonneg minimum
      have hmax : max (m : ℤ) (buffer : ℤ) ≤ (minimum : ℤ) + buffer := max_le (by omega) (by omega)
      omega
    have longUpper := longFor mu hmu'
    have longLower := longFor ml hml'
    cases forward
    · change B.lower movie ≠ A.lower movie at hAllowed
      have hFront : start + (pl : ℤ) ≤ B.lower movie := by
        have hs : start = band.lower := if_neg hAllowed
        rw [hs]
        rw [if_neg hAllowed] at hLo
        have hp := Int.ofNat_le.mpr hpl; omega
      have hBack : finish = B.upper movie ∨ B.upper movie + (pl : ℤ) ≤ finish := by
        by_cases ht : B.upper movie = A.upper movie
        · exact Or.inl ((show finish = A.upper movie from if_pos ht).trans ht.symm)
        · rw [if_neg ht] at hWindow
          exact Or.inr (by have hp := Int.ofNat_le.mpr hpl; have hh := hWindow.2; omega)
      obtain ⟨Q, hPN, hFace, hBuffer, hEnds, hBound, hMinWidth, hMargin, hSep, ⟨G, hG⟩, _⟩ :=
        lower A B bottom top basePadding margin bound clearance buffer band hb
          ((le_max_right _ _).trans ((le_max_right _ _).trans hBase)) hClear
          (hGeom.weaken hml' le_rfl le_rfl) (fun j _ _ => hWide j) longLower
          hL hU hBand.1 hBand.2 hFront hBack
      refine ⟨{ toScheduledRunPortPacket := Q.weaken hal' hKl
                facing := ?_
                normal_positive_periodic := hPN
                normal_width := fun p => (Int.ofNat_le.mpr haMl).trans (hMinWidth p)
                transverse_clearance := hMargin
                normal_buffer := hBuffer
                normal_ends := hEnds
                side_bound := fun p j hj => (hBound p j hj).trans (sideUpper al (le_max_right _ _))
                separated := hSep
                support := G
                support_bound := hG.weaken hpl }⟩
      intro p
      exact (hFace p).trans Q.geometry.movie_window.1.symm
    · change B.upper movie ≠ A.upper movie at hAllowed
      rw [if_neg hAllowed] at hWindow
      have hFront : start = B.lower movie ∨ start + (pu : ℤ) ≤ B.lower movie :=
        hWindow.1.imp id (fun h => by have hp := Int.ofNat_le.mpr hpu; omega)
      have hBack : B.upper movie + (pu : ℤ) ≤ finish := by
        have hf : finish = band.upper := if_neg hAllowed
        rw [hf]
        rw [if_neg hAllowed] at hHi
        have hp := Int.ofNat_le.mpr hpu; omega
      obtain ⟨Q, hPN, hFace, hBuffer, hEnds, hBound, hMinWidth, hMargin, hSep, ⟨G, hG⟩, _⟩ :=
        upper A B bottom top basePadding margin bound clearance buffer band hb
          ((le_max_left _ _).trans ((le_max_right _ _).trans hBase)) hClear
          (hGeom.weaken hmu' le_rfl le_rfl) (fun j _ _ => hWide j) longUpper
          hL hU hBand.1 hBand.2 hFront hBack
      refine ⟨{ toScheduledRunPortPacket := Q.weaken hau' hKu
                facing := ?_
                normal_positive_periodic := hPN
                normal_width := fun p => (Int.ofNat_le.mpr haMu).trans (hMinWidth p)
                transverse_clearance := hMargin
                normal_buffer := hBuffer
                normal_ends := hEnds
                side_bound := fun p j hj => (hBound p j hj).trans (sideUpper au (le_max_left _ _))
                separated := hSep
                support := G
                support_bound := hG.weaken hpu }⟩
      intro p
      exact (hFace p).trans Q.geometry.movie_window.2.symm
  · obtain ⟨R, hBound, hSep, hMargin, hSpread⟩ := regular basePadding margin bound clearance
      (hpr.trans hPad) hClear A B (hGeom.weaken hmr' le_rfl le_rfl)
      (fun j _ => hWide j) bottom top band hStart hEnd hLoR hHiR forward hAllowed
    let G := RunPortSupportGroups.of_common R.port movie normal guard (B.lower normal) (B.upper normal)
      (fun p => ⟨(R.port_geometry p).1, (R.port_geometry p).2.1⟩)
    have hBuffer : (buffer : ℤ) ≤ B.lower normal - A.lower normal ∨
        (buffer : ℤ) ≤ A.upper normal - B.upper normal := not_not.mp hNear
    refine ⟨{ toScheduledRunPortPacket := R.toRunPortPacket.weaken har' hKr
              facing := fun p => (R.port_geometry p).2.2.1
              normal_positive_periodic := ?_
              normal_width := fun p => by
                change (a : ℤ) ≤ (R.port p).upper normal - (R.port p).lower normal
                rw [(R.port_geometry p).1, (R.port_geometry p).2.1]
                exact (Int.ofNat_le.mpr (haMr.trans hmr')).trans (hGeom.minimum_width normal)
              transverse_clearance := hMargin
              normal_buffer := ?_
              normal_ends := fun p => ⟨Or.inl (R.port_geometry p).1, Or.inl (R.port_geometry p).2.1⟩
              side_bound := fun p j hj => (hBound p j hj).trans (Int.ofNat_le.mpr (le_max_left _ _))
              separated := hSep
              support := G
              support_bound := fun p q _ j hj hm => (hSpread p q j hj hm).trans (Int.ofNat_le.mpr hpr) }⟩
    · intro p
      change (R.port p).lower normal < (R.port p).upper normal ∧
        (M : ℤ) ∣ (R.port p).upper normal - (R.port p).lower normal
      rw [(R.port_geometry p).1, (R.port_geometry p).2.1]
      exact ⟨by have hw := hGeom.minimum_width normal; have hp := Int.natCast_pos.mpr (hmr.trans_le hmr'); omega,
        hGeom.side_condition.1⟩
    · intro p
      change (buffer : ℤ) ≤ (R.port p).lower normal - A.lower normal ∨
        (buffer : ℤ) ≤ A.upper normal - (R.port p).upper normal
      rw [(R.port_geometry p).1, (R.port_geometry p).2.1]
      exact hBuffer

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_lateBuffered_orientedRunPacket_four_p2mProof_4c872123e0f6 := @ContinuousRectangleTilings.TwoAxisCondition.exists_lateBuffered_orientedRunPacket_four_p2mProof_4c872123e0f6

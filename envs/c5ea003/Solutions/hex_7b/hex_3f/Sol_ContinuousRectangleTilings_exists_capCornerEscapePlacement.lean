-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_capCornerEscapePlacement
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:41:59.671145+00:00
-- url     : https://prove2.me/submissions/f4da6e13-4d0c-4ca4-928b-e1e6146612d3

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
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_49.hex_1a.Def_RectangleTilingsInsetPhaseCapGrid
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_35.hex_15.Def_RectangleTilingsCapCornerEscapePlacement
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Theorems.hex_f7.hex_9b.Thm_ContinuousRectangleTilings_exists_freePeriodicMovieInterval_with_rightSlack

/-! A reserved periodic interval outside finitely many bounded event bands. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



theorem exists_freePeriodicMovieInterval {ι : Type*}
    (M : ℕ+) (I : Finset ι) (band : ι → EventInterval)
    (start finish : ℤ) (length bound gap : ℕ) (hLength : (M : ℕ) ∣ length)
    (hBound : ∀ p ∈ I, (band p).width ≤ bound)
    (hWide : ((((I.card + 1) * ((length + bound + 2 * gap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start) :
    ∃ start₀ : ℤ,
      start ≤ start₀ ∧ start₀ + (length : ℤ) ≤ finish ∧
      start₀ ≡ start [ZMOD (M : ℤ)] ∧ start₀ + (length : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      ∀ p ∈ I, start₀ + (length : ℤ) + (gap : ℤ) ≤ (band p).lower ∨
        (band p).upper + (gap : ℤ) ≤ start₀ := by
  obtain ⟨lo, hLo, hHi, hPhaseLo, hPhaseHi, hClear⟩ :=
    exists_freePeriodicMovieInterval_with_rightSlack M I band start finish length bound gap hLength hBound hWide
  exact ⟨lo, hLo, by omega, hPhaseLo, hPhaseHi, hClear⟩

end ContinuousRectangleTilings

end

/-! A corner column stays apart from every continuing rod at every normal
height. Each rod retains a guarded transverse coordinate along this corner. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.capCorner_prism_separated_of_transverseWallGuard
    (A R : HalfOpenLatticeBox 3) (C : HalfOpenLatticeBox 2) (own : Fin 3)
    (mesh : ℕ) (clearance gap : ℤ) (start : ℤ) (height : ℕ)
    (hClear : ((3 * mesh : ℕ) : ℤ) + gap ≤ clearance)
    (hCorner : ∀ j : Fin 2,
      (C.lower j = A.lower j.succ ∨ C.upper j = A.upper j.succ) ∧
      C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hGuard : ∀ j ≠ own,
      A.lower j + clearance ≤ R.lower j ∧ R.upper j + clearance ≤ A.upper j) :
    (tailPrismBox start height C).SeparatedBy R gap := by
  have hAvail : ∀ own : Fin 3, ∃ j : Fin 2, j.succ ≠ own := by decide
  obtain ⟨j, hj⟩ := hAvail own
  have h := hGuard j.succ hj
  have hw := (hCorner j).2
  refine ⟨j.succ, ?_⟩
  change C.upper j + gap ≤ R.lower j.succ ∨ R.upper j.succ + gap ≤ C.lower j
  rcases (hCorner j).1 with hs | hs
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem HalfOpenLatticeBox.capWallStrip_prism_separated_of_targetNormal
    (A R : HalfOpenLatticeBox 3) (C : HalfOpenLatticeBox 2) (j : Fin 2)
    (mesh : ℕ) (clearance gap : ℤ) (start : ℤ) (height : ℕ)
    (hClear : ((3 * mesh : ℕ) : ℤ) + gap ≤ clearance)
    (hWall : C.lower j = A.lower j.succ ∨ C.upper j = A.upper j.succ)
    (hWidth : C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hGuard : A.lower j.succ + clearance ≤ R.lower j.succ ∧ R.upper j.succ + clearance ≤ A.upper j.succ) :
    (tailPrismBox start height C).SeparatedBy R gap := by
  refine ⟨j.succ, ?_⟩
  change C.upper j + gap ≤ R.lower j.succ ∨ R.upper j.succ + gap ≤ C.lower j
  rcases hWall with hs | hs
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end ContinuousRectangleTilings

end

/-! A literal corner escape keeps its narrow first column. Only after
entering a free phased normal band does it use a wall strip and a private
transverse strip to reach an actually wide, guarded receiver. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

open TerminalEscapes SparseDetours









theorem capEscapeWallStrip_nested (A C : HalfOpenLatticeBox 2) (x : ℤ) (wide : ℕ)
    (hC : C.IsNestedIn A) (hx : A.lower 0 ≤ x ∧ x + (wide : ℤ) ≤ A.upper 0) :
    (capEscapeWallStrip C x wide).IsNestedIn A := by
  intro j
  have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
  fin_cases j
  · exact ⟨le_min (hC 0).1 hx.1,
      (min_le_right _ _).trans ((show x ≤ x + (wide : ℤ) by omega).trans (le_max_right _ _)),
      max_le (hC 0).2.2 hx.2⟩
  · exact hC 1

theorem capEscapeTurnStrip_nested (A C : HalfOpenLatticeBox 2) (q : Site 2) (wide : ℕ)
    (hC : C.IsNestedIn A) (hq : (square wide q).IsNestedIn A) :
    (capEscapeTurnStrip C q wide).IsNestedIn A := by
  intro j
  fin_cases j
  · exact hq 0
  · exact ⟨le_min (hC 1).1 (hq 1).1,
      (min_le_left _ _).trans ((hC 1).2.1.trans (le_max_left _ _)),
      max_le (hC 1).2.2 (hq 1).2.2⟩

theorem exists_capCornerEscapePlacement_p2mProof_e03dc80cce9f {ι : Type} (I : Finset ι)
    (R : ι → HalfOpenLatticeBox 3) (own : ι → Fin 3)
    (A : HalfOpenLatticeBox 3) (B C : HalfOpenLatticeBox 2)
    (M lateralPeriod : ℕ+) (mesh rodBound N wide bandHeight earlyGap lateGap margin coreBound : ℕ)
    (start finish : ℤ)
    (hCount : I.card ≤ N) (hPeriod : (M : ℕ) ∣ bandHeight)
    (hOrder : ∀ r ∈ I, (R r).lower 0 ≤ (R r).upper 0)
    (hRod : ∀ r ∈ I, ∀ j ≠ own r, (R r).upper j - (R r).lower j ≤ (rodBound : ℤ))
    (hCorner : ∀ j : Fin 2,
      (C.lower j = A.lower j.succ ∨ C.upper j = A.upper j.succ) ∧
      C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hGuard : ∀ r ∈ I, ∀ j ≠ own r,
      A.lower j + ((3 * mesh + earlyGap : ℕ) : ℤ) ≤ (R r).lower j ∧
        (R r).upper j + ((3 * mesh + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hB : B.IsNestedIn (RodPrivateColumns.transverse A))
    (hC : C.IsNestedIn (RodPrivateColumns.transverse A))
    (hBasePhase : ∀ j, B.upper j ≡ B.lower j [ZMOD (lateralPeriod : ℤ)])
    (hWideDiv : (lateralPeriod : ℕ) ∣ wide) (hMarginDiv : (lateralPeriod : ℕ) ∣ margin)
    (hCoreBound : ∀ j, B.lower j - A.lower j.succ ≤ (coreBound : ℤ) ∧
      A.upper j.succ - B.upper j ≤ (coreBound : ℤ))
    (hBRoom : ∀ j, 2 * reach N lateralPeriod rodBound wide lateGap +
      (wide : ℤ) + 2 * (margin : ℤ) ≤ B.upper j - B.lower j)
    (hBandRoom : ((((I.card + 1) * ((bandHeight + rodBound + 2 * lateGap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start)
    (hEarlyLate : earlyGap ≤ lateGap) :
    ∃ (z : ℤ) (q : Site 2),
      start ≤ z ∧ z + (bandHeight : ℤ) ≤ finish ∧
      z ≡ start [ZMOD (M : ℤ)] ∧ z + (bandHeight : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      (∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j ∧
        q j ≡ B.lower j + (margin : ℤ) [ZMOD (lateralPeriod : ℤ)] ∧
        |q j - C.lower j| ≤ reach N lateralPeriod rodBound wide lateGap +
          ((coreBound + 3 * mesh + wide + margin : ℕ) : ℤ)) ∧
      (square wide q).IsNestedIn B ∧
      (capEscapeWallStrip C (q 0) wide).IsNestedIn (RodPrivateColumns.transverse A) ∧
      (capEscapeTurnStrip C q wide).IsNestedIn (RodPrivateColumns.transverse A) ∧
      (∀ r ∈ I, ∀ colStart : ℤ, ∀ colHeight : ℕ,
        (tailPrismBox colStart colHeight C).SeparatedBy (R r) (earlyGap : ℤ)) ∧
      (∀ r ∈ I, (tailPrismBox z bandHeight (capEscapeWallStrip C (q 0) wide)).SeparatedBy (R r) (earlyGap : ℤ)) ∧
      (∀ r ∈ I, (tailPrismBox z bandHeight (capEscapeTurnStrip C q wide)).SeparatedBy (R r) (lateGap : ℤ)) ∧
      (∀ r ∈ I, (tailPrismBox z bandHeight (square wide q)).SeparatedBy (R r) (lateGap : ℤ)) := by
  classical
  let target := I.filter fun r => own r = 0
  let other := I.filter fun r => own r ≠ 0
  let band (r : ι) : EventInterval :=
    if h : (R r).lower 0 ≤ (R r).upper 0 then ⟨(R r).lower 0, (R r).upper 0, h⟩ else EventInterval.point 0
  have hBandBounds (r : ι) (hr : r ∈ I) : (band r).lower = (R r).lower 0 ∧ (band r).upper = (R r).upper 0 := by
    simp [band, dif_pos (hOrder r hr)]
  have hBandBound (r : ι) (hr : r ∈ other) : (band r).width ≤ rodBound := by
    have hp := Finset.mem_filter.mp hr
    have hW := hRod r hp.1 0 (Ne.symm hp.2)
    have hc := (band r).width_cast
    rw [(hBandBounds r hp.1).1, (hBandBounds r hp.1).2] at hc
    omega
  have hCountOther : other.card ≤ I.card := Finset.card_filter_le _ _
  have hBandRoom' : ((((other.card + 1) * ((bandHeight + rodBound + 2 * lateGap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start := by
    exact (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (Nat.add_le_add_right hCountOther 1))).trans hBandRoom
  obtain ⟨z, hZ, hFinish, hZPhase, hEPhase, hNormal⟩ :=
    exists_freePeriodicMovieInterval M other band start finish bandHeight rodBound lateGap hPeriod hBandBound hBandRoom'
  have hReach : 0 ≤ reach N lateralPeriod rodBound wide lateGap := reach_nonneg _ _ _ _ _ lateralPeriod.pos
  have choose (j : Fin 2) : ∃ v : ℤ,
      B.lower j + (margin : ℤ) ≤ v ∧ v + (wide : ℤ) + margin ≤ B.upper j ∧
      v ≡ B.lower j + (margin : ℤ) [ZMOD (lateralPeriod : ℤ)] ∧
      |v - C.lower j| ≤ reach N lateralPeriod rodBound wide lateGap +
        ((coreBound + 3 * mesh + wide + margin : ℕ) : ℤ) ∧
      ∀ r ∈ target, v + (wide : ℤ) + lateGap ≤ (R r).lower j.succ ∨
        (R r).upper j.succ + (lateGap : ℤ) ≤ v := by
    let lo := B.lower j + (margin : ℤ)
    let hi := B.upper j - (wide : ℤ) - margin
    let anchor := if C.lower j = A.lower j.succ then lo else hi
    have hLoHi : lo ≤ hi := by have hw := hBRoom j; dsimp [lo, hi]; omega
    have hAnchor : lo ≤ anchor ∧ anchor ≤ hi := by
      dsimp only [anchor]
      split_ifs <;> exact ⟨by omega, by omega⟩
    have hZeroWide : (wide : ℤ) ≡ 0 [ZMOD (lateralPeriod : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hWideDiv)
    have hZeroMargin : (margin : ℤ) ≡ 0 [ZMOD (lateralPeriod : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hMarginDiv)
    have hAnchorPhase : anchor ≡ lo [ZMOD (lateralPeriod : ℤ)] := by
      dsimp only [anchor]
      split_ifs
      · exact Int.ModEq.refl _
      · have hh := ((hBasePhase j).sub hZeroWide).sub hZeroMargin
        have hl := (Int.ModEq.refl (B.lower j)).add hZeroMargin
        have hh' : hi ≡ B.lower j [ZMOD (lateralPeriod : ℤ)] := by simpa only [hi, sub_zero] using hh
        have hl' : lo ≡ B.lower j [ZMOD (lateralPeriod : ℤ)] := by simpa only [lo, add_zero] using hl
        exact hh'.trans hl'.symm
    obtain ⟨v, hLo, hHi, hNear, hPhase, hClear⟩ := exists_corridor_near target
      (fun r => RodPrivateColumns.transverse (R r)) N lateralPeriod rodBound wide lateGap lateralPeriod.pos j
      ((Finset.card_filter_le _ _).trans hCount)
      (fun r hr => hRod r (Finset.mem_filter.mp hr).1 j.succ (by rw [(Finset.mem_filter.mp hr).2]; exact Fin.succ_ne_zero j))
      lo hi anchor hAnchor (by have hw := hBRoom j; dsimp [lo, hi]; omega)
    have hCornerNear : |anchor - C.lower j| ≤ ((coreBound + 3 * mesh + wide + margin : ℕ) : ℤ) := by
      apply abs_le.mpr
      have hc := hCoreBound j
      have hb := hB j
      have hn := hC j
      change A.lower j.succ ≤ B.lower j ∧ B.lower j ≤ B.upper j ∧ B.upper j ≤ A.upper j.succ at hb
      change A.lower j.succ ≤ C.lower j ∧ C.lower j ≤ C.upper j ∧ C.upper j ≤ A.upper j.succ at hn
      have hw := (hCorner j).2
      have hwm : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
      have hmm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
      have hmesh : (0 : ℤ) ≤ mesh := Int.natCast_nonneg _
      dsimp only [anchor, lo, hi]
      split_ifs with he
      · push_cast at hw ⊢
        omega
      · have hu : C.upper j = A.upper j.succ := (hCorner j).1.resolve_left he
        push_cast at hw ⊢
        omega
    have hNearC : |v - C.lower j| ≤ reach N lateralPeriod rodBound wide lateGap +
        ((coreBound + 3 * mesh + wide + margin : ℕ) : ℤ) :=
      (abs_sub_le v anchor (C.lower j)).trans (add_le_add hNear hCornerNear)
    exact ⟨v, hLo, by dsimp [hi] at hHi; omega, hPhase.trans hAnchorPhase, hNearC, hClear⟩
  choose q hQL hQU hQPhase hQNear hQLate using choose
  have hQInside : (square wide q).IsNestedIn B := by
    intro j
    have hl := hQL j
    have hu := hQU j
    have hm : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
    have hw : (0 : ℤ) ≤ wide := Int.natCast_nonneg _
    change B.lower j ≤ q j ∧ q j ≤ q j + (wide : ℤ) ∧ q j + (wide : ℤ) ≤ B.upper j
    omega
  have hQActual : (square wide q).IsNestedIn (RodPrivateColumns.transverse A) := fun j =>
    ⟨(hB j).1.trans (hQInside j).1, (hQInside j).2.1, (hQInside j).2.2.trans (hB j).2.2⟩
  have hNormalSep (r : ι) (hr : r ∈ I) (hne : own r ≠ 0) :
      z + (bandHeight : ℤ) + lateGap ≤ (R r).lower 0 ∨ (R r).upper 0 + (lateGap : ℤ) ≤ z := by
    simpa only [(hBandBounds r hr).1, (hBandBounds r hr).2] using hNormal r (Finset.mem_filter.mpr ⟨hr, hne⟩)
  have hLateInt : (earlyGap : ℤ) ≤ lateGap := Int.ofNat_le.mpr hEarlyLate
  have hTurn (r : ι) (hr : r ∈ I) :
      (tailPrismBox z bandHeight (capEscapeTurnStrip C q wide)).SeparatedBy (R r) (lateGap : ℤ) := by
    by_cases hn : own r = 0
    · exact ⟨1, hQLate 0 r (Finset.mem_filter.mpr ⟨hr, hn⟩)⟩
    · exact ⟨0, hNormalSep r hr hn⟩
  refine ⟨z, q, hZ, hFinish, hZPhase, hEPhase, fun j => ⟨hQL j, hQU j, hQPhase j, hQNear j⟩,
    hQInside, capEscapeWallStrip_nested _ C (q 0) wide hC ⟨(hQActual 0).1, (hQActual 0).2.2⟩,
    capEscapeTurnStrip_nested _ C q wide hC hQActual, ?_, ?_, hTurn, ?_⟩
  · intro r hr colStart colHeight
    exact A.capCorner_prism_separated_of_transverseWallGuard (R r) C (own r) mesh
      ((3 * mesh + earlyGap : ℕ) : ℤ) earlyGap colStart colHeight (by push_cast; omega) hCorner (hGuard r hr)
  · intro r hr
    by_cases hn : own r = 0
    · apply A.capWallStrip_prism_separated_of_targetNormal (R r) (capEscapeWallStrip C (q 0) wide) 1 mesh
        ((3 * mesh + earlyGap : ℕ) : ℤ) earlyGap z bandHeight (by push_cast; omega)
      · exact (hCorner 1).1
      · exact (hCorner 1).2
      · exact hGuard r hr 2 (by rw [hn]; decide)
    · obtain hs | hs := hNormalSep r hr hn
      · exact ⟨0, Or.inl (by change z + (bandHeight : ℤ) + earlyGap ≤ _; omega)⟩
      · exact ⟨0, Or.inr (by change (R r).upper 0 + (earlyGap : ℤ) ≤ z; omega)⟩
  · intro r hr
    by_cases hn : own r = 0
    · exact ⟨1, hQLate 0 r (Finset.mem_filter.mpr ⟨hr, hn⟩)⟩
    · exact ⟨0, hNormalSep r hr hn⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_capCornerEscapePlacement_p2mProof_e03dc80cce9f := @ContinuousRectangleTilings.exists_capCornerEscapePlacement_p2mProof_e03dc80cce9f

-- Prove2me | solution 1 for ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead.wideNativeRest_positive_charge
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T09:03:06.720478+00:00
-- url     : https://prove2.me/submissions/7dc62720-6cdd-4f52-8bce-f42847a03fd9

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_bf.hex_23.Def_RectangleTilingsCapNeutralNormalClamp
import Definitions.hex_8f.hex_3e.Def_RectangleTilingsWideNativeCapStock
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_2d.hex_49.Def_RectangleTilingsCapLookaheadExtent
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_5d.hex_b1.Def_RectangleTilingsTwoPeriodicCapAnnulus
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Theorems.hex_62.hex_f8.Thm_ContinuousRectangleTilings_TwoAxisCondition_positive_twoPeriodicCapBox_at_annulusCutoff_four

/-! A stationary neutral long box may have an early-size normal gap to
an ambient wall. Fill that gap to the literal wall before the common
late roster. The two periodic transverse lengths stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace ContinuousRectangleTilings

namespace HalfOpenLatticeBox



theorem capNeutralNormalClamp_transverse (B X : HalfOpenLatticeBox 3) (normal j : Fin 3) (reach : ℕ)
    (h : j ≠ normal) : (B.capNeutralNormalClamp X normal reach).lower j = X.lower j ∧
      (B.capNeutralNormalClamp X normal reach).upper j = X.upper j := by
  simp [capNeutralNormalClamp, h]

theorem capNeutralNormalClamp_nested {B X : HalfOpenLatticeBox 3} (h : X.IsNestedIn B)
    (normal : Fin 3) (reach : ℕ) : X.IsNestedIn (B.capNeutralNormalClamp X normal reach) ∧
      (B.capNeutralNormalClamp X normal reach).IsNestedIn B := by
  constructor <;> intro j <;> have hn := h j <;> simp only [capNeutralNormalClamp] <;>
    split <;> split <;> omega



theorem capNeutralNormalClamp_pad (B X : HalfOpenLatticeBox 3) (normal : Fin 3) (reach cutoff : ℕ)
    (h : (X.lower normal = B.lower normal ∨ (cutoff : ℤ) ≤ X.lower normal - B.lower normal) ∧
      (X.upper normal = B.upper normal ∨ (cutoff : ℤ) ≤ B.upper normal - X.upper normal)) :
    ∀ j f, let c := annularGridInterval (B.capNeutralNormalClamp X normal reach) X j (some f)
      c.2 - c.1 = 0 ∨ (cutoff : ℤ) ≤ c.2 - c.1 := by
  intro j f
  rcases eq_or_ne j normal with rfl | hj
  · cases f <;> simp only [annularGridInterval, capNeutralNormalClamp, true_and] <;> split
    · exact h.1.imp_left (by omega)
    · exact Or.inl (sub_self _)
    · exact h.2.imp_left (by omega)
    · exact Or.inl (sub_self _)
  · have he := B.capNeutralNormalClamp_transverse X normal j reach hj
    cases f <;> simp [annularGridInterval, he.1, he.2]



end HalfOpenLatticeBox

end ContinuousRectangleTilings

end

/-! The wide roof reserves the original active columns and the complete
lookahead of absent owners. Regular lookahead prisms are neutral, and an
absent run can use its actual periodic wrapper before late expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  (Y : UpperCapLookahead X T regularGuard lookWidth lookReach)

















theorem wideNativeOriginal_nested {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    (projectedLatticeBox (B p) movie).IsNestedIn (Y.wideNativeBase p) ∧
      (Y.wideNativeBase p).IsNestedIn (projectedLatticeBox A movie) := by
  let hI := Y.wideNativeKeys_subset hp
  have hPhysical : (B p).IsNestedIn (W.physicalBox p) :=
    W.original_nested_physicalBox p (fun j => ((geom p hI).nested j).2.1)
  unfold wideNativeBase
  split_ifs with hc
  · refine ⟨?_, (Y.extent p hc.1).nested⟩
    intro j
    have hp := hPhysical (movie.succAbove j)
    have he := Y.contains_physical p hc.1 j
    have hu := (Y.extent p hc.1).contains j
    exact ⟨hu.1.trans (he.1.trans hp.1), hp.2.1, hp.2.2.trans (he.2.2.trans hu.2.2)⟩
  · exact ⟨fun j => hPhysical (movie.succAbove j),
      fun j => W.physicalBox_nested (fun q hq => (geom q hq).nested) p hI (movie.succAbove j)⟩



theorem wideNativeActive_exact (p : ι) (hp : p ∈ Y.wideActive) :
    Y.wideNativeBase p = projectedLatticeBox (W.physicalBox p) movie := by
  have hn : p ∉ Y.wideCross := fun he => ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp he).2 hp
  simp [wideNativeBase, hn]



theorem wideNativeBase_run {p : ι} (hp : p ∈ Y.wideNativeKeys) (h : (kind p).isBaseRun = true) :
    Y.wideNativeBase p = projectedLatticeBox (W.runFootprint ⟨p, Y.wideNativeKeys_subset hp, h⟩).reserve movie := by
  have hne : (kind p).isBaseRun ≠ false := by rw [h]; decide
  rw [wideNativeBase, if_neg (fun hs => hne hs.2), W.physicalBox_eq_run ⟨p, Y.wideNativeKeys_subset hp, h⟩]
  rfl







theorem wideNativeInner_nested {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    (Y.wideNativeBase p).IsNestedIn (Y.wideNativeInner reach p) ∧
      (Y.wideNativeInner reach p).IsNestedIn (projectedLatticeBox A movie) := by
  have hn := (Y.wideNativeOriginal_nested geom p hp).2
  cases h : kind p with
  | baseRun ax hax =>
    simpa only [wideNativeInner, h] using HalfOpenLatticeBox.capNeutralNormalClamp_nested hn
      (Classical.choose (Fin.exists_succAbove_eq hax)) reach
  | bounded | movieLong =>
    simpa only [wideNativeInner, h] using And.intro
      (show (Y.wideNativeBase p).IsNestedIn (Y.wideNativeBase p) from fun j => ⟨le_rfl, (hn j).2.1, le_rfl⟩) hn

theorem wideNativeInner_fat {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach : ℕ) (p : ι) (hp : p ∈ Y.wideNativeKeys) (j : Fin 3) :
    (minimum : ℤ) ≤ (Y.wideNativeInner reach p).upper j - (Y.wideNativeInner reach p).lower j := by
  have hraw := (geom p (Y.wideNativeKeys_subset hp)).minimum_width (movie.succAbove j)
  change (minimum : ℤ) ≤ (projectedLatticeBox (B p) movie).upper j - (projectedLatticeBox (B p) movie).lower j at hraw
  have ha := (Y.wideNativeOriginal_nested geom p hp).1 j
  have hb := (Y.wideNativeInner_nested geom reach p hp).1 j
  omega



theorem wideNativeInner_neutral {p : ι} (hp : p ∈ Y.wideNativeKeys) (reach : ℕ)
    (hEmit : Y.wideNativeEmits p = false) :
    ∃ i j : Fin 3, i ≠ j ∧ (M : ℤ) ∣ (Y.wideNativeInner reach p).upper i - (Y.wideNativeInner reach p).lower i ∧
      (M : ℤ) ∣ (Y.wideNativeInner reach p).upper j - (Y.wideNativeInner reach p).lower j := by
  cases h : kind p with
  | bounded | movieLong =>
    have hr : (kind p).isBaseRun = false := by simp [h, DirectionalHoleKind.isBaseRun]
    have hc : p ∈ Y.wideCross := by
      rcases Finset.mem_union.mp hp with ha | hc
      · simp [wideNativeEmits, ha, hr] at hEmit
      · exact hc
    rw [wideNativeInner, h, wideNativeBase, if_pos ⟨hc, hr⟩]
    exact (Y.extent p hc).period
  | baseRun ax hax =>
    have hr : (kind p).isBaseRun = true := by simp [h, DirectionalHoleKind.isBaseRun]
    let normal := Classical.choose (Fin.exists_succAbove_eq hax)
    let run : PhysicalRunIndex I kind := ⟨p, Y.wideNativeKeys_subset hp, hr⟩
    rw [wideNativeInner, h]
    let Z := Y.wideNativeBase p
    let F := projectedLatticeBox A movie
    have hPer (j : Fin 3) (hj : j ≠ normal) : (M : ℤ) ∣ (F.capNeutralNormalClamp Z normal reach).upper j -
        (F.capNeutralNormalClamp Z normal reach).lower j := by
      obtain ⟨hl, hu⟩ := F.capNeutralNormalClamp_transverse Z normal j reach hj
      rw [hl, hu]
      change (M : ℤ) ∣ (Y.wideNativeBase p).upper j - (Y.wideNativeBase p).lower j
      rw [Y.wideNativeBase_run hp hr]
      exact (W.runFootprint run).periodic_base (movie.succAbove j) (Fin.succAbove_ne _ _)
    refine ⟨normal.succAbove (0 : Fin 2), normal.succAbove (1 : Fin 2), ?_,
      hPer _ (Fin.succAbove_ne _ _), hPer _ (Fin.succAbove_ne _ _)⟩
    exact fun he => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective he)



theorem wideNativeInner_clampRest {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (reach cutoff : ℕ) (hCut : cutoff ≤ minimum)
    (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    (∀ j f, let z := annularGridInterval (Y.wideNativeInner reach p) (Y.wideNativeBase p) j (some f)
      z.2 - z.1 = 0 ∨ (cutoff : ℤ) ≤ z.2 - z.1) ∧
    (∀ j, (cutoff : ℤ) ≤ (Y.wideNativeBase p).upper j - (Y.wideNativeBase p).lower j) := by
  refine ⟨?_, fun j => ?_⟩
  · cases h : kind p with
    | bounded | movieLong =>
      intro j f
      rw [wideNativeInner, h]
      cases f <;> simp [annularGridInterval]
    | baseRun ax hax =>
      let normal := Classical.choose (Fin.exists_succAbove_eq hax)
      have hNormal : movie.succAbove normal = ax := Classical.choose_spec (Fin.exists_succAbove_eq hax)
      have hRun : (kind p).isBaseRun = true := by simp [h, DirectionalHoleKind.isBaseRun]
      let r : PhysicalRunIndex I kind := ⟨p, Y.wideNativeKeys_subset hp, hRun⟩
      have hAx : (physicalRunAxis r).val = ax := by
        have he := physicalRunAxis_kind r
        change kind p = .baseRun (physicalRunAxis r).val (physicalRunAxis r).property at he
        rw [h] at he
        exact (DirectionalHoleKind.baseRun.inj he).symm
      let D := (W.runFootprint r).reserve
      have hNative := (W.runFootprint r).geometry.normal_exact
      change D.lower (physicalRunAxis r).val = (B p).lower (physicalRunAxis r).val ∧
        D.upper (physicalRunAxis r).val = (B p).upper (physicalRunAxis r).val at hNative
      have hEnd : D.lower ax = (B p).lower ax ∧ D.upper ax = (B p).upper ax := by
        simpa only [hAx] using hNative
      have hb := (geom p (Y.wideNativeKeys_subset hp)).boundary_gaps ax
      have hg : (kind p).requiredGap minimum clearance ax = minimum := by
        simp [DirectionalHoleKind.requiredGap, h, hax]
      rw [hg] at hb
      rw [wideNativeInner, h]
      apply HalfOpenLatticeBox.capNeutralNormalClamp_pad _ _ normal reach cutoff
      rw [Y.wideNativeBase_run hp hRun]
      change ((D.lower (movie.succAbove normal) = A.lower (movie.succAbove normal) ∨
          (cutoff : ℤ) ≤ D.lower (movie.succAbove normal) - A.lower (movie.succAbove normal)) ∧
        (D.upper (movie.succAbove normal) = A.upper (movie.succAbove normal) ∨
          (cutoff : ℤ) ≤ A.upper (movie.succAbove normal) - D.upper (movie.succAbove normal)))
      rw [hNormal, hEnd.1, hEnd.2]
      exact ⟨hb.1.imp_right ((Int.ofNat_le.mpr hCut).trans ·), hb.2.imp_right ((Int.ofNat_le.mpr hCut).trans ·)⟩
  · have hn := (Y.wideNativeOriginal_nested geom p hp).1 j
    have hMin := (geom p (Y.wideNativeKeys_subset hp)).minimum_width (movie.succAbove j)
    change (minimum : ℤ) ≤ (projectedLatticeBox (B p) movie).upper j -
      (projectedLatticeBox (B p) movie).lower j at hMin
    have hh : (cutoff : ℤ) ≤ minimum := Int.ofNat_le.mpr hCut
    omega















theorem wideNativeRest_positive_charge_p2mProof_9f71de6faf1b {minimum bound clearance : ℕ}
    (geom : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M minimum bound clearance (kind p))
    (hP : TwoAxisCondition P) (hM : ∀ Q ∈ P, ∀ j, (Q j : ℕ) ∣ (M : ℕ))
    (reach : ℕ) (start : ℤ) (height : ℕ)
    (hTime : (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose ≤ height)
    (hMin : (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose ≤ minimum)
    (p : ι) (hp : p ∈ Y.wideNativeKeys) :
    let rest := (Y.wideNativeInner reach p).finsetCells \ Y.wideNativeRemoved p
    FiniteRegionTiling P (extrudedRegion movie start height rest) ∧
      finiteRegionCharge (periodPalette M) rest = 0 := by
  let cutoff := (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose
  let F := Y.wideNativeInner reach p
  let D := Y.wideNativeBase p
  let hNest := Y.wideNativeInner_nested geom reach p hp
  have hOrder : ∀ j, F.lower j ≤ F.upper j := fun j => (hNest.2 j).2.1
  have hBase : ∀ j, D.lower j ≤ D.upper j := fun j => (hNest.1 j).2.1
  have hwidth (j : Fin 3) : (cutoff : ℤ) ≤ F.upper j - F.lower j :=
    (Int.ofNat_le.mpr hMin).trans (Y.wideNativeInner_fat geom reach p hp j)
  dsimp only
  by_cases ha : p ∈ Y.wideActive
  · rw [wideNativeRemoved, if_pos ha, ← Y.wideNativeActive_exact p ha]
    cases h : kind p with
    | bounded | movieLong =>
      rw [wideNativeInner, h, Finset.sdiff_self]
      have hEmpty : extrudedRegion movie start height ∅ = ∅ := by
        ext u
        simp [mem_extrudedRegion]
      exact ⟨hEmpty.symm ▸ FiniteRegionTiling.empty P, by simp [finiteRegionCharge]⟩
    | baseRun ax hax =>
      have hr : (kind p).isBaseRun = true := by simp [h, DirectionalHoleKind.isBaseRun]
      let normal := Classical.choose (Fin.exists_succAbove_eq hax)
      let i := normal.succAbove (0 : Fin 2)
      let j := normal.succAbove (1 : Fin 2)
      have hij : i ≠ j := fun he => (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective he)
      have hShort (k : Fin 3) (hk : k ≠ normal) : F.lower k = D.lower k ∧ F.upper k = D.upper k := by
        simp only [F, D, wideNativeInner, h]
        exact HalfOpenLatticeBox.capNeutralNormalClamp_transverse _ _ _ _ reach hk
      have hPer (k : Fin 3) : (M : ℤ) ∣ D.upper k - D.lower k := by
        dsimp only [D]
        rw [Y.wideNativeBase_run hp hr]
        exact (W.runFootprint ⟨p, Y.wideNativeKeys_subset hp, hr⟩).periodic_base (movie.succAbove k) (Fin.succAbove_ne _ _)
      have hAxis (k : Fin 3) (hk : k = i ∨ k = j) : k ≠ normal := by
        rcases hk with rfl | rfl <;> exact Fin.succAbove_ne _ _
      obtain ⟨hPad, hFat⟩ := Y.wideNativeInner_clampRest geom reach cutoff hMin p hp
      refine ⟨(hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose_spec movie start height F D i j
        hTime hij hNest.1 hFat hPad ?_, ?_⟩
      · intro k hk c
        obtain ⟨hl, hu⟩ := hShort k (hAxis k hk)
        cases c with
        | none => exact hPer k
        | some b => cases b <;> simp [annularGridInterval, hl, hu]
      · rw [finiteRegionCharge_sdiff_of_subset _ _ _ hNest.1.finsetCells_subset]
        have hDp := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
          (periodPalette_side_dvd M) D hBase i (hPer i)
        have hFp := (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M
          (periodPalette_side_dvd M) F hOrder i (by rw [(hShort i (Fin.succAbove_ne _ _)).1, (hShort i (Fin.succAbove_ne _ _)).2]; exact hPer i)
        rw [hDp, hFp, sub_self]
  · rw [wideNativeRemoved, if_neg ha, Finset.sdiff_empty]
    have he : Y.wideNativeEmits p = false := by simp [wideNativeEmits, ha]
    obtain ⟨i, j, hij, hi, hj⟩ := Y.wideNativeInner_neutral hp reach he
    exact ⟨hP.positive_twoPeriodicCapBox_at_annulusCutoff_four M hM movie start height F i j hij hTime hwidth hi hj,
      (periodPalette_twoAxisCondition M).finiteRegionCharge_periodicSide_three M (periodPalette_side_dvd M) F hOrder i hi⟩

end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

end

theorem solution : type_of% @ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead.wideNativeRest_positive_charge_p2mProof_9f71de6faf1b := @ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead.wideNativeRest_positive_charge_p2mProof_9f71de6faf1b

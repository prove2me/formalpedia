-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_alignProjectedContinuingPlate_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:46:20.484065+00:00
-- url     : https://prove2.me/submissions/3ce215da-2bac-4a39-8ffb-d32273b57edf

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
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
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

/-! Literal phase padding for the normal supports of processor blocks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_phasePadding_endpoints (M : ℕ) (hM : 0 < M)
    (phase lower upper : ℤ) (gap : ℕ) :
    ∃ a b : ℤ,
      a ≡ phase [ZMOD (M : ℤ)] ∧ b ≡ phase [ZMOD (M : ℤ)] ∧
      lower - (gap : ℤ) - (M : ℤ) < a ∧ a ≤ lower - (gap : ℤ) ∧
      upper + (gap : ℤ) ≤ b ∧ b < upper + (gap : ℤ) + (M : ℤ) := by
  let origin := lower - (gap : ℤ) - (M : ℤ) + 1
  let a := residueLaneStart M origin 0 phase 0
  let b := residueLaneStart M (upper + (gap : ℤ)) 0 phase 0
  have hL := residueLaneStart_spec M hM origin 0 phase 0
  have hR := residueLaneStart_spec M hM (upper + (gap : ℤ)) 0 phase 0
  change origin + (0 : ℤ) * 0 ≤ a ∧ a < origin + (0 : ℤ) * 0 + (M : ℤ) ∧
    a ≡ phase [ZMOD (M : ℤ)] at hL
  change upper + (gap : ℤ) + (0 : ℤ) * 0 ≤ b ∧
    b < upper + (gap : ℤ) + (0 : ℤ) * 0 + (M : ℤ) ∧ b ≡ phase [ZMOD (M : ℤ)] at hR
  dsimp only [origin] at hL
  refine ⟨a, b, hL.2.2, hR.2.2, ?_, ?_, ?_, ?_⟩
  · have := hL.1; omega
  · have := hL.2.1; omega
  · have := hR.1; omega
  · have := hR.2.1; omega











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

/-! Align a reserve on a central period window while keeping its cap portions. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- Align a carrier where it meets the central phase window. Existing
parts that enter an outer cap keep their literal normal endpoints.
Only the central interval needs aligned endpoints after clipping. -/
theorem TwoAxisCondition.exists_uniform_positive_phaseCarrier_acrossCaps_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ (A B : HalfOpenLatticeBox 4) (i : Fin 4) (start finish phase : ℤ),
      A.lower i ≤ start → finish ≤ A.upper i → start ≤ finish →
      start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
      B.IsNestedIn A →
      B.lower i < finish → start < B.upper i →
      (B.lower i ≤ start ∨ (C : ℤ) + (M : ℤ) ≤ B.lower i - start) →
      (finish ≤ B.upper i ∨ (C : ℤ) + (M : ℤ) ≤ finish - B.upper i) →
      (∀ j ≠ i, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∃ p q : Fin 4, p ≠ q ∧ p ≠ i ∧ q ≠ i ∧
        (M : ℤ) ∣ B.upper p - B.lower p ∧ (M : ℤ) ∣ B.upper q - B.lower q) →
      ∃ lo hi : ℤ,
        let E := B.axisSlab i lo hi
        E.IsNestedIn A ∧ B.IsNestedIn E ∧
        max start lo ≡ phase [ZMOD (M : ℤ)] ∧ min finish hi ≡ phase [ZMOD (M : ℤ)] ∧
        (lo < start → lo = B.lower i) ∧ (finish < hi → hi = B.upper i) ∧
        B.lower i - lo < (C : ℤ) + (M : ℤ) ∧ hi - B.upper i < (C : ℤ) + (M : ℤ) ∧
        FiniteRegionTiling P (E.finsetCells \ B.finsetCells) := by
  obtain ⟨C, fill⟩ := exists_uniform_twoPeriodicBoxTiling_threshold_four hP
  refine ⟨C, ?_⟩
  intro M hM A B i start finish phase hStart hFinish hOrdered hs hf hB hMeetL hMeetR hSepL hSepR hWidth hPeriods
  obtain ⟨a, b, ha, hb, ha₁, ha₂, hb₁, hb₂⟩ :=
    exists_phasePadding_endpoints M M.pos phase (B.lower i) (B.upper i) C
  have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
  obtain ⟨lo, hLoA, hLoB, hLoC, hLPhase, hLRead, hLSize⟩ : ∃ lo : ℤ,
      A.lower i ≤ lo ∧ lo ≤ B.lower i ∧ (lo = B.lower i ∨ (C : ℤ) ≤ B.lower i - lo) ∧
      max start lo ≡ phase [ZMOD (M : ℤ)] ∧ (lo < start → lo = B.lower i) ∧
      B.lower i - lo < (C : ℤ) + (M : ℤ) := by
    rcases hSepL with h | h
    · refine ⟨B.lower i, (hB i).1, le_rfl, Or.inl rfl, ?_, fun _ => rfl, by omega⟩
      simpa only [max_eq_left h] using hs
    · have hsa : start ≤ a := by omega
      refine ⟨a, hStart.trans hsa, by omega, Or.inr (by omega), ?_, fun h => (h.not_ge hsa).elim, by omega⟩
      simpa only [max_eq_right hsa] using ha
  obtain ⟨hi, hHiA, hHiB, hHiC, hUPhase, hURead, hUSize⟩ : ∃ hi : ℤ,
      hi ≤ A.upper i ∧ B.upper i ≤ hi ∧ (hi = B.upper i ∨ (C : ℤ) ≤ hi - B.upper i) ∧
      min finish hi ≡ phase [ZMOD (M : ℤ)] ∧ (finish < hi → hi = B.upper i) ∧
      hi - B.upper i < (C : ℤ) + (M : ℤ) := by
    rcases hSepR with h | h
    · refine ⟨B.upper i, (hB i).2.2, le_rfl, Or.inl rfl, ?_, fun _ => rfl, by omega⟩
      simpa only [min_eq_left h] using hf
    · have hbf : b ≤ finish := by omega
      refine ⟨b, hbf.trans hFinish, by omega, Or.inr (by omega), ?_, fun h => (h.not_ge hbf).elim, by omega⟩
      simpa only [min_eq_right hbf] using hb
  refine ⟨lo, hi, ?_, ?_, hLPhase, hUPhase, hLRead, hURead, hLSize, hUSize, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [HalfOpenLatticeBox.axisSlab] using
        And.intro hLoA (And.intro (hLoB.trans ((hB i).2.1.trans hHiB)) hHiA)
    · simpa [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using hB j
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [HalfOpenLatticeBox.axisSlab] using And.intro hLoB (And.intro (hB i).2.1 hHiB)
    · simp [HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, (hB j).2.1]
  · exact axisSlab_positive_padding_four M C (fill M hM) B i lo hi (hB i).2.1 hLoB hHiB hLoC hHiC hWidth hPeriods



end ContinuousRectangleTilings

end

/-! Align the actual stationary carrier using its already periodic
movie interval and a perpendicular periodic side from positive padding. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.exists_uniform_alignProjectedContinuingPlate_four_p2mProof_5ebdbb8e9cd6 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ (A B : HalfOpenLatticeBox 3) (movie : Fin 4) (axis helper : Fin 3)
      (time : ℤ) (height : ℕ) (start finish phase : ℤ),
      axis ≠ helper → (M : ℕ) ∣ height → C ≤ height →
      ((M : ℤ) ∣ B.upper helper - B.lower helper) →
      (∀ j ≠ axis, (C : ℤ) ≤ B.upper j - B.lower j) →
      B.IsNestedIn A →
      A.lower axis ≤ start → finish ≤ A.upper axis → start ≤ finish →
      start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
      B.lower axis < finish → start < B.upper axis →
      (B.lower axis ≤ start ∨ (C : ℤ) + (M : ℤ) ≤ B.lower axis - start) →
      (finish ≤ B.upper axis ∨ (C : ℤ) + (M : ℤ) ≤ finish - B.upper axis) →
      ∃ E : HalfOpenLatticeBox 3, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        max start (E.lower axis) ≡ phase [ZMOD (M : ℤ)] ∧
        min finish (E.upper axis) ≡ phase [ZMOD (M : ℤ)] ∧
        (E.lower axis < start → E.lower axis = B.lower axis) ∧
        (finish < E.upper axis → E.upper axis = B.upper axis) ∧
        (∀ j ≠ axis, E.lower j = B.lower j ∧ E.upper j = B.upper j) ∧
        (∀ j, B.lower j - E.lower j < (C : ℤ) + (M : ℤ) ∧
          E.upper j - B.upper j < (C : ℤ) + (M : ℤ)) ∧
        FiniteRegionTiling P (extrudedRegion movie time height (E.finsetCells \ B.finsetCells)) := by
  obtain ⟨C, align⟩ := hP.exists_uniform_positive_phaseCarrier_acrossCaps_four
  refine ⟨C, ?_⟩
  intro M hM A B movie axis helper time height start finish phase hAxes hPeriod hHeight hHelper hWidth hBA
    hStart hFinish hOrder hPL hPU hMeetL hMeetU hLo hHi
  let A₄ := extrudedBox movie time height A
  let B₄ := extrudedBox movie time height B
  let target := movie.succAbove axis
  have hT : target ≠ movie := Fin.succAbove_ne _ _
  have hN (j : Fin 3) :
      B₄.lower (movie.succAbove j) = B.lower j ∧ B₄.upper (movie.succAbove j) = B.upper j :=
    ⟨extrudedBox_transverse_lower _ _ _ _ _, extrudedBox_transverse_upper _ _ _ _ _⟩
  have hA (j : Fin 3) :
      A₄.lower (movie.succAbove j) = A.lower j ∧ A₄.upper (movie.succAbove j) = A.upper j :=
    ⟨extrudedBox_transverse_lower _ _ _ _ _, extrudedBox_transverse_upper _ _ _ _ _⟩
  have hNest : B₄.IsNestedIn A₄ := by
    intro j
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simp [A₄, B₄, extrudedBox_normal_lower, extrudedBox_normal_upper]
    · simpa only [(hA k).1, (hA k).2, (hN k).1, (hN k).2] using hBA k
  have hW (j : Fin 4) (hj : j ≠ target) : (C : ℤ) ≤ B₄.upper j - B₄.lower j := by
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
    · simpa only [B₄, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
        (Int.ofNat_le.mpr hHeight)
    · rw [(hN k).1, (hN k).2]
      exact hWidth k (fun h => hj (congrArg movie.succAbove h))
  have hMoviePeriod : (M : ℤ) ∣ B₄.upper movie - B₄.lower movie := by
    simpa only [B₄, extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
      (Int.natCast_dvd_natCast.mpr hPeriod)
  have hHelperPeriod : (M : ℤ) ∣ B₄.upper (movie.succAbove helper) - B₄.lower (movie.succAbove helper) := by
    rwa [(hN helper).1, (hN helper).2]
  have hHelperTarget : movie.succAbove helper ≠ target :=
    fun h => hAxes.symm (Fin.succAbove_right_injective h)
  obtain ⟨lo, hi, hEA, hBE, hLowerP, hUpperP, hLoSame, hHiSame, hLoBound, hHiBound, hFill⟩ :=
    align M hM A₄ B₄ target start finish phase (by rwa [(hA axis).1]) (by rwa [(hA axis).2])
      hOrder hPL hPU hNest (by rwa [(hN axis).1]) (by rwa [(hN axis).2])
      (by rwa [(hN axis).1]) (by rwa [(hN axis).2]) hW
      ⟨movie, movie.succAbove helper, (Fin.succAbove_ne movie helper).symm, hT.symm, hHelperTarget,
        hMoviePeriod, hHelperPeriod⟩
  have hNT : B₄.lower target = B.lower axis ∧ B₄.upper target = B.upper axis := hN axis
  let E := B.axisSlab axis lo hi
  have hEq : B₄.axisSlab target lo hi = extrudedBox movie time height E := by
    apply HalfOpenLatticeBox.ext <;> funext j
    all_goals
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
      · simp [B₄, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hT.symm,
          extrudedBox_normal_lower, extrudedBox_normal_upper]
      · by_cases h : k = axis
        · subst k
          simp [target, E, HalfOpenLatticeBox.axisSlab, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
        · have hk : movie.succAbove k ≠ target := fun he => h (Fin.succAbove_right_injective he)
          simp [E, h, hk, HalfOpenLatticeBox.axisSlab,
            (hN k).1, (hN k).2, extrudedBox_transverse_lower, extrudedBox_transverse_upper]
  rw [hEq] at hEA hBE hFill
  have hAxis : E.lower axis = lo ∧ E.upper axis = hi := by simp [E, HalfOpenLatticeBox.axisSlab]
  have hTrans (j : Fin 3) (hj : j ≠ axis) : E.lower j = B.lower j ∧ E.upper j = B.upper j := by
    simp [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  refine ⟨E, ?_, ?_, hAxis.1.symm ▸ hLowerP, hAxis.2.symm ▸ hUpperP, ?_, ?_, hTrans, ?_, ?_⟩
  · intro j
    simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper, (hA j).1, (hA j).2] using
      hEA (movie.succAbove j)
  · intro j
    simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper, (hN j).1, (hN j).2] using
      hBE (movie.succAbove j)
  · intro h
    rw [hAxis.1] at h ⊢
    exact (hLoSame h).trans hNT.1
  · intro h
    rw [hAxis.2] at h ⊢
    exact (hHiSame h).trans hNT.2
  · intro j
    by_cases hj : j = axis
    · subst j
      rw [hAxis.1, hAxis.2]
      exact ⟨(congrArg (fun x : ℤ => x - lo) hNT.1.symm).trans_lt hLoBound,
        (congrArg (fun x : ℤ => hi - x) hNT.2.symm).trans_lt hHiBound⟩
    · obtain ⟨hl, hu⟩ := hTrans j hj
      have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
      rw [hl, hu, sub_self, sub_self]
      omega
  · rwa [extrudedRegion_sdiff_set, extrudedRegion_box, extrudedRegion_box]



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_alignProjectedContinuingPlate_four_p2mProof_5ebdbb8e9cd6 := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_alignProjectedContinuingPlate_four_p2mProof_5ebdbb8e9cd6

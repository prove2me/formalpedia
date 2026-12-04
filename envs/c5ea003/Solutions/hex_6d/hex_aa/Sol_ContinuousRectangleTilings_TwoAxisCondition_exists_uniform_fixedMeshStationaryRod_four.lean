-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_fixedMeshStationaryRod_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T12:22:58.007559+00:00
-- url     : https://prove2.me/submissions/870e9238-380e-4a87-8bfe-94da8e3fb845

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
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Theorems.hex_fc.hex_9a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_alignProjectedContinuingPlate_four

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

/-! Fixed-mesh, positive enlargements of literal stationary rod footprints. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_fixedMeshRod_axisPadding {d : ℕ} (A R : HalfOpenLatticeBox d)
    (j : Fin d) (phase : ℤ) (mesh pad : ℕ) (hMesh : 0 < mesh) (hR : R.IsNestedIn A)
    (hLower : R.lower j = A.lower j ∨ ((pad + 2 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j)
    (hUpper : R.upper j = A.upper j ∨ ((pad + 2 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j) :
    ∃ lo hi : ℤ, let E := R.axisSlab j lo hi
      R.IsNestedIn E ∧ E.IsNestedIn A ∧
      (lo = R.lower j ∨ (pad : ℤ) ≤ R.lower j - lo) ∧
      (hi = R.upper j ∨ (pad : ℤ) ≤ hi - R.upper j) ∧
      R.lower j - lo < ((pad + mesh : ℕ) : ℤ) ∧ hi - R.upper j < ((pad + mesh : ℕ) : ℤ) ∧
      (if R.lower j = A.lower j then lo = A.lower j
        else lo ≡ phase [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ lo - A.lower j ∧ (pad : ℤ) ≤ A.upper j - lo) ∧
      (if R.upper j = A.upper j then hi = A.upper j
        else hi ≡ phase [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ A.upper j - hi ∧ (pad : ℤ) ≤ hi - A.lower j) := by
  obtain ⟨l, u, hl, hu, hL, hLb, hU, hUb⟩ :=
    exists_phasePadding_endpoints mesh hMesh phase (R.lower j) (R.upper j) pad
  let lo := if R.lower j = A.lower j then R.lower j else l
  let hi := if R.upper j = A.upper j then R.upper j else u
  have hm := Int.natCast_pos.mpr hMesh
  have hp := Int.natCast_nonneg pad
  have hLo : A.lower j ≤ lo ∧ lo ≤ R.lower j ∧ (lo = R.lower j ∨ (pad : ℤ) ≤ R.lower j - lo) ∧
      R.lower j - lo < ((pad + mesh : ℕ) : ℤ) ∧
      (if R.lower j = A.lower j then lo = A.lower j
        else lo ≡ phase [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ lo - A.lower j ∧ (pad : ℤ) ≤ A.upper j - lo) := by
    by_cases h : R.lower j = A.lower j
    · simp only [lo, if_pos h]
      exact ⟨h.ge, le_rfl, Or.inl trivial, by push_cast; omega, h⟩
    · simp only [lo, if_neg h]
      have hg := hLower.resolve_left h
      have hn := hR j
      push_cast at hg ⊢
      exact ⟨by omega, by omega, Or.inr (by omega), by omega, hl, by omega, by omega⟩
  have hHi : hi ≤ A.upper j ∧ R.upper j ≤ hi ∧ (hi = R.upper j ∨ (pad : ℤ) ≤ hi - R.upper j) ∧
      hi - R.upper j < ((pad + mesh : ℕ) : ℤ) ∧
      (if R.upper j = A.upper j then hi = A.upper j
        else hi ≡ phase [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ A.upper j - hi ∧ (pad : ℤ) ≤ hi - A.lower j) := by
    by_cases h : R.upper j = A.upper j
    · simp only [hi, if_pos h]
      exact ⟨h.le, le_rfl, Or.inl trivial, by push_cast; omega, h⟩
    · simp only [hi, if_neg h]
      have hg := hUpper.resolve_left h
      have hn := hR j
      push_cast at hg ⊢
      exact ⟨by omega, by omega, Or.inr (by omega), by omega, hu, by omega, by omega⟩
  refine ⟨lo, hi, ?_, ?_, hLo.2.2.1, hHi.2.2.1, hLo.2.2.2.1, hHi.2.2.2.1, hLo.2.2.2.2, hHi.2.2.2.2⟩
  · intro k
    by_cases h : k = j
    · subst k
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLo.2.1 (And.intro (hR j).2.1 hHi.2.1)
    · simp only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne h, le_refl, true_and, and_true]
      exact (hR k).2.1
  · intro k
    by_cases h : k = j
    · subst k
      simpa only [HalfOpenLatticeBox.axisSlab, Function.update_self] using
        And.intro hLo.1 (And.intro (hLo.2.1.trans ((hR j).2.1.trans hHi.2.1)) hHi.1)
    · simpa only [HalfOpenLatticeBox.axisSlab, Function.update_of_ne h] using hR k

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

private theorem extruded_rodPadding_union {P : Finset (Box 4)} (movie : Fin 4) (time : ℤ) (height : ℕ)
    {U V W : Finset (Site 3)} (hUV : U ⊆ V) (hVW : V ⊆ W)
    (hA : FiniteRegionTiling P (extrudedRegion movie time height (V \ U)))
    (hB : FiniteRegionTiling P (extrudedRegion movie time height (W \ V))) :
    FiniteRegionTiling P (extrudedRegion movie time height (W \ U)) := by
  classical
  have hDisj : Disjoint (V \ U) (W \ V) := Finset.disjoint_left.mpr fun _ hv hw =>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp hv).1
  have hCov : (V \ U) ∪ (W \ V) = W \ U := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hx : x ∈ V
    · simp only [hx, true_and, not_true_eq_false, and_false, or_false]
      exact ⟨fun h => ⟨hVW hx, h⟩, And.right⟩
    · have hu : x ∉ U := fun h => hx (hUV h)
      simp [hx, hu]
  have h := hA.union hB (extrudedRegion_disjoint movie time height hDisj)
  have hAppend : extrudedRegion movie time height (V \ U) ∪ extrudedRegion movie time height (W \ V) =
      extrudedRegion movie time height ((V \ U) ∪ (W \ V)) := by
    ext x
    simp only [Finset.mem_union, mem_extrudedRegion]
    tauto
  rwa [hAppend, hCov] at h

/-- Round one stationary rod onto the common transverse mesh and align its
literal clipped interval in the slice direction. The short helper has room on
both sides. The original periodic direction may meet either physical wall.
The added shell is positively tiled, with a uniform bound on all growth. -/
theorem TwoAxisCondition.exists_uniform_fixedMeshStationaryRod_four_p2mProof_251140e5cef6 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ (mesh : ℕ), 0 < mesh → (M : ℕ) ∣ mesh →
    ∀ (A R : HalfOpenLatticeBox 3) (movie : Fin 4) (own target helper : Fin 3)
      (gridPhase : Site 3) (time : ℤ) (height : ℕ) (start finish phase : ℤ),
    helper ≠ own → helper ≠ target →
    R.IsNestedIn A → (∀ j, (C : ℤ) ≤ R.upper j - R.lower j) →
    (M : ℤ) ∣ R.upper own - R.lower own → C ≤ height → (M : ℕ) ∣ height →
    (∀ j ≠ target,
      (R.lower j = A.lower j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j) ∧
      (R.upper j = A.upper j ∨ ((C + 3 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j)) →
    A.lower helper < R.lower helper → R.upper helper < A.upper helper →
    A.lower target ≤ start → finish ≤ A.upper target → start ≤ finish →
    start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
    R.lower target < finish → start < R.upper target →
    (R.lower target ≤ start ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ R.lower target - start) →
    (finish ≤ R.upper target ∨ ((C + (M : ℕ) : ℕ) : ℤ) ≤ finish - R.upper target) →
    ∃ E : HalfOpenLatticeBox 3, R.IsNestedIn E ∧ E.IsNestedIn A ∧
      max start (E.lower target) ≡ phase [ZMOD (M : ℤ)] ∧
      min finish (E.upper target) ≡ phase [ZMOD (M : ℤ)] ∧
      (E.lower target < start → E.lower target = R.lower target) ∧
      (finish < E.upper target → E.upper target = R.upper target) ∧
      ((M : ℤ) ∣ E.upper helper - E.lower helper) ∧
      (∀ j ≠ target,
        (if R.lower j = A.lower j then E.lower j = A.lower j
          else E.lower j ≡ gridPhase j [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ E.lower j - A.lower j ∧
            (mesh : ℤ) ≤ A.upper j - E.lower j) ∧
        (if R.upper j = A.upper j then E.upper j = A.upper j
          else E.upper j ≡ gridPhase j [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ A.upper j - E.upper j ∧
            (mesh : ℤ) ≤ E.upper j - A.lower j)) ∧
      (∀ j, R.lower j - E.lower j < ((C + 2 * mesh : ℕ) : ℤ) ∧ E.upper j - R.upper j < ((C + 2 * mesh : ℕ) : ℤ)) ∧
      FiniteRegionTiling P (extrudedRegion movie time height (E.finsetCells \ R.finsetCells)) := by
  obtain ⟨p, fill⟩ := exists_uniform_twoPeriodicBoxTiling_threshold_four hP
  obtain ⟨q, align⟩ := hP.exists_uniform_alignProjectedContinuingPlate_four
  let C := max 1 (max p q)
  have hp : p ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hq : q ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, (by decide : 0 < (1 : ℕ)).trans_le (le_max_left _ _), ?_⟩
  intro M hM mesh hMesh hMeshPeriod A R movie own target helper gridPhase time height start finish phase
    hHelperOwn hHelperTarget hRA hWidth hOwn hHeight hMovie hWall hhLo hhUp hStart hFinish hWindow
    hPhaseL hPhaseU hMeetL hMeetU hGapL hGapU
  have hOthers : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ j ≠ a, j = b ∨ j = c := by decide
  obtain ⟨other, hOtherTarget, hOtherHelper, hCover⟩ := hOthers target helper hHelperTarget.symm
  have hMeshM : (M : ℤ) ∣ (mesh : ℤ) := Int.natCast_dvd_natCast.mpr hMeshPeriod
  have hMeshSize : (M : ℕ) ≤ mesh := Nat.le_of_dvd hMesh hMeshPeriod
  have hPad : p ≤ C + mesh := hp.trans (Nat.le_add_right _ _)
  have hMargins (j : Fin 3) (hj : j ≠ target) :
      (R.lower j = A.lower j ∨ ((C + mesh + 2 * mesh : ℕ) : ℤ) ≤ R.lower j - A.lower j) ∧
      (R.upper j = A.upper j ∨ ((C + mesh + 2 * mesh : ℕ) : ℤ) ≤ A.upper j - R.upper j) := by
    simpa only [show C + mesh + 2 * mesh = C + 3 * mesh by omega] using hWall j hj
  obtain ⟨l₁, u₁, hR₁, hA₁, hLower₁, hUpper₁, hGrowthL₁, hGrowthU₁, hPhaseL₁, hPhaseU₁⟩ :=
    exists_fixedMeshRod_axisPadding A R helper (gridPhase helper) mesh (C + mesh) hMesh hRA
      (hMargins helper hHelperTarget).1 (hMargins helper hHelperTarget).2
  let R₁ := R.axisSlab helper l₁ u₁
  have hSame₁ (j : Fin 3) (hj : j ≠ helper) : R₁.lower j = R.lower j ∧ R₁.upper j = R.upper j := by
    simp only [R₁, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hEnds₁ : R₁.lower helper = l₁ ∧ R₁.upper helper = u₁ := by
    simp only [R₁, HalfOpenLatticeBox.axisSlab, Function.update_self, and_self]
  have hPeriod₁ : (M : ℤ) ∣ R₁.upper helper - R₁.lower helper := by
    have hl : l₁ ≡ gridPhase helper [ZMOD (mesh : ℤ)] := by
      have h := hPhaseL₁
      rw [if_neg hhLo.ne'] at h
      exact h.1
    have hu : u₁ ≡ gridPhase helper [ZMOD (mesh : ℤ)] := by
      have h := hPhaseU₁
      rw [if_neg hhUp.ne] at h
      exact h.1
    rw [hEnds₁.1, hEnds₁.2]
    exact ((hl.trans hu.symm).of_dvd hMeshM).dvd
  have hPositive₁ : FiniteRegionTiling P (extrudedRegion movie time height (R₁.finsetCells \ R.finsetCells)) := by
    apply extruded_axisSlab_positive_rodPadding M p (fill M hM) R movie time height helper own l₁ u₁ hHelperOwn.symm
      (hRA helper).2.1 (hEnds₁.1 ▸ (hR₁ helper).1) (hEnds₁.2 ▸ (hR₁ helper).2.2)
      (hLower₁.imp id fun h => (Int.ofNat_le.mpr hPad).trans h)
      (hUpper₁.imp id fun h => (Int.ofNat_le.mpr hPad).trans h)
      (fun j _ => (Int.ofNat_le.mpr hp).trans (hWidth j)) (hp.trans hHeight) hMovie hOwn
  obtain ⟨l₂, u₂, hR₂, hA₂, hLower₂, hUpper₂, hGrowthL₂, hGrowthU₂, hPhaseL₂, hPhaseU₂⟩ :=
    exists_fixedMeshRod_axisPadding A R₁ other (gridPhase other) mesh (C + mesh) hMesh hA₁
      (by simpa only [(hSame₁ other hOtherHelper).1] using (hMargins other hOtherTarget).1)
      (by simpa only [(hSame₁ other hOtherHelper).2] using (hMargins other hOtherTarget).2)
  let R₂ := R₁.axisSlab other l₂ u₂
  have hSame₂ (j : Fin 3) (hj : j ≠ other) : R₂.lower j = R₁.lower j ∧ R₂.upper j = R₁.upper j := by
    simp only [R₂, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj, and_self]
  have hEnds₂ : R₂.lower other = l₂ ∧ R₂.upper other = u₂ := by
    simp only [R₂, HalfOpenLatticeBox.axisSlab, Function.update_self, and_self]
  have hPeriod₂ : (M : ℤ) ∣ R₂.upper helper - R₂.lower helper := by
    simpa only [(hSame₂ helper hOtherHelper.symm).1, (hSame₂ helper hOtherHelper.symm).2] using hPeriod₁
  have hPositive₂ : FiniteRegionTiling P (extrudedRegion movie time height (R₂.finsetCells \ R₁.finsetCells)) := by
    apply extruded_axisSlab_positive_rodPadding M p (fill M hM) R₁ movie time height other helper l₂ u₂ hOtherHelper.symm
      (hA₁ other).2.1 (hEnds₂.1 ▸ (hR₂ other).1) (hEnds₂.2 ▸ (hR₂ other).2.2)
      (hLower₂.imp id fun h => (Int.ofNat_le.mpr hPad).trans h)
      (hUpper₂.imp id fun h => (Int.ofNat_le.mpr hPad).trans h) _ (hp.trans hHeight) hMovie hPeriod₁
    intro j _
    have h := hR₁ j
    change R₁.lower j ≤ R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j ≤ R₁.upper j at h
    have hy := hWidth j
    have hP := Int.ofNat_le.mpr hp
    change R₁.upper j - R₁.lower j ≥ (p : ℤ)
    omega
  have hTarget : R₂.lower target = R.lower target ∧ R₂.upper target = R.upper target :=
    ⟨(hSame₂ target hOtherTarget.symm).1.trans (hSame₁ target hHelperTarget.symm).1,
      (hSame₂ target hOtherTarget.symm).2.trans (hSame₁ target hHelperTarget.symm).2⟩
  have hWidth₂ (j : Fin 3) (_ : j ≠ target) : (q : ℤ) ≤ R₂.upper j - R₂.lower j := by
    have h₁ := hR₁ j
    have h₂ := hR₂ j
    change R₁.lower j ≤ R.lower j ∧ R.lower j ≤ R.upper j ∧ R.upper j ≤ R₁.upper j at h₁
    change R₂.lower j ≤ R₁.lower j ∧ R₁.lower j ≤ R₁.upper j ∧ R₁.upper j ≤ R₂.upper j at h₂
    have hw := hWidth j
    have hq' := Int.ofNat_le.mpr hq
    change R₂.upper j - R₂.lower j ≥ (q : ℤ)
    omega
  obtain ⟨E, hEA, hR₂E, heLo, heUp, hCapL, hCapU, hTang, hTargetGrowth, hPositive₃⟩ :=
    align M hM A R₂ movie target helper time height start finish phase hHelperTarget.symm hMovie (hq.trans hHeight)
      hPeriod₂ hWidth₂ hA₂ hStart hFinish hWindow hPhaseL hPhaseU
      (by simpa only [hTarget.1] using hMeetL) (by simpa only [hTarget.2] using hMeetU)
      (by rw [hTarget.1]; exact hGapL.imp_right fun h => by have hq' := Int.ofNat_le.mpr hq; push_cast at h; omega)
      (by rw [hTarget.2]; exact hGapU.imp_right fun h => by have hq' := Int.ofNat_le.mpr hq; push_cast at h; omega)
  have hNest : R.IsNestedIn E := by
    intro j
    exact ⟨(hR₂E j).1.trans ((hR₂ j).1.trans (hR₁ j).1), (hRA j).2.1,
      (hR₁ j).2.2.trans ((hR₂ j).2.2.trans (hR₂E j).2.2)⟩
  refine ⟨E, hNest, hEA, heLo, heUp, fun h => (hCapL h).trans hTarget.1, fun h => (hCapU h).trans hTarget.2,
    ?_, ?_, ?_, ?_⟩
  · simpa only [(hTang helper hHelperTarget).1, (hTang helper hHelperTarget).2] using hPeriod₂
  · intro j hj
    rw [(hTang j hj).1, (hTang j hj).2]
    have hlo (x y ph : ℤ) (w : Prop) [Decidable w]
        (h : if w then x = y else x ≡ ph [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ x - y ∧
          ((C + mesh : ℕ) : ℤ) ≤ A.upper j - x) :
        if w then x = y else x ≡ ph [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ x - y ∧ (mesh : ℤ) ≤ A.upper j - x := by
      by_cases hW : w <;> simp only [hW, if_true, if_false] at h ⊢
      · exact h
      · exact ⟨h.1, h.2.1, (Int.ofNat_le.mpr (Nat.le_add_left _ _)).trans h.2.2⟩
    have hup (x y ph : ℤ) (w : Prop) [Decidable w]
        (h : if w then x = y else x ≡ ph [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ y - x ∧
          ((C + mesh : ℕ) : ℤ) ≤ x - A.lower j) :
        if w then x = y else x ≡ ph [ZMOD (mesh : ℤ)] ∧ (mesh : ℤ) ≤ y - x ∧ (mesh : ℤ) ≤ x - A.lower j := by
      by_cases hW : w <;> simp only [hW, if_true, if_false] at h ⊢
      · exact h
      · exact ⟨h.1, h.2.1, (Int.ofNat_le.mpr (Nat.le_add_left _ _)).trans h.2.2⟩
    rcases hCover j hj with h | h
    · subst j
      rw [(hSame₂ helper hOtherHelper.symm).1, (hSame₂ helper hOtherHelper.symm).2, hEnds₁.1, hEnds₁.2]
      exact ⟨hlo _ _ _ _ hPhaseL₁, hup _ _ _ _ hPhaseU₁⟩
    · subst j
      rw [hEnds₂.1, hEnds₂.2]
      rw [(hSame₁ other hOtherHelper).1] at hPhaseL₂
      rw [(hSame₁ other hOtherHelper).2] at hPhaseU₂
      exact ⟨hlo _ _ _ _ hPhaseL₂, hup _ _ _ _ hPhaseU₂⟩
  · intro j
    by_cases hj : j = target
    · subst j
      have hg := hTargetGrowth target
      rw [hTarget.1, hTarget.2] at hg
      have hq' := Int.ofNat_le.mpr hq
      have hm' := Int.ofNat_le.mpr hMeshSize
      push_cast
      exact ⟨by omega, by omega⟩
    · rw [(hTang j hj).1, (hTang j hj).2]
      rcases hCover j hj with h | h
      · subst j
        rw [(hSame₂ helper hOtherHelper.symm).1, (hSame₂ helper hOtherHelper.symm).2, hEnds₁.1, hEnds₁.2]
        simpa only [show C + mesh + mesh = C + 2 * mesh by omega] using And.intro hGrowthL₁ hGrowthU₁
      · subst j
        rw [hEnds₂.1, hEnds₂.2]
        rw [(hSame₁ other hOtherHelper).1] at hGrowthL₂
        rw [(hSame₁ other hOtherHelper).2] at hGrowthU₂
        simpa only [show C + mesh + mesh = C + 2 * mesh by omega] using And.intro hGrowthL₂ hGrowthU₂
  · exact extruded_rodPadding_union movie time height
      (hR₁.finsetCells_subset.trans hR₂.finsetCells_subset) hR₂E.finsetCells_subset
      (extruded_rodPadding_union movie time height hR₁.finsetCells_subset hR₂.finsetCells_subset hPositive₁ hPositive₂)
      hPositive₃



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_fixedMeshStationaryRod_four_p2mProof_251140e5cef6 := @ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_fixedMeshStationaryRod_four_p2mProof_251140e5cef6

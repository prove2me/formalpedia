-- Prove2me | Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
-- name    : RectangleTilingsSparseDetourStages
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:56:27.383996+00:00
-- url     : https://prove2.me/theorems/8ab1a68e-7a0f-5cce-a22b-a4ef6b594427
-- title:
--   RectangleTilingsSparseDetourStages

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
import Mathlib.Tactic.FinCases
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_88.hex_2b.Def_RectangleTilingsSparseMotionStage
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_ba.hex_8a.Def_RectangleTilingsUniformPeriods
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover

/-!
# Positive stages along sparse detours

Straight square moves are oriented to the existing positive-motion
construction. Zero moves are stationary punctures. Adjacent stages are
joined through their exact reserved prefixes and tails.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.SparseDetourStages

open SparseDetours

def holeTags {ι : Type} (T : Finset ι) : Finset (Option ι) :=
  Finset.cons none (T.map ⟨some, Option.some_injective ι⟩) (by simp)

def taggedHole {ι : Type} (sweep : HalfOpenLatticeBox 2)
    (stationary : ι → HalfOpenLatticeBox 2) (tag : Option ι) : HalfOpenLatticeBox 2 :=
  tag.elim sweep stationary

/-- The actual geometric inputs required by the punctured background.
The moving sweep is the `none` tag and stationary holes retain their tags. -/
structure StageGeometry {ι : Type} (C : ℕ) (base : HalfOpenLatticeBox 2)
    (T : Finset ι) (stationary : ι → HalfOpenLatticeBox 2) (sweep : HalfOpenLatticeBox 2) : Prop where
  baseThick : ∀ i, (C : ℤ) ≤ base.upper i - base.lower i
  nested : ∀ t ∈ holeTags T, (taggedHole sweep stationary t).IsNestedIn base
  stationaryThick : ∀ t ∈ T, ∀ i, (C : ℤ) ≤ (stationary t).upper i - (stationary t).lower i
  lowerGap : ∀ t ∈ holeTags T, ∀ i, (taggedHole sweep stationary t).lower i = base.lower i ∨
    (C : ℤ) ≤ (taggedHole sweep stationary t).lower i - base.lower i
  upperGap : ∀ t ∈ holeTags T, ∀ i, (taggedHole sweep stationary t).upper i = base.upper i ∨
    (C : ℤ) ≤ base.upper i - (taggedHole sweep stationary t).upper i
  separated : ∀ t ∈ holeTags T, ∀ s ∈ holeTags T, t ≠ s →
    (taggedHole sweep stationary t).SeparatedBy (taggedHole sweep stationary s) (6 * (C : ℤ))

theorem StageGeometry.mono {ι : Type} {c C : ℕ} {base : HalfOpenLatticeBox 2}
    {T : Finset ι} {stationary : ι → HalfOpenLatticeBox 2} {sweep : HalfOpenLatticeBox 2}
    (h : StageGeometry C base T stationary sweep) (hc : c ≤ C) : StageGeometry c base T stationary sweep := by
  have hc' : (c : ℤ) ≤ C := by exact_mod_cast hc
  refine ⟨fun i => hc'.trans (h.baseThick i), h.nested,
    fun t ht i => hc'.trans (h.stationaryThick t ht i),
    fun t ht i => (h.lowerGap t ht i).imp id hc'.trans,
    fun t ht i => (h.upperGap t ht i).imp id hc'.trans, ?_⟩
  intro t ht s hs hts
  obtain ⟨i, hi | hi⟩ := h.separated t ht s hs hts
  · exact ⟨i, Or.inl (by omega)⟩
  · exact ⟨i, Or.inr (by omega)⟩

/-- A stage with a literal first prefix and last tail, plus stationary
columns. Input/output depths need not add to the total height. -/
def region (base obstacles input output : Finset (Site 2)) (start : ℤ)
    (height front back : ℕ) : Finset (Site 3) :=
  tailPrismCells start height base \ (tailPrismCells start height obstacles ∪
    (tailPrismCells start front input ∪
      tailPrismCells (start + (height : ℤ) - (back : ℤ)) back output))

theorem square_positive_translate (a : ℕ) (p q : Site 2) (axis : Fin 2) (D : ℕ)
    (hnormal : q axis = p axis + (D : ℤ)) (hother : ∀ i ≠ axis, p i = q i) :
    (square a p).translate (Pi.single axis (D : ℤ)) = square a q := by
  ext i
  · by_cases hi : i = axis
    · subst i
      simpa [HalfOpenLatticeBox.translate, square, add_comm] using hnormal.symm
    · simpa [HalfOpenLatticeBox.translate, square, Pi.single_eq_of_ne hi] using hother i hi
  · by_cases hi : i = axis
    · subst i
      simp [HalfOpenLatticeBox.translate, square]
      omega
    · simp [HalfOpenLatticeBox.translate, square, Pi.single_eq_of_ne hi, hother i hi]

theorem square_positive_sweep (a : ℕ) (p q : Site 2) (axis : Fin 2) (D : ℕ)
    (hnormal : q axis = p axis + (D : ℤ)) (hother : ∀ i ≠ axis, p i = q i) :
    (square a p).axisSlab axis ((square a p).lower axis) ((square a p).upper axis + (D : ℤ)) =
      sweptRectangle a p q := by
  have hle : p axis ≤ q axis := by have := Int.natCast_nonneg D; omega
  ext i
  · by_cases hi : i = axis
    · subst i
      simp [HalfOpenLatticeBox.axisSlab, square, sweptRectangle, min_eq_left hle]
    · simp [HalfOpenLatticeBox.axisSlab, square, sweptRectangle, hother i hi]
  · by_cases hi : i = axis
    · subst i
      simp [HalfOpenLatticeBox.axisSlab, square, sweptRectangle, max_eq_right hle]
      omega
    · simp [HalfOpenLatticeBox.axisSlab, square, sweptRectangle, Function.update_of_ne hi,
        hother i hi]

theorem tagged_union {ι : Type} (T : Finset ι) (stationary : ι → HalfOpenLatticeBox 2)
    (sweep : HalfOpenLatticeBox 2) :
    (holeTags T).biUnion (fun t => (taggedHole sweep stationary t).finsetCells) =
      sweep.finsetCells ∪ T.biUnion (fun t => (stationary t).finsetCells) := by
  classical
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨_ | t, ht, hu⟩
    · exact Or.inl hu
    · exact Or.inr ⟨t, by simpa [holeTags] using ht, hu⟩
  · rintro (hu | ⟨t, ht, hu⟩)
    · exact ⟨none, by simp [holeTags], hu⟩
    · exact ⟨some t, by simpa [holeTags] using ht, hu⟩

private theorem square_sweep_self (a : ℕ) (p : Site 2) : sweptRectangle a p p = square a p := by
  ext i <;> simp [sweptRectangle, square]

private theorem stationary_region_eq (base obstacles F : Finset (Site 2)) (start : ℤ) (low high : ℕ) :
    region base obstacles F F start (low + high) low high =
      tailPrismCells start (low + high) (base \ (F ∪ obstacles)) := by
  classical
  have he : start + ((low + high : ℕ) : ℤ) - (high : ℤ) = start + (low : ℤ) := by push_cast; omega
  rw [region, he, (tailPrismCells_append F start low high).2]
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_union, mem_tailPrismCells]
  tauto

/-- Uniform actual stages for a straight pair of residue-congruent square
anchors, in either direction, including a zero move. -/
theorem exists_straight_square_stage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) → ∀ {ι : Type} (base : HalfOpenLatticeBox 2) (T : Finset ι)
      (stationary : ι → HalfOpenLatticeBox 2) (a low high : ℕ) (start : ℤ) (p q : Site 2),
      C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ low + high →
      (p 0 = q 0 ∨ p 1 = q 1) → (∀ i, Int.ModEq (M : ℤ) (p i) (q i)) →
      StageGeometry C base T stationary (sweptRectangle a p q) →
      FiniteRegionTiling P (region base.finsetCells (T.biUnion fun t => (stationary t).finsetCells)
        (square a p).finsetCells (square a q).finsetCells start (low + high) low high) := by
  classical
  obtain ⟨CM, hCM, hmotion⟩ := hP.exists_sparseMotionStage_uniform_threshold
  obtain ⟨CB, hCB, hbackground⟩ := hP.exists_periodicPuncturedBackground_uniform_threshold_three
  let C := max CM CB
  have hMC : CM ≤ C := le_max_left _ _
  have hBC : CB ≤ C := le_max_right _ _
  refine ⟨C, hCM.trans_le hMC, ?_⟩
  intro M hM ι base T stationary a low high start p q hperiod ha hlo hhi hH hstraight hres hgeom
  have hmotion := hmotion M hM (ι := ι)
  have hbackground := hbackground M hM (ι := Option ι)
  by_cases hpq : p = q
  · subst q
    have hg := hgeom.mono hBC
    rw [square_sweep_self] at hg
    have hfill := hbackground base (holeTags T) (taggedHole (square a p) stationary) hg.baseThick hg.nested
      (fun t ht i => by
        cases t with
        | none =>
          change (CB : ℤ) ≤ (p i + (a : ℤ)) - p i
          have hh : (CB : ℤ) ≤ a := by exact_mod_cast hBC.trans ha
          omega
        | some t => exact hg.stationaryThick t (by simpa [holeTags] using ht) i)
      hg.lowerGap hg.upperGap hg.separated start (low + high) hH
    rw [tagged_union] at hfill
    rw [stationary_region_eq]
    exact hfill
  · obtain ⟨axis, hother⟩ : ∃ axis : Fin 2, ∀ i ≠ axis, p i = q i := by
      rcases hstraight with hx | hy
      · refine ⟨1, ?_⟩
        intro i hi
        fin_cases i
        · exact hx
        · exact (hi rfl).elim
      · refine ⟨0, ?_⟩
        intro i hi
        fin_cases i
        · exact (hi rfl).elim
        · exact hy
    have hneq : p axis ≠ q axis := by
      intro he
      apply hpq
      funext i
      by_cases hi : i = axis
      · simpa only [hi] using he
      · exact hother i hi
    have hgap : (M : ℤ) ≤ |q axis - p axis| := residue_displacement_ge_period M _ _ (hres axis) hneq
    have hg := hgeom.mono hMC
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · let D := (q axis - p axis).toNat
      have hDcast : (D : ℤ) = q axis - p axis := Int.toNat_of_nonneg (by omega)
      have hD : CM ≤ D := by
        have hh : (CM : ℤ) ≤ M := by exact_mod_cast hMC.trans hperiod
        rw [abs_of_pos (sub_pos.mpr hlt), ← hDcast] at hgap
        exact_mod_cast hh.trans hgap
      have hMD : M ∣ D := by
        apply Int.natCast_dvd_natCast.mp
        rw [hDcast]
        exact (hres axis).dvd
      have hn : q axis = p axis + (D : ℤ) := by omega
      have hmoved := square_positive_translate a p q axis D hn hother
      have hsweep := square_positive_sweep a p q axis D hn hother
      have hh := hmotion base (square a p) T stationary axis D low high start
        hg.baseThick (fun i => by
          change (CM : ℤ) ≤ p i + (a : ℤ) - p i
          have hh : (CM : ℤ) ≤ a := by exact_mod_cast hMC.trans ha
          omega)
        hD hMD (hMC.trans hlo) (hMC.trans hhi) hH
      rw [hsweep] at hh
      have ht := hh hg.nested hg.stationaryThick hg.lowerGap hg.upperGap hg.separated
      rw [hmoved] at ht
      have he : start + ((low + high : ℕ) : ℤ) - (high : ℤ) = start + (low : ℤ) := by push_cast; omega
      simpa only [region, he] using ht.1
    · let D := (p axis - q axis).toNat
      have hDcast : (D : ℤ) = p axis - q axis := Int.toNat_of_nonneg (by omega)
      have hD : CM ≤ D := by
        have hh : (CM : ℤ) ≤ M := by exact_mod_cast hMC.trans hperiod
        rw [abs_of_neg (sub_neg.mpr hgt)] at hgap
        have hhD : (CM : ℤ) ≤ D := by omega
        exact_mod_cast hhD
      have hMD : M ∣ D := by
        apply Int.natCast_dvd_natCast.mp
        rw [hDcast]
        exact (hres axis).symm.dvd
      have hn : p axis = q axis + (D : ℤ) := by omega
      have hmoved := square_positive_translate a q p axis D hn (fun i hi => (hother i hi).symm)
      have hsweep := square_positive_sweep a q p axis D hn (fun i hi => (hother i hi).symm)
      rw [sweptRectangle_comm] at hsweep
      have hh := hmotion base (square a q) T stationary axis D low high start
        hg.baseThick (fun i => by
          change (CM : ℤ) ≤ q i + (a : ℤ) - q i
          have hh : (CM : ℤ) ≤ a := by exact_mod_cast hMC.trans ha
          omega)
        hD hMD (hMC.trans hlo) (hMC.trans hhi) hH
      rw [hsweep] at hh
      have ht := hh hg.nested hg.stationaryThick hg.lowerGap hg.upperGap hg.separated
      rw [hmoved] at ht
      have he : start + ((low + high : ℕ) : ℤ) - (high : ℤ) = start + (low : ℤ) := by push_cast; omega
      simpa only [region, he] using ht.2



/-- Two certified stages and the exact old-tail/new-prefix join form one
certified longer stage. Only the outer reserves survive. -/
theorem append_stages_positive {P : Finset (Box 3)}
    (base obstacles F G J : Finset (Site 2)) (start : ℤ) (H K front back nextFront nextBack : ℕ)
    (hfirst : front + back ≤ H) (hsecond : nextFront + nextBack ≤ K)
    (hGbase : G ⊆ base) (hGobs : Disjoint G obstacles)
    (hA : FiniteRegionTiling P (region base obstacles F G start H front back))
    (hB : FiniteRegionTiling P (region base obstacles G J (start + (H : ℤ)) K nextFront nextBack))
    (hjoin : FiniteRegionTiling P
      (tailPrismCells (start + (H : ℤ) - (back : ℤ)) (back + nextFront) G)) :
    FiniteRegionTiling P (region base obstacles F J start (H + K) front nextBack) := by
  classical
  let A := region base obstacles F G start H front back
  let B := region base obstacles G J (start + (H : ℤ)) K nextFront nextBack
  let C := tailPrismCells (start + (H : ℤ) - (back : ℤ)) (back + nextFront) G
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have ha := (mem_tailPrismCells _ _ _ u).mp (Finset.mem_sdiff.mp hu).1
    have hb := (mem_tailPrismCells _ _ _ u).mp (Finset.mem_sdiff.mp hv).1
    omega
  have hAC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hu
    have hatime := (mem_tailPrismCells _ _ _ u).mp ha
    have hc := (mem_tailPrismCells _ _ _ u).mp hv
    apply hn
    apply Finset.mem_union_right
    apply Finset.mem_union_right
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hc.1, by omega, hc.2.2⟩
  have hBC : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hu
    have hbtime := (mem_tailPrismCells _ _ _ u).mp hb
    have hc := (mem_tailPrismCells _ _ _ u).mp hv
    apply hn
    apply Finset.mem_union_right
    apply Finset.mem_union_left
    exact (mem_tailPrismCells _ _ _ u).mpr ⟨hbtime.1, by have := hc.2.1; push_cast at this; omega, hc.2.2⟩
  have he : (A ∪ B) ∪ C = region base obstacles F J start (H + K) front nextBack := by
    have hfirst' : (front : ℤ) + back ≤ H := by exact_mod_cast hfirst
    have hsecond' : (nextFront : ℤ) + nextBack ≤ K := by exact_mod_cast hsecond
    ext u
    have hgb : (fun j : Fin 2 => u j.succ) ∈ G → (fun j : Fin 2 => u j.succ) ∈ base := fun hg => hGbase hg
    have hgo : (fun j : Fin 2 => u j.succ) ∈ G → (fun j : Fin 2 => u j.succ) ∉ obstacles :=
      fun hg ho => Finset.disjoint_left.mp hGobs hg ho
    by_cases hb : (fun j : Fin 2 => u j.succ) ∈ base <;>
      by_cases ho : (fun j : Fin 2 => u j.succ) ∈ obstacles <;>
      by_cases hf : (fun j : Fin 2 => u j.succ) ∈ F <;>
      by_cases hg : (fun j : Fin 2 => u j.succ) ∈ G <;>
      by_cases hj : (fun j : Fin 2 => u j.succ) ∈ J
    all_goals simp only [A, B, C, region, Finset.mem_union, Finset.mem_sdiff, mem_tailPrismCells,
      Nat.cast_add, hb, ho, hf, hg, hj, and_true, false_and, and_false,
      false_or, or_false, not_true_eq_false, not_false_eq_true] at *
    all_goals first | exact False.elim (hgo trivial) | exact False.elim (hgb trivial) | omega
  rw [← he]
  exact (hA.union hB hAB).union hjoin (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)

/-- Arbitrarily many equal-height stages glue through their actual
internal reserves. Stationary columns and only the two outer reserves
remain absent from the combined region. -/
theorem finite_stages_positive {P : Finset (Box 3)}
    (base obstacles : Finset (Site 2)) (F : ℕ → Finset (Site 2)) (start : ℤ)
    (H low high : ℕ) (hH : low + high = H) :
    ∀ n : ℕ, 0 < n →
      (∀ k < n, FiniteRegionTiling P
        (region base obstacles (F k) (F (k + 1)) (start + ((k * H : ℕ) : ℤ)) H low high)) →
      (∀ k, 0 < k → k < n → F k ⊆ base ∧ Disjoint (F k) obstacles) →
      (∀ k, 0 < k → k < n → FiniteRegionTiling P
        (tailPrismCells (start + ((k * H : ℕ) : ℤ) - (high : ℤ)) H (F k))) →
      FiniteRegionTiling P (region base obstacles (F 0) (F n) start (n * H) low high) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro hn hsteps hfoot hjoins
    by_cases hn0 : n = 0
    · subst n
      simpa only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Int.natCast_zero, add_zero] using hsteps 0 (by omega)
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hprev := ih hnpos (fun k hk => hsteps k (Nat.lt_succ_of_lt hk))
        (fun k hk hkn => hfoot k hk (Nat.lt_succ_of_lt hkn))
        (fun k hk hkn => hjoins k hk (Nat.lt_succ_of_lt hkn))
      have hlast := hsteps n (Nat.lt_succ_self n)
      have hmid := hfoot n hnpos (Nat.lt_succ_self n)
      have hjoin := hjoins n hnpos (Nat.lt_succ_self n)
      rw [Nat.succ_mul]
      apply append_stages_positive base obstacles (F 0) (F n) (F (n + 1)) start (n * H) H low high low high
      · rw [hH]
        calc H = 1 * H := (Nat.one_mul H).symm
             _ ≤ n * H := Nat.mul_le_mul_right H hnpos
      · exact hH.le
      · exact hmid.1
      · exact hmid.2
      · exact hprev
      · exact hlast
      · simpa only [Nat.add_comm high low, hH] using hjoin

private theorem square_subset_sweep (a : ℕ) (p q : Site 2) :
    (square a p).finsetCells ⊆ (sweptRectangle a p q).finsetCells := by
  intro u hu
  apply ((sweptRectangle a p q).mem_finsetCells_iff u).mpr
  intro i
  have hi := ((square a p).mem_finsetCells_iff u).mp hu i
  change min (p i) (q i) ≤ u i ∧ u i < max (p i) (q i) + (a : ℤ)
  refine ⟨(min_le_left _ _).trans hi.1, ?_⟩
  have hh := le_max_left (p i) (q i)
  have hhi : u i < p i + (a : ℤ) := hi.2
  omega

private theorem source_footprint_safe {ι : Type} {C a : ℕ} {base : HalfOpenLatticeBox 2}
    {T : Finset ι} {stationary : ι → HalfOpenLatticeBox 2} {p q : Site 2}
    (hg : StageGeometry C base T stationary (sweptRectangle a p q)) :
    (square a p).finsetCells ⊆ base.finsetCells ∧
      Disjoint (square a p).finsetCells (T.biUnion fun t => (stationary t).finsetCells) := by
  have hsrc := square_subset_sweep a p q
  have hn := hg.nested none (by simp [holeTags])
  refine ⟨fun u hu => hn.finsetCells_subset (hsrc hu), ?_⟩
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hv
  have hs := hg.separated none (by simp [holeTags]) (some t) (by simpa [holeTags] using ht) (by simp)
  exact Finset.disjoint_left.mp (hs.disjoint_finsetCells (by positivity)) (hsrc hu) hut

/-- A common periodic height fills each actual stationary-footprint
join; this is the old-tail/new-prefix theorem with equal type residues. -/
theorem exists_square_join_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    :
    ∃ C : ℕ, ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) → ∀ (a low high : ℕ) (start : ℤ) (p : Site 2),
      C ≤ a → C ≤ low → M ∣ low + high →
      FiniteRegionTiling P (tailPrismCells start (low + high) (square a p).finsetCells) := by
  obtain ⟨C, hjoin⟩ := hP.exists_phaseCorrect_join_uniform_threshold_three
  refine ⟨C, fun M hM a low high start p ha hlo hH => ?_⟩
  have hh := hjoin M hM (square a p) (start - (low : ℤ)) (low + high) low low
    (fun i => by
      change (C : ℤ) ≤ p i + (a : ℤ) - p i
      have hca : (C : ℤ) ≤ a := by exact_mod_cast ha
      omega)
    (Nat.le_add_right low high) hH (Nat.ModEq.refl low) (by omega)
  have he1 : start - (low : ℤ) + (low : ℤ) = start := by omega
  have he2 : start - (low : ℤ) + ((low + high : ℕ) : ℤ) = start + (high : ℤ) := by push_cast; omega
  rw [he1, he2, Nat.add_sub_cancel_left, (tailPrismCells_append _ start high low).2, Nat.add_comm high low] at hh
  exact hh



/-- One threshold certifies any finite chain of residue-correct straight
square moves, filling every internal join through the common literal height. -/
theorem exists_square_stage_chain_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) → ∀ {ι : Type} (base : HalfOpenLatticeBox 2) (T : Finset ι)
      (stationary : ι → HalfOpenLatticeBox 2) (n a low high : ℕ) (start : ℤ) (p : ℕ → Site 2),
      0 < n → C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ low + high →
      (∀ k < n, p k 0 = p (k + 1) 0 ∨ p k 1 = p (k + 1) 1) →
      (∀ k < n, ∀ i, Int.ModEq (M : ℤ) (p k i) (p (k + 1) i)) →
      (∀ k < n, StageGeometry C base T stationary (sweptRectangle a (p k) (p (k + 1)))) →
      FiniteRegionTiling P (region base.finsetCells (T.biUnion fun t => (stationary t).finsetCells)
        (square a (p 0)).finsetCells (square a (p n)).finsetCells start (n * (low + high)) low high) := by
  obtain ⟨CS, hCS, hstage⟩ := exists_straight_square_stage_uniform_threshold hP
  obtain ⟨CJ, hjoin⟩ := exists_square_join_uniform_threshold hP
  let C := max CS CJ
  have hSC : CS ≤ C := le_max_left _ _
  have hJC : CJ ≤ C := le_max_right _ _
  refine ⟨C, hCS.trans_le hSC, ?_⟩
  intro M hM ι base T stationary n a low high start p hn hperiod ha hlo hhi hH hstraight hres hgeom
  have hstage := hstage M hM (ι := ι)
  have hjoin := hjoin M hM
  apply finite_stages_positive base.finsetCells (T.biUnion fun t => (stationary t).finsetCells)
    (fun k => (square a (p k)).finsetCells) start (low + high) low high rfl n hn
  · intro k hk
    exact hstage base T stationary a low high _ (p k) (p (k + 1)) (hSC.trans hperiod)
      (hSC.trans ha) (hSC.trans hlo) (hSC.trans hhi) hH (hstraight k hk) (hres k hk)
      ((hgeom k hk).mono hSC)
  · intro k _ hk
    exact source_footprint_safe (hgeom k hk)
  · intro k _ _
    exact hjoin a low high _ (p k) (hJC.trans ha) (hJC.trans hlo) hH



def detourAnchor (p q : Site 2) (xs xt y : ℤ) : ℕ → Site 2
  | 0 => p
  | 1 => point xs (p 1)
  | 2 => point xs y
  | 3 => point xt y
  | 4 => point xt (q 1)
  | _ => q

private theorem detourAnchor_eq_vertex (p q : Site 2) (xs xt y : ℤ) (k : ℕ) (hk : k < 6) :
    detourAnchor p q xs xt y k = vertex p q xs xt y ⟨k, hk⟩ := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The exact five-segment detour becomes a positive actual stage of
height five times the common stage height, with all four internal joins
filled and only its literal first prefix and last tail reserved. -/
theorem exists_five_move_stage_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) → ∀ {ι : Type} (base : HalfOpenLatticeBox 2) (T : Finset ι)
      (stationary : ι → HalfOpenLatticeBox 2) (a low high : ℕ) (start : ℤ)
      (p q : Site 2) (xs xt y : ℤ),
      C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ low + high →
      (∀ (k : Fin 5) i, Int.ModEq (M : ℤ) (vertex p q xs xt y k.castSucc i)
        (vertex p q xs xt y k.succ i)) →
      (∀ k : Fin 5, StageGeometry C base T stationary (segment a p q xs xt y k)) →
      FiniteRegionTiling P (region base.finsetCells (T.biUnion fun t => (stationary t).finsetCells)
        (square a p).finsetCells (square a q).finsetCells start (5 * (low + high)) low high) := by
  obtain ⟨C, hC, hchain⟩ := exists_square_stage_chain_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM ι base T stationary a low high start p q xs xt y hperiod ha hlo hhi hH hres hgeom
  have hchain := hchain M hM (ι := ι)
  have hstraight' (k : ℕ) (hk : k < 5) :
      detourAnchor p q xs xt y k 0 = detourAnchor p q xs xt y (k + 1) 0 ∨
        detourAnchor p q xs xt y k 1 = detourAnchor p q xs xt y (k + 1) 1 := by
    rw [detourAnchor_eq_vertex p q xs xt y k (by omega),
      detourAnchor_eq_vertex p q xs xt y (k + 1) (by omega)]
    exact vertex_straight p q xs xt y ⟨k, hk⟩
  have hres' (k : ℕ) (hk : k < 5) (i : Fin 2) : Int.ModEq (M : ℤ)
      (detourAnchor p q xs xt y k i) (detourAnchor p q xs xt y (k + 1) i) := by
    rw [detourAnchor_eq_vertex p q xs xt y k (by omega),
      detourAnchor_eq_vertex p q xs xt y (k + 1) (by omega)]
    exact hres ⟨k, hk⟩ i
  have hgeom' (k : ℕ) (hk : k < 5) : StageGeometry C base T stationary
      (sweptRectangle a (detourAnchor p q xs xt y k) (detourAnchor p q xs xt y (k + 1))) := by
    rw [detourAnchor_eq_vertex p q xs xt y k (by omega),
      detourAnchor_eq_vertex p q xs xt y (k + 1) (by omega)]
    exact hgeom ⟨k, hk⟩
  simpa only [detourAnchor] using hchain base T stationary 5 a low high start (detourAnchor p q xs xt y)
    (by decide) hperiod ha hlo hhi hH hstraight' hres' hgeom'



/-- Conditions on the stationary holes, independent of the selected route. -/
structure StationaryGeometry {ι : Type} (C : ℕ) (base : HalfOpenLatticeBox 2)
    (T : Finset ι) (stationary : ι → HalfOpenLatticeBox 2) : Prop where
  baseThick : ∀ i, (C : ℤ) ≤ base.upper i - base.lower i
  nested : ∀ t ∈ T, (stationary t).IsNestedIn base
  thick : ∀ t ∈ T, ∀ i, (C : ℤ) ≤ (stationary t).upper i - (stationary t).lower i
  lowerGap : ∀ t ∈ T, ∀ i, (stationary t).lower i = base.lower i ∨
    (C : ℤ) ≤ (stationary t).lower i - base.lower i
  upperGap : ∀ t ∈ T, ∀ i, (stationary t).upper i = base.upper i ∨
    (C : ℤ) ≤ base.upper i - (stationary t).upper i
  separated : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → (stationary t).SeparatedBy (stationary s) (6 * (C : ℤ))

theorem StageGeometry.of_clear_sweep {ι : Type} {C a : ℕ} {base : HalfOpenLatticeBox 2}
    {T : Finset ι} {stationary : ι → HalfOpenLatticeBox 2} {p q : Site 2}
    (hstatic : StationaryGeometry C base T stationary)
    (hmargin : ∀ i, base.lower i + (C : ℤ) ≤ (sweptRectangle a p q).lower i ∧
      (sweptRectangle a p q).upper i + (C : ℤ) ≤ base.upper i)
    (hclear : ∀ t ∈ T, (sweptRectangle a p q).SeparatedBy (stationary t) (6 * (C : ℤ))) :
    StageGeometry C base T stationary (sweptRectangle a p q) := by
  refine ⟨hstatic.baseThick, ?_, hstatic.thick, ?_, ?_, ?_⟩
  · intro tag htag
    cases tag with
    | none =>
      intro i
      have hm := hmargin i
      have hC0 := Int.natCast_nonneg C
      have ha0 := Int.natCast_nonneg a
      change base.lower i ≤ min (p i) (q i) ∧ min (p i) (q i) ≤ max (p i) (q i) + (a : ℤ) ∧
        max (p i) (q i) + (a : ℤ) ≤ base.upper i
      change base.lower i + (C : ℤ) ≤ min (p i) (q i) ∧
        max (p i) (q i) + (a : ℤ) + C ≤ base.upper i at hm
      have hle : min (p i) (q i) ≤ max (p i) (q i) := min_le_max
      constructor
      · omega
      · constructor <;> omega
    | some t => exact hstatic.nested t (by simpa [holeTags] using htag)
  · intro tag htag i
    cases tag with
    | none =>
      right
      have hm := (hmargin i).1
      change (C : ℤ) ≤ (sweptRectangle a p q).lower i - base.lower i
      omega
    | some t => exact hstatic.lowerGap t (by simpa [holeTags] using htag) i
  · intro tag htag i
    cases tag with
    | none =>
      right
      have hm := (hmargin i).2
      change (C : ℤ) ≤ base.upper i - (sweptRectangle a p q).upper i
      omega
    | some t => exact hstatic.upperGap t (by simpa [holeTags] using htag) i
  · intro tag htag tag' htag' hne
    cases tag with
    | none =>
      cases tag' with
      | none => exact (hne rfl).elim
      | some t => exact hclear t (by simpa [holeTags] using htag')
    | some t =>
      have ht : t ∈ T := by simpa [holeTags] using htag
      cases tag' with
      | none =>
        obtain ⟨i, hi | hi⟩ := hclear t ht
        · exact ⟨i, Or.inr hi⟩
        · exact ⟨i, Or.inl hi⟩
      | some s =>
        exact hstatic.separated t ht s (by simpa [holeTags] using htag')
          (fun he => hne (congrArg some he))

/-- The geometrically selected sparse detour is an actual positive
five-stage motion with stationary columns and exactly its two literal
outer holes. No intermediate reserve remains unfilled. -/
theorem exists_positive_sparse_detour_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P)
    :
    ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, (∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) → ∀ {ι : Type} (T : Finset ι) (stationary : ι → HalfOpenLatticeBox 2)
      (N B0 a g low high : ℕ) (base : HalfOpenLatticeBox 2) (start : ℤ) (p q : Site 2),
      C ≤ M → C ≤ a → C ≤ low → C ≤ high → M ∣ low + high → 6 * C ≤ g →
      T.card ≤ N → (∀ t ∈ T, ∀ i, (stationary t).upper i - (stationary t).lower i ≤ (B0 : ℤ)) →
      StationaryGeometry C base T stationary →
      BoundaryMargin a g base p → BoundaryMargin a g base q →
      (∀ i, Int.ModEq (M : ℤ) (p i) (q i)) →
      (∀ i, 2 * reach N M B0 a g + (a : ℤ) + 2 * (g : ℤ) ≤ base.upper i - base.lower i) →
      (∀ t ∈ T, (square a p).SeparatedBy (stationary t) (isolation N M B0 a g)) →
      (∀ t ∈ T, (square a q).SeparatedBy (stationary t) (isolation N M B0 a g)) →
      FiniteRegionTiling P (region base.finsetCells (T.biUnion fun t => (stationary t).finsetCells)
        (square a p).finsetCells (square a q).finsetCells start (5 * (low + high)) low high) := by
  obtain ⟨C, hC, hstage⟩ := exists_five_move_stage_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM ι T stationary N B0 a g low high base start p q hperiod ha hlo hhi hH hg hcard hwidth
    hstatic hp hq hpq hroom hpsep hqsep
  have hstage := hstage M hM (ι := ι)
  have hMpos : 0 < M := hC.trans_le hperiod
  obtain ⟨xs, xt, y, _, _, hres, hclear, hmargin, _⟩ := exists_five_move_detour T stationary N M B0 a g
    hMpos hcard hwidth base p q hp hq hpq hroom hpsep hqsep
  apply hstage base T stationary a low high start p q xs xt y hperiod ha hlo hhi hH hres
  intro k
  have hg' : 6 * (C : ℤ) ≤ g := by exact_mod_cast hg
  have hcg : (C : ℤ) ≤ g := by have := Int.natCast_nonneg C; omega
  apply StageGeometry.of_clear_sweep hstatic
  · intro i
    have hm := hmargin k i
    simp only [SparseDetours.segment] at hm
    constructor <;> omega
  · intro t ht
    obtain ⟨i, hi | hi⟩ := hclear k t ht
    · simp only [SparseDetours.segment] at hi
      exact ⟨i, Or.inl (by omega)⟩
    · simp only [SparseDetours.segment] at hi
      exact ⟨i, Or.inr (by omega)⟩



end ContinuousRectangleTilings.SparseDetourStages



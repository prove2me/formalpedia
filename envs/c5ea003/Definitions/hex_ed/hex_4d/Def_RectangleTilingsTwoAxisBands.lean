-- Prove2me | Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
-- name    : RectangleTilingsTwoAxisBands
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:33:00.058112+00:00
-- url     : https://prove2.me/theorems/ed4d5963-bb5f-5199-a265-76782ffc1b9b
-- title:
--   RectangleTilingsTwoAxisBands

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
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_c0.hex_28.Def_RectangleTilingsSemigroup
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Positive tiling with two unrestricted directions

For each prime p use the subpalette whose first side avoids p. The
two-axis condition gives gcd one on the second side of this subpalette.
Its first-side product gives a strip width avoiding p, so the resulting
strip widths themselves have gcd one.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem stripWidths_gcd_eq_one {d : ℕ} {P : Finset (Box d)}
    (hP : TwoAxisCondition P) {i j : Fin d} (hij : i ≠ j) :
    ((P.powerset.filter fun Q => Q.gcd (fun R => (R j : ℕ)) = 1).gcd
      (fun Q => ∏ R ∈ Q, (R i : ℕ))) = 1 := by
  classical
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  let Q := P.filter (fun R => ¬ p ∣ (R i : ℕ))
  have hQj : Q.gcd (fun R => (R j : ℕ)) = 1 := by
    by_contra hne'
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne'
    obtain ⟨R, hRP, hRi, hRj⟩ := hP i j hij p q hp hq
    have hRQ : R ∈ Q := Finset.mem_filter.mpr ⟨hRP, hRi⟩
    exact hRj (hqdvd.trans (Finset.gcd_dvd hRQ))
  have hQ : Q ∈ P.powerset.filter (fun S => S.gcd (fun R => (R j : ℕ)) = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hQj⟩
  have hprd : p ∣ ∏ R ∈ Q, (R i : ℕ) := hpdvd.trans (Finset.gcd_dvd hQ)
  obtain ⟨R, hR, hRi⟩ :=
    ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun R : Box d => (R i : ℕ))).mp hprd
  exact (Finset.mem_filter.mp hR).2 hRi

/-- Two sufficiently large lengths are unrestricted when the other sides
are common multiples. This fills the projected two-axis rectangles used
for positive three-cut annuli in dimension four. -/
theorem TwoAxisCondition.exists_twoAxisBandTiling_threshold {d : ℕ} {P : Finset (Box d)}
    (hP : TwoAxisCondition P) {i j : Fin d} (hij : i ≠ j) :
    ∃ cutoff : ℕ, ∀ (B : HalfOpenLatticeBox d),
      (cutoff : ℤ) ≤ B.upper i - B.lower i →
      (cutoff : ℤ) ≤ B.upper j - B.lower j →
      (∀ k, B.lower k ≤ B.upper k) →
      (∀ R ∈ P, ∀ k ≠ i, k ≠ j → (R k : ℤ) ∣ B.upper k - B.lower k) →
      FiniteRegionTiling P B.finsetCells := by
  classical
  let groups := P.powerset.filter (fun Q => Q.gcd (fun R => (R j : ℕ)) = 1)
  let width (Q : Finset (Box d)) := ∏ R ∈ Q, (R i : ℕ)
  obtain ⟨xCut, hxCut⟩ := eventually_sum_of_lengths groups width (stripWidths_gcd_eq_one hP hij)
  have hcofinite (Q : ↥groups) := eventually_sum_of_lengths Q.val (fun R => (R j : ℕ))
    (Finset.mem_filter.mp Q.property).2
  let threshold (Q : ↥groups) := (hcofinite Q).choose
  let yCut := groups.attach.sup threshold
  refine ⟨max xCut yCut, fun B hi hj ho hdvd => ?_⟩
  let nx := (B.upper i - B.lower i).toNat
  let ny := (B.upper j - B.lower j).toNat
  have hnx : (nx : ℤ) = B.upper i - B.lower i := Int.toNat_of_nonneg (sub_nonneg.mpr (ho i))
  have hny : (ny : ℤ) = B.upper j - B.lower j := Int.toNat_of_nonneg (sub_nonneg.mpr (ho j))
  have hx : xCut ≤ nx := by
    apply Int.ofNat_le.mp
    rw [hnx]
    exact (Int.ofNat_le.mpr (le_max_left _ _)).trans hi
  have hy : yCut ≤ ny := by
    apply Int.ofNat_le.mp
    rw [hny]
    exact (Int.ofNat_le.mpr (le_max_right _ _)).trans hj
  obtain ⟨c, hc⟩ := hxCut nx hx
  have hstrip (Q : Finset (Box d)) (hQ : Q ∈ groups) (a : ℤ) :
      FiniteRegionTiling P (B.axisSlab i a (a + (c Q * width Q : ℕ))).finsetCells := by
    let C := B.axisSlab i a (a + (c Q * width Q : ℕ))
    have hQP : Q ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hQ).1
    have hcy : threshold ⟨Q, hQ⟩ ≤ ny :=
      (Finset.le_sup (f := threshold) (Finset.mem_attach groups ⟨Q, hQ⟩)).trans hy
    obtain ⟨coeff, hcy'⟩ := (hcofinite ⟨Q, hQ⟩).choose_spec ny hcy
    have hCwidth : C.upper j - C.lower j = (ny : ℤ) := by
      simp [C, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hij.symm, hny]
    have hCo (k : Fin d) (_hk : k ≠ j) : C.lower k ≤ C.upper k := by
      by_cases hki : k = i
      · subst k
        simp [C, HalfOpenLatticeBox.axisSlab]
        positivity
      · simpa [C, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hki] using ho k
    have hCd (R : Box d) (hR : R ∈ Q) (k : Fin d) (hk : k ≠ j) :
        (R k : ℤ) ∣ C.upper k - C.lower k := by
      by_cases hki : k = i
      · subst k
        have hD : (R i : ℕ) ∣ c Q * width Q := by
          apply dvd_mul_of_dvd_right
          exact Finset.dvd_prod_of_mem (fun T : Box d => (T i : ℕ)) hR
        simpa [C, HalfOpenLatticeBox.axisSlab] using Int.natCast_dvd_natCast.mpr hD
      · simpa [C, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hki] using
          hdvd R (hQP hR) k hki hk
    have hT := C.axisSlab_tiling_of_sum_widths j (C.lower j) Q hQP coeff hCo hCd
    rwa [hcy', ← hCwidth, add_sub_cancel, HalfOpenLatticeBox.axisSlab_eq_self] at hT
  have hT := B.axisSlab_tiling_of_sum i (B.lower i) groups (fun Q => c Q * width Q) hstrip
  rwa [hc, hnx, add_sub_cancel, HalfOpenLatticeBox.axisSlab_eq_self] at hT

end ContinuousRectangleTilings



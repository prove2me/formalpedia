-- Prove2me | Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
-- name    : RectangleTilingsAnnihilator
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:06:53.615528+00:00
-- url     : https://prove2.me/theorems/1b3c90d0-9d56-5104-8bf2-8b0a490f4d6d
-- title:
--   RectangleTilingsAnnihilator

import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Charge factors with two complementary axes

The two-axis condition makes the factors from the complementary axes
generate the unit ideal. The product of the common-length factors on the
remaining axes kills these generators, since each original tile has zero charge.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem geometricFactor_add {A : Type*} [Semiring A] (t : A) (m n : ℕ) :
    geometricFactor t (m + n) = geometricFactor t m + t ^ m * geometricFactor t n := by
  unfold geometricFactor
  rw [Finset.sum_range_add, Finset.mul_sum]
  simp only [pow_add]

/-- A geometric factor divides the factor for any multiple of its length. -/
theorem geometricFactor_dvd_of_dvd {A : Type*} [CommSemiring A] (t : A) {m n : ℕ}
    (h : m ∣ n) : geometricFactor t m ∣ geometricFactor t n := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp [geometricFactor]
  | succ k ih =>
      rw [Nat.mul_succ, geometricFactor_add]
      exact dvd_add ih ⟨t ^ (m * k), mul_comm _ _⟩

/-- The product of the common-length factors on the first `n` axes in the
given order vanishes when there are two complementary axes. -/
theorem TwoAxisCondition.complementaryTwoAxisCharge_eq_zero {n : ℕ}
    {palette : Finset (Box (n + 2))} (hP : TwoAxisCondition palette)
    (axes : Fin (n + 2) ≃ Fin (n + 2)) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ i : Fin (n + 2), (R i : ℕ) ∣ M) :
    (∏ k : Fin n, geometricFactor
      (chargeCoordinate palette (axes (Fin.castAdd 2 k)) : RectangleChargeRing palette) M) = 0 := by
  let A := RectangleChargeRing palette
  let side (k : Fin (n + 2)) (length : ℕ) : A :=
    geometricFactor (chargeCoordinate palette (axes k) : A) length
  let left := Fin.natAdd n (0 : Fin 2)
  let right := Fin.natAdd n (1 : Fin 2)
  let generators : Set A :=
    (fun R : Box (n + 2) => side left (R (axes left) : ℕ) * side right (R (axes right) : ℕ)) ''
      (palette : Set (Box (n + 2)))
  let c : A := ∏ k : Fin n, side (Fin.castAdd 2 k) M
  change c = 0
  have hdistinct : axes left ≠ axes right := by
    intro h
    have hv := congrArg Fin.val (axes.injective h)
    change n + 0 = n + 1 at hv
    omega
  have hspan : Ideal.span generators = ⊤ :=
    hP.geometricFactorSpan_eq_top hdistinct (chargeCoordinate palette (axes left) : A)
      (chargeCoordinate palette (axes right) : A)
  have hc : c ∈ (Ideal.span generators).annihilator := by
    apply (Submodule.mem_annihilator_span generators c).2
    rintro ⟨z, hz⟩
    obtain ⟨R, hR, rfl⟩ := hz
    let firstPart : A := ∏ k : Fin n, side (Fin.castAdd 2 k) (R (axes (Fin.castAdd 2 k)) : ℕ)
    let lastPart : A := side left (R (axes left) : ℕ) * side right (R (axes right) : ℕ)
    change c * lastPart = 0
    have hdiv : firstPart ∣ c := by
      apply Finset.prod_dvd_prod_of_dvd
      intro k _
      exact geometricFactor_dvd_of_dvd (chargeCoordinate palette (axes (Fin.castAdd 2 k)) : A)
        (hM R hR (axes (Fin.castAdd 2 k)))
    have htile : firstPart * lastPart = 0 := by
      have h := rectangleCharge_eq_zero_of_mem hR
      rw [rectangleCharge_eq_prod, ← Equiv.prod_comp axes, Fin.prod_univ_add, Fin.prod_univ_two] at h
      exact h
    obtain ⟨u, hu⟩ := hdiv
    calc
      c * lastPart = (firstPart * lastPart) * u := by rw [hu, mul_right_comm]
      _ = 0 := by rw [htile, zero_mul]
  rw [hspan] at hc
  have hone := (Submodule.mem_annihilator.mp hc) (1 : A) Submodule.mem_top
  simpa [smul_eq_mul] using hone

/-- In dimension three the common-length factor vanishes on each axis. -/
theorem TwoAxisCondition.singleAxisCharge_eq_zero {palette : Finset (Box 3)}
    (hP : TwoAxisCondition palette) (i : Fin 3) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ j : Fin 3, (R j : ℕ) ∣ M) :
    geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) M = 0 := by
  have h := hP.complementaryTwoAxisCharge_eq_zero (n := 1) (Equiv.swap 0 i) M hM
  rw [Fin.prod_univ_one] at h
  change geometricFactor (chargeCoordinate palette (Equiv.swap 0 i 0) :
    RectangleChargeRing palette) M = 0 at h
  simpa only [Equiv.swap_apply_left] using h



end ContinuousRectangleTilings



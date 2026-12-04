-- Prove2me | Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors
-- name    : RectangleTilingsGeometricFactors
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:05:52.638308+00:00
-- url     : https://prove2.me/theorems/a2ee9e75-f788-58ba-829b-8dffb0ebfab4
-- title:
--   RectangleTilingsGeometricFactors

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
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Geometric factors and the two-axis charge ideal

A geometric factor can vanish in a field only at lengths divisible by a
single prime depending on the field element. The two-axis prime condition
therefore gives a nonvanishing projected tile in every residue field.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- For a fixed field element, every positive length with vanishing geometric
factor is divisible by a common prime. An order of zero causes no exception,
since any prime divides zero. -/
theorem exists_prime_dvd_of_geometricFactor_eq_zero {K : Type*} [Field K] (t : K) :
    ∃ p : ℕ, Nat.Prime p ∧ ∀ n : ℕ, 0 < n → geometricFactor t n = 0 → p ∣ n := by
  by_cases ht : t = 1
  · subst t
    obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd (CharP.ringChar_ne_one (R := K))
    refine ⟨p, hp, ?_⟩
    intro n _ hn
    have hcast : (n : K) = 0 := by simpa [geometricFactor] using hn
    exact hpdiv.trans ((ringChar.spec K n).mp hcast)
  · obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd
      (fun h => ht (orderOf_eq_one_iff.mp h))
    refine ⟨p, hp, ?_⟩
    intro n _ hn
    have hpow : t ^ n = 1 := by
      apply sub_eq_zero.mp
      rw [← geom_sum_mul, ← geometricFactor, hn, zero_mul]
    exact hpdiv.trans (orderOf_dvd_of_pow_eq_one hpow)

/-- Under the two-axis condition, some tile has nonvanishing factors at
both chosen field elements. -/
theorem TwoAxisCondition.exists_nonzero_geometricFactors {K : Type*} [Field K]
    {d : ℕ} {palette : Finset (Box d)} (hP : TwoAxisCondition palette)
    {i j : Fin d} (hij : i ≠ j) (x y : K) :
    ∃ R ∈ palette,
      geometricFactor x (R i : ℕ) ≠ 0 ∧ geometricFactor y (R j : ℕ) ≠ 0 := by
  obtain ⟨p, hp, hx⟩ := exists_prime_dvd_of_geometricFactor_eq_zero x
  obtain ⟨q, hq, hy⟩ := exists_prime_dvd_of_geometricFactor_eq_zero y
  obtain ⟨R, hR, hRi, hRj⟩ := hP i j hij p q hp hq
  exact ⟨R, hR, fun h => hRi (hx _ (R i).property h), fun h => hRj (hy _ (R j).property h)⟩

theorem map_geometricFactor {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (t : A) (n : ℕ) : f (geometricFactor t n) = geometricFactor (f t) n := by
  simp [geometricFactor, map_sum]

/-- The products of the two side factors generate the unit ideal in every
commutative ring. A maximal ideal containing all products would contradict
joint nonvanishing in its residue field. -/
theorem TwoAxisCondition.geometricFactorSpan_eq_top {d : ℕ} {palette : Finset (Box d)}
    (hP : TwoAxisCondition palette) {i j : Fin d} (hij : i ≠ j)
    {A : Type*} [CommRing A] (x y : A) :
    Ideal.span ((fun R : Box d => geometricFactor x (R i : ℕ) *
      geometricFactor y (R j : ℕ)) '' (palette : Set (Box d))) = ⊤ := by
  by_contra hproper
  obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal _ hproper
  letI : J.IsMaximal := hJ
  letI : Field (A ⧸ J) := Ideal.Quotient.field J
  let f := Ideal.Quotient.mk J
  obtain ⟨R, hR, hRx, hRy⟩ := hP.exists_nonzero_geometricFactors hij (f x) (f y)
  have hgen : geometricFactor x (R i : ℕ) * geometricFactor y (R j : ℕ) ∈ J :=
    hle (Ideal.subset_span ⟨R, hR, rfl⟩)
  have himage : f (geometricFactor x (R i : ℕ) * geometricFactor y (R j : ℕ)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 hgen
  rw [map_mul, map_geometricFactor, map_geometricFactor] at himage
  exact (mul_ne_zero hRx hRy) himage





end ContinuousRectangleTilings



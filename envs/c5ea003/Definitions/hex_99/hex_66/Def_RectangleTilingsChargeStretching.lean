-- Prove2me | Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
-- name    : RectangleTilingsChargeStretching
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:34:31.525772+00:00
-- url     : https://prove2.me/theorems/996644de-2884-5efb-9eb7-28a41be6c955
-- title:
--   RectangleTilingsChargeStretching

import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_b8.hex_f8.Def_RectangleTilingsRunCompression
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator

/-!
# Admissible stretching and exact charge statements

Unit increments congruent to one preserve interval-length residues and
original-grid divisibility. This preserves original tileability and total
charge. Individual three-dimensional rectangle charges are periodic under
P. In dimension four only mixed two-axis corrections vanish in general;
the annulus argument does not identify a compressed fragment with its stretch.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- An admissible coordinate mesh has each unit increment congruent to one. -/
def AdmissibleChargeMesh (M : ℕ) (φ : ℤ → ℤ) : Prop :=
  ∀ t : ℤ, Int.ModEq (M : ℤ) (φ (t + 1) - φ t) 1

theorem AdmissibleChargeMesh.modEq_from_zero {M : ℕ} {φ : ℤ → ℤ}
    (hφ : AdmissibleChargeMesh M φ) (t : ℤ) :
    Int.ModEq (M : ℤ) (φ t - φ 0) t := by
  induction t using Int.induction_on with
  | zero => simp [Int.ModEq]
  | succ n ih =>
    have h := (hφ (n : ℤ)).add ih
    convert h using 1
    all_goals ring
  | pred n ih =>
    have hs : Int.ModEq (M : ℤ) (φ (-(n : ℤ)) - φ (-(n : ℤ) - 1)) 1 := by
      simpa only [sub_add_cancel] using hφ (-(n : ℤ) - 1)
    have h := ih.sub hs
    convert h using 1
    all_goals ring

theorem AdmissibleChargeMesh.interval_modEq {M : ℕ} {φ : ℤ → ℤ}
    (hφ : AdmissibleChargeMesh M φ) (a b : ℤ) :
    Int.ModEq (M : ℤ) (φ b - φ a) (b - a) := by
  have h := (hφ.modEq_from_zero b).sub (hφ.modEq_from_zero a)
  convert h using 1
  all_goals ring

/-- Divisors of M divide stretched intervals whenever they divide the original interval. -/
theorem AdmissibleChargeMesh.dvd_interval {M : ℕ} {φ : ℤ → ℤ}
    (hφ : AdmissibleChargeMesh M φ) (n a b : ℤ) (hnM : n ∣ (M : ℤ))
    (hn : n ∣ b - a) : n ∣ φ b - φ a := by
  have hd := hnM.trans (hφ.interval_modEq a b).dvd
  have h := dvd_sub hn hd
  convert h using 1
  all_goals ring

def stretchedLatticeBox {d : ℕ} (φ : Fin d → ℤ → ℤ) (B : HalfOpenLatticeBox d) :
    HalfOpenLatticeBox d := ⟨fun i => φ i (B.lower i), fun i => φ i (B.upper i)⟩





/-- A vanishing geometric factor makes every longer factor depend only on
the length residue; this hypothesis holds on each axis in dimension three. -/
theorem geometricFactor_eq_mod_of_zero {A : Type*} [CommSemiring A] (x : A) (M n : ℕ)
    (hzero : geometricFactor x M = 0) : geometricFactor x n = geometricFactor x (n % M) := by
  nth_rw 1 [← Nat.mod_add_div n M]
  rw [geometricFactor_add, geometricFactor_mul, hzero, zero_mul, mul_zero, add_zero]

theorem geometricFactor_eq_of_modEq_of_zero {A : Type*} [CommSemiring A]
    (x : A) (M a b : ℕ) (hzero : geometricFactor x M = 0) (hab : Nat.ModEq M a b) :
    geometricFactor x a = geometricFactor x b := by
  rw [geometricFactor_eq_mod_of_zero x M a hzero, geometricFactor_eq_mod_of_zero x M b hzero]
  exact congrArg (geometricFactor x) hab

theorem unit_zpow_eq_of_modEq_of_geometricFactor_zero {A : Type*} [CommRing A]
    (x : Aˣ) (M : ℕ) (hzero : geometricFactor (x : A) M = 0)
    (a b : ℤ) (hab : Int.ModEq (M : ℤ) a b) : x ^ a = x ^ b := by
  have hpval : (x : A) ^ M = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, ← geometricFactor, hzero, zero_mul]
  have hp : x ^ M = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hpval)
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp hab
  rw [ht, zpow_add, zpow_mul, zpow_natCast, hp, one_zpow, mul_one]

/-- The exact Laurent factor of an interval with an integer lower endpoint. -/
def intervalFactorCharge {A : Type*} [CommRing A] (x : Aˣ) (a : ℤ) (n : ℕ) : A :=
  ((x ^ a : Aˣ) : A) * geometricFactor (x : A) n

def boxFactorCharge {d : ℕ} (P : Finset (Box d)) (anchor : Site d) (side : Fin d → ℕ) :
    RectangleChargeRing P := ∏ i : Fin d, intervalFactorCharge (chargeCoordinate P i) (anchor i) (side i)

private def chargeLatticeUnitHom {d : ℕ} (P : Finset (Box d)) :
    Multiplicative (Site d) →* (RectangleChargeRing P)ˣ :=
  (Units.map (Ideal.Quotient.mk (rectangleChargeIdeal P)).toMonoidHom).comp
    (AddMonoidAlgebra.of ℤ (Site d)).toHomUnits

private theorem chargeLatticeUnitHom_eq_prod {d : ℕ} (P : Finset (Box d)) (u : Site d) :
    chargeLatticeUnitHom P (Multiplicative.ofAdd u) =
      ∏ i : Fin d, (chargeCoordinate P i) ^ (u i) := by
  have hu : u = ∑ i : Fin d, u i • (Pi.single i (1 : ℤ) : Site d) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = chargeLatticeUnitHom P (Multiplicative.ofAdd
        (∑ i : Fin d, u i • (Pi.single i (1 : ℤ) : Site d))) := congrArg _ (congrArg Multiplicative.ofAdd hu)
    _ = ∏ i : Fin d, chargeLatticeUnitHom P
        (Multiplicative.ofAdd (u i • (Pi.single i (1 : ℤ) : Site d))) := by rw [ofAdd_sum, map_prod]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [ofAdd_zsmul, map_zpow]
      rfl

/-- The multivariate factor expression is the actual finite-region charge,
including boxes with negative anchors or zero side lengths. -/
theorem finiteRegionCharge_eq_boxFactorCharge {d : ℕ} (P : Finset (Box d))
    (anchor : Site d) (side : Fin d → ℕ) :
    finiteRegionCharge P (runGeometryCells (runGeometryBox anchor side)) = boxFactorCharge P anchor side := by
  have hm : Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial anchor) =
      ∏ i : Fin d, (((chargeCoordinate P i) ^ anchor i : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) := by
    change ((chargeLatticeUnitHom P (Multiplicative.ofAdd anchor) : (RectangleChargeRing P)ˣ) :
      RectangleChargeRing P) = _
    rw [chargeLatticeUnitHom_eq_prod]
    exact map_prod (Units.coeHom (RectangleChargeRing P)) _ _
  rw [finiteRegionCharge_runGeometryBox, hm, rectangleCharge_eq_prod, ← Finset.prod_mul_distrib]
  rfl

/-- Exact individual translated-box charge invariance in dimension three. -/
theorem TwoAxisCondition.boxFactorCharge_eq_of_modEq_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (a b : Site 3) (r s : Fin 3 → ℕ)
    (hab : ∀ i, Int.ModEq (M : ℤ) (a i) (b i)) (hrs : ∀ i, Nat.ModEq M (r i) (s i)) :
    boxFactorCharge P a r = boxFactorCharge P b s := by
  apply Finset.prod_congr rfl
  intro i _
  unfold intervalFactorCharge
  rw [unit_zpow_eq_of_modEq_of_geometricFactor_zero _ M (hP.singleAxisCharge_eq_zero i M hM)
    (a i) (b i) (hab i)]
  rw [geometricFactor_eq_of_modEq_of_zero _ M _ _ (hP.singleAxisCharge_eq_zero i M hM) (hrs i)]

theorem TwoAxisCondition.finiteRegionCharge_eq_of_box_modEq_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (a b : Site 3) (r s : Fin 3 → ℕ)
    (hab : ∀ i, Int.ModEq (M : ℤ) (a i) (b i)) (hrs : ∀ i, Nat.ModEq M (r i) (s i)) :
    finiteRegionCharge P (runGeometryCells (runGeometryBox a r)) =
      finiteRegionCharge P (runGeometryCells (runGeometryBox b s)) := by
  rw [finiteRegionCharge_eq_boxFactorCharge, finiteRegionCharge_eq_boxFactorCharge]
  exact hP.boxFactorCharge_eq_of_modEq_three M hM a b r s hab hrs

def latticeBoxSideLengths {d : ℕ} (B : HalfOpenLatticeBox d) : Fin d → ℕ :=
  fun i => (B.upper i - B.lower i).toNat

theorem runGeometryBox_sideLengths_eq {d : ℕ} (B : HalfOpenLatticeBox d)
    (hordered : ∀ i, B.lower i ≤ B.upper i) :
    runGeometryBox B.lower (latticeBoxSideLengths B) = B := by
  apply HalfOpenLatticeBox.ext
  · rfl
  · funext i
    change B.lower i + ((B.upper i - B.lower i).toNat : ℤ) = B.upper i
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hordered i))]
    ring















end ContinuousRectangleTilings



-- Prove2me | Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators
-- name    : RectangleTilingsFaceChargeGenerators
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:34.238288+00:00
-- url     : https://prove2.me/theorems/54d6c6da-9c7f-56f1-83e3-ec6858f8c1aa
-- title:
--   RectangleTilingsFaceChargeGenerators

import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator

/-!
# Fixed-face fragment charges generate the three-dimensional charge group

The normal interval always ends at the cut zero. Its depth is bounded by
the original normal side; depths zero and the full side contribute zero.
No arbitrary ring coefficients are included among the generators.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem intervalFactorCharge_negative_succ_sub {A : Type*} [CommRing A]
    (x : Aˣ) (n : ℕ) :
    intervalFactorCharge x (-((n + 1 : ℕ) : ℤ)) (n + 1) -
      intervalFactorCharge x (-(n : ℤ)) n = ((x ^ (-((n + 1 : ℕ) : ℤ)) : Aˣ) : A) := by
  have hs : geometricFactor (x : A) (n + 1) = 1 + (x : A) * geometricFactor (x : A) n := by
    simpa only [geometricFactor, Finset.sum_range_one, pow_zero, pow_one, Nat.add_comm 1 n] using
      geometricFactor_add (x : A) 1 n
  have hp : x ^ (-((n + 1 : ℕ) : ℤ)) * x = x ^ (-(n : ℤ)) := by
    calc
      _ = x ^ (-((n + 1 : ℕ) : ℤ)) * x ^ (1 : ℤ) := by rw [zpow_one]
      _ = x ^ (-((n + 1 : ℕ) : ℤ) + 1) := (zpow_add x _ _).symm
      _ = _ := by congr 1; omega
  have hpval : ((x ^ (-((n + 1 : ℕ) : ℤ)) : Aˣ) : A) * (x : A) =
      ((x ^ (-(n : ℤ)) : Aˣ) : A) := congrArg (fun u : Aˣ => (u : A)) hp
  unfold intervalFactorCharge
  rw [hs, mul_add, mul_one, ← mul_assoc, hpval]
  ring

/-- The full original tile relation makes its transverse factor periodic
with the original normal side, even before imposing the global M-period. -/
theorem unit_zpow_mul_eq_of_modEq_of_full_factor_zero {A : Type*} [CommRing A]
    (x : Aˣ) (B : A) (r : ℕ) (hfull : geometricFactor (x : A) r * B = 0)
    (a b : ℤ) (hab : Int.ModEq (r : ℤ) a b) :
    ((x ^ a : Aˣ) : A) * B = ((x ^ b : Aˣ) : A) * B := by
  have hpow : (x : A) ^ r * B = B := by
    have hsub : ((x : A) ^ r - 1) * B = 0 := by
      rw [← geom_sum_mul, ← geometricFactor]
      calc
        geometricFactor (x : A) r * ((x : A) - 1) * B =
            (geometricFactor (x : A) r * B) * ((x : A) - 1) := by ring
        _ = 0 := by rw [hfull, zero_mul]
    rw [sub_mul, one_mul] at hsub
    exact sub_eq_zero.mp hsub
  let f (k : ℤ) := ((x ^ k : Aˣ) : A) * B
  have hper : Function.Periodic f (r : ℤ) := by
    intro k
    simp only [f, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
    rw [mul_assoc, hpow]
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp hab
  have hp : f (a + t * (r : ℤ)) = f a := by simpa using (hper.int_mul t) a
  have heq : a + t * (r : ℤ) = b := by rw [ht]; ring
  rw [heq] at hp
  exact hp.symm

def faceChargeMonomial {d : ℕ} (P : Finset (Box d)) (u : Site d) : RectangleChargeRing P :=
  Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial u)

theorem faceChargeMonomial_add {d : ℕ} (P : Finset (Box d)) (u v : Site d) :
    faceChargeMonomial P (u + v) = faceChargeMonomial P u * faceChargeMonomial P v := by
  simp only [faceChargeMonomial, latticeMonomial_add, map_mul]

theorem faceChargeMonomial_axis {d : ℕ} (P : Finset (Box d)) (i : Fin d) (k : ℤ) :
    faceChargeMonomial P (Pi.single i k) =
      (((chargeCoordinate P i) ^ k : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) := by
  let H : Multiplicative (Site d) →* (RectangleChargeRing P)ˣ :=
    (Units.map (Ideal.Quotient.mk (rectangleChargeIdeal P)).toMonoidHom).comp
      (AddMonoidAlgebra.of ℤ (Site d)).toHomUnits
  have hs : (Pi.single i k : Site d) = k • (Pi.single i (1 : ℤ) : Site d) := by
    funext j
    by_cases hji : j = i <;> simp [Pi.single_apply, hji]
  change ((H (Multiplicative.ofAdd (Pi.single i k)) : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) = _
  rw [hs, ofAdd_zsmul, map_zpow]
  rfl

def faceTransverseFactor (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3) (R : ↥P) :
    RectangleChargeRing P :=
  geometricFactor (chargeCoordinate P (axes 1) : RectangleChargeRing P) (R.val (axes 1) : ℕ) *
    geometricFactor (chargeCoordinate P (axes 2) : RectangleChargeRing P) (R.val (axes 2) : ℕ)

/-- A transverse original-tile factor times the exact interval [−n,0). -/
def faceFragmentCharge (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (v : Site 3) (n : ℕ) : RectangleChargeRing P :=
  faceChargeMonomial P v * intervalFactorCharge (chargeCoordinate P (axes 0)) (-(n : ℤ)) n *
    faceTransverseFactor P axes R

def fixedFaceChargeGenerators (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3) :
    Set (RectangleChargeRing P) :=
  {z | ∃ (R : ↥P) (v : Site 3), v (axes 0) = 0 ∧
    ∃ n : ℕ, n ≤ (R.val (axes 0) : ℕ) ∧ z = faceFragmentCharge P axes R v n}

def fixedFaceChargeGroup (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3) :
    AddSubgroup (RectangleChargeRing P) := AddSubgroup.closure (fixedFaceChargeGenerators P axes)

def faceFragmentSides (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3) (R : ↥P) (n : ℕ) : Fin 3 → ℕ :=
  Function.update (fun i => (R.val i : ℕ)) (axes 0) n

def faceFragmentBox (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3) (R : ↥P)
    (v : Site 3) (n : ℕ) : HalfOpenLatticeBox 3 :=
  runGeometryBox (v + Pi.single (axes 0) (-(n : ℤ))) (faceFragmentSides P axes R n)



theorem rectangleCharge_faceFragmentSides (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (n : ℕ) :
    rectangleCharge P (faceFragmentSides P axes R n) =
      geometricFactor (chargeCoordinate P (axes 0) : RectangleChargeRing P) n *
        faceTransverseFactor P axes R := by
  have h10 : axes 1 ≠ axes 0 := axes.injective.ne (by decide : (1 : Fin 3) ≠ 0)
  have h20 : axes 2 ≠ axes 0 := axes.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  rw [rectangleCharge_eq_prod, ← Equiv.prod_comp axes]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, faceFragmentSides, Function.update_self]
  change geometricFactor (chargeCoordinate P (axes 0) : RectangleChargeRing P) n *
    (geometricFactor (chargeCoordinate P (axes 1) : RectangleChargeRing P)
      (Function.update (fun i => (R.val i : ℕ)) (axes 0) n (axes 1)) *
    geometricFactor (chargeCoordinate P (axes 2) : RectangleChargeRing P)
      (Function.update (fun i => (R.val i : ℕ)) (axes 0) n (axes 2))) = _
  rw [Function.update_of_ne h10, Function.update_of_ne h20]
  rfl

/-- The generators are charges of literal boxes ending at the fixed face. -/
theorem finiteRegionCharge_faceFragmentBox (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (v : Site 3) (n : ℕ) :
    finiteRegionCharge P (runGeometryCells (faceFragmentBox P axes R v n)) =
      faceFragmentCharge P axes R v n := by
  unfold faceFragmentBox
  rw [finiteRegionCharge_runGeometryBox, rectangleCharge_faceFragmentSides]
  rw [latticeMonomial_add, map_mul]
  have haxis := faceChargeMonomial_axis P (axes 0) (-(n : ℤ))
  unfold faceChargeMonomial at haxis
  rw [haxis]
  unfold faceFragmentCharge intervalFactorCharge faceChargeMonomial
  simp only [mul_assoc]

theorem faceFragmentCharge_mem (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (v : Site 3) (hv : v (axes 0) = 0) (n : ℕ) (hn : n ≤ (R.val (axes 0) : ℕ)) :
    faceFragmentCharge P axes R v n ∈ fixedFaceChargeGroup P axes :=
  AddSubgroup.subset_closure ⟨R, v, hv, n, hn, rfl⟩

theorem faceTransverseFactor_full_relation (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3) (R : ↥P) :
    geometricFactor (chargeCoordinate P (axes 0) : RectangleChargeRing P) (R.val (axes 0) : ℕ) *
      faceTransverseFactor P axes R = 0 := by
  have h := rectangleCharge_eq_zero_of_mem R.property
  rw [rectangleCharge_eq_prod, ← Equiv.prod_comp axes] at h
  simpa only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] using h

theorem faceFragmentCharge_zero (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3) (R : ↥P) (v : Site 3) :
    faceFragmentCharge P axes R v 0 = 0 := by simp [faceFragmentCharge, intervalFactorCharge, geometricFactor]

theorem faceFragmentCharge_full (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3) (R : ↥P) (v : Site 3) :
    faceFragmentCharge P axes R v (R.val (axes 0) : ℕ) = 0 := by
  unfold faceFragmentCharge intervalFactorCharge
  rw [mul_assoc, mul_assoc, faceTransverseFactor_full_relation, mul_zero, mul_zero]

theorem faceFragmentCharge_succ_sub (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (v : Site 3) (n : ℕ) :
    faceFragmentCharge P axes R v (n + 1) - faceFragmentCharge P axes R v n =
      faceChargeMonomial P v *
        (((chargeCoordinate P (axes 0)) ^ (-((n + 1 : ℕ) : ℤ)) : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) *
          faceTransverseFactor P axes R := by
  simpa only [faceFragmentCharge, mul_sub, sub_mul] using
    congrArg (fun y => faceChargeMonomial P v * y * faceTransverseFactor P axes R)
      (intervalFactorCharge_negative_succ_sub (chargeCoordinate P (axes 0)) n)

theorem normal_negative_translate_mem_fixedFace (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (v : Site 3) (hv : v (axes 0) = 0) (n : ℕ)
    (hn : 0 < n) (hle : n ≤ (R.val (axes 0) : ℕ)) :
    faceChargeMonomial P v *
      (((chargeCoordinate P (axes 0)) ^ (-(n : ℤ)) : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) *
        faceTransverseFactor P axes R ∈ fixedFaceChargeGroup P axes := by
  have hns : n - 1 + 1 = n := by omega
  have hmem := (fixedFaceChargeGroup P axes).sub_mem
    (faceFragmentCharge_mem P axes R v hv (n - 1 + 1) (by omega))
    (faceFragmentCharge_mem P axes R v hv (n - 1) (by omega))
  rw [faceFragmentCharge_succ_sub, hns] at hmem
  exact hmem

theorem normal_translate_mem_fixedFace (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (v : Site 3) (hv : v (axes 0) = 0) (k : ℤ) :
    faceChargeMonomial P v *
      (((chargeCoordinate P (axes 0)) ^ k : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) *
        faceTransverseFactor P axes R ∈ fixedFaceChargeGroup P axes := by
  let r : ℕ := R.val (axes 0)
  have hr : (0 : ℤ) < r := by exact_mod_cast (R.val (axes 0)).property
  obtain ⟨q, hq, hmod⟩ := Int.existsUnique_equiv_nat k hr
  have hqr : q < r := by exact_mod_cast hq
  let n := r - q
  have hn : 0 < n ∧ n ≤ r := by dsimp [n]; omega
  have hneg : -(n : ℤ) = (q : ℤ) - (r : ℤ) := by
    dsimp [n]
    rw [Nat.cast_sub (Nat.le_of_lt hqr)]
    ring
  have hshift : Int.ModEq (r : ℤ) ((q : ℤ) - r) (q : ℤ) := by simp
  have hkn : Int.ModEq (r : ℤ) k (-(n : ℤ)) := by
    rw [hneg]
    exact hmod.symm.trans hshift.symm
  have heq := unit_zpow_mul_eq_of_modEq_of_full_factor_zero (chargeCoordinate P (axes 0))
    (faceTransverseFactor P axes R) r (faceTransverseFactor_full_relation P axes R) k (-(n : ℤ)) hkn
  have h := normal_negative_translate_mem_fixedFace P axes R v hv n hn.1 hn.2
  rw [mul_assoc, heq]
  simpa only [mul_assoc] using h

theorem monomial_transverseFactor_mem_fixedFace (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3)
    (R : ↥P) (u : Site 3) :
    faceChargeMonomial P u * faceTransverseFactor P axes R ∈ fixedFaceChargeGroup P axes := by
  let v : Site 3 := Function.update u (axes 0) 0
  have hv : v (axes 0) = 0 := Function.update_self _ _ _
  have hu : u = v + Pi.single (axes 0) (u (axes 0)) := by
    funext i
    by_cases hi : i = axes 0
    · subst i
      simp [v]
    · simp [v, hi]
  rw [hu, faceChargeMonomial_add, faceChargeMonomial_axis]
  exact normal_translate_mem_fixedFace P axes R v hv (u (axes 0))

/-- Arbitrary quotient coefficients are reduced to integer sums of Laurent
monomials; they were not silently included among the face generators. -/
theorem coefficient_mul_transverseFactor_mem_fixedFace (P : Finset (Box 3))
    (axes : Fin 3 ≃ Fin 3) (R : ↥P) (c : RectangleChargeRing P) :
    c * faceTransverseFactor P axes R ∈ fixedFaceChargeGroup P axes := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine AddMonoidAlgebra.induction_on
    (p := fun f : LaurentRing 3 => Ideal.Quotient.mk (rectangleChargeIdeal P) f *
      faceTransverseFactor P axes R ∈ fixedFaceChargeGroup P axes) f ?_ ?_ ?_
  · intro u
    exact monomial_transverseFactor_mem_fixedFace P axes R u
  · intro f g hf hg
    rw [map_add, add_mul]
    exact (fixedFaceChargeGroup P axes).add_mem hf hg
  · intro z f hf
    simpa [Algebra.smul_def, mul_assoc] using (fixedFaceChargeGroup P axes).zsmul_mem hf z

/-- Every fixed-face fragment group is the complete three-dimensional
charge quotient under P. The face orientation is completely arbitrary. -/
theorem TwoAxisCondition.fixedFaceChargeGroup_eq_top {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (axes : Fin 3 ≃ Fin 3) : fixedFaceChargeGroup P axes = ⊤ := by
  let S : Set (RectangleChargeRing P) := Set.range (faceTransverseFactor P axes)
  have hdist : axes 1 ≠ axes 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (axes.injective h)
  have hset : S = (fun R : Box 3 =>
      geometricFactor (chargeCoordinate P (axes 1) : RectangleChargeRing P) (R (axes 1) : ℕ) *
        geometricFactor (chargeCoordinate P (axes 2) : RectangleChargeRing P) (R (axes 2) : ℕ)) ''
          (P : Set (Box 3)) := by
    ext z
    constructor
    · rintro ⟨R, rfl⟩
      exact ⟨R.val, R.property, rfl⟩
    · rintro ⟨R, hR, rfl⟩
      exact ⟨⟨R, hR⟩, rfl⟩
  have hspan : Ideal.span S = ⊤ := by
    rw [hset]
    exact hP.geometricFactorSpan_eq_top hdist (chargeCoordinate P (axes 1) : RectangleChargeRing P)
      (chargeCoordinate P (axes 2) : RectangleChargeRing P)
  have hmem (x : RectangleChargeRing P) (hx : x ∈ Ideal.span S) :
      ∀ c : RectangleChargeRing P, c * x ∈ fixedFaceChargeGroup P axes := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨R, rfl⟩ := hx
      exact fun c => coefficient_mul_transverseFactor_mem_fixedFace P axes R c
    | zero =>
      intro c
      simpa only [mul_zero] using (fixedFaceChargeGroup P axes).zero_mem
    | add x y hx hy ihx ihy =>
      intro c
      rw [mul_add]
      exact (fixedFaceChargeGroup P axes).add_mem (ihx c) (ihy c)
    | smul a x hx ih =>
      intro c
      change c * (a * x) ∈ fixedFaceChargeGroup P axes
      rw [← mul_assoc]
      exact ih (c * a)
  have hone : (1 : RectangleChargeRing P) ∈ Ideal.span S := by rw [hspan]; exact Submodule.mem_top
  apply top_unique
  intro c _
  simpa only [mul_one] using hmem 1 hone c

theorem TwoAxisCondition.mem_fixedFaceChargeGroup {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (axes : Fin 3 ≃ Fin 3) (c : RectangleChargeRing P) :
    c ∈ fixedFaceChargeGroup P axes := by
  rw [hP.fixedFaceChargeGroup_eq_top axes]
  exact AddSubgroup.mem_top c



theorem TwoAxisCondition.faceChargeMonomial_eq_of_modEq_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M)
    (v w : Site 3) (hvw : ∀ i, Int.ModEq (M : ℤ) (v i) (w i)) :
    faceChargeMonomial P v = faceChargeMonomial P w := by
  have h := hP.finiteRegionCharge_eq_of_box_modEq_three M hM v w (fun _ => 1) (fun _ => 1)
    hvw (fun _ => Nat.ModEq.refl 1)
  rw [finiteRegionCharge_runGeometryBox, finiteRegionCharge_runGeometryBox] at h
  simpa only [rectangleCharge_eq_prod, geometricFactor, Finset.sum_range_one, pow_zero,
    Finset.prod_const_one, mul_one, faceChargeMonomial] using h

theorem TwoAxisCondition.faceFragmentCharge_eq_of_transverse_modEq {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (axes : Fin 3 ≃ Fin 3) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M) (R : ↥P)
    (v w : Site 3) (hvw : ∀ i, Int.ModEq (M : ℤ) (v i) (w i)) (n : ℕ) :
    faceFragmentCharge P axes R v n = faceFragmentCharge P axes R w n := by
  unfold faceFragmentCharge
  rw [hP.faceChargeMonomial_eq_of_modEq_three M hM v w hvw]

/-- A fixed finite catalogue: original tile, transverse residue phase, and
normal depth bounded by that original tile's side. The unused normal phase
is ignored, so every catalogue box still ends at the fixed face zero. -/
abbrev FaceChargeCatalogueIndex (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3) (M : ℕ) :=
  Σ R : ↥P, (Fin 3 → Fin M) × Fin ((R.val (axes 0) : ℕ) + 1)

def faceCatalogueAnchor (axes : Fin 3 ≃ Fin 3) {M : ℕ} (phase : Fin 3 → Fin M) : Site 3 :=
  Function.update (fun i => ((phase i).val : ℤ)) (axes 0) 0

def faceCatalogueCharge (P : Finset (Box 3)) (axes : Fin 3 ≃ Fin 3) (M : ℕ)
    (a : FaceChargeCatalogueIndex P axes M) : RectangleChargeRing P :=
  faceFragmentCharge P axes a.1 (faceCatalogueAnchor axes a.2.1) a.2.2.val

theorem range_faceCatalogueCharge_subset_generators (P : Finset (Box 3))
    (axes : Fin 3 ≃ Fin 3) (M : ℕ) :
    Set.range (faceCatalogueCharge P axes M) ⊆ fixedFaceChargeGenerators P axes := by
  rintro z ⟨a, rfl⟩
  exact ⟨a.1, faceCatalogueAnchor axes a.2.1, Function.update_self _ _ _, a.2.2.val,
    by have h := a.2.2.isLt; omega, rfl⟩

theorem TwoAxisCondition.fixedFaceChargeGenerators_eq_range_catalogue {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (axes : Fin 3 ≃ Fin 3) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M) :
    fixedFaceChargeGenerators P axes = Set.range (faceCatalogueCharge P axes M) := by
  apply Set.Subset.antisymm _ (range_faceCatalogueCharge_subset_generators P axes M)
  rintro z ⟨R, v, hv, n, hn, rfl⟩
  have hMZ : (0 : ℤ) < M := by exact_mod_cast hMpos
  let phase (i : Fin 3) : Fin M := ⟨(v i % (M : ℤ)).toNat, by
    have hmod : v i % (M : ℤ) < M := Int.emod_lt_of_pos _ hMZ
    have hnmod : 0 ≤ v i % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hMZ)
    have hnat : (((v i % (M : ℤ)).toNat : ℕ) : ℤ) < M := by rw [Int.toNat_of_nonneg hnmod]; exact hmod
    exact_mod_cast hnat⟩
  have hphase (i : Fin 3) : Int.ModEq (M : ℤ) (v i) (faceCatalogueAnchor axes phase i) := by
    by_cases hi : i = axes 0
    · subst i
      simpa only [faceCatalogueAnchor, Function.update_self, hv] using (Int.ModEq.refl (0 : ℤ) :
        Int.ModEq (M : ℤ) 0 0)
    · have hnmod : 0 ≤ v i % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hMZ)
      simpa only [faceCatalogueAnchor, Function.update_of_ne hi, phase, Int.toNat_of_nonneg hnmod] using
        (Int.mod_modEq (v i) (M : ℤ)).symm
  refine ⟨⟨R, phase, ⟨n, by omega⟩⟩, ?_⟩
  exact (hP.faceFragmentCharge_eq_of_transverse_modEq axes M hM R v (faceCatalogueAnchor axes phase) hphase n).symm



end ContinuousRectangleTilings



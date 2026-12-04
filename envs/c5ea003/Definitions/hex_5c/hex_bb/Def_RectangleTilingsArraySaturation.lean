-- Prove2me | Definitions.hex_5c.hex_bb.Def_RectangleTilingsArraySaturation
-- name    : RectangleTilingsArraySaturation
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:53:41.983573+00:00
-- url     : https://prove2.me/theorems/5cbb712d-6bea-576a-b0bc-f89fe846c0ce
-- title:
--   RectangleTilingsArraySaturation

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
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
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators

/-!
# Saturation of the positive-height array presentation

The original array ideal is saturated under multiplication by the height
variable. Only the transverse period rods are imposed; no normal period
relation is added. Its polynomial quotient therefore injects into the
corresponding Laurent quotient.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

def footprintPolynomialIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    Ideal (Polynomial (Base M)) := (footprintIdeal P M i).map Polynomial.C

instance relationIdeal_isTwoSided (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    (relationIdeal P M i).IsTwoSided := by
  constructor
  intro a b ha
  have he : a * b = b * a := by ring
  rw [he]
  exact (relationIdeal P M i).mul_mem_left b ha













def laurentRelationIdeal (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    Ideal (LaurentPolynomial (Base M)) := (relationIdeal P M i).map Polynomial.toLaurent

instance laurentRelationIdeal_isTwoSided (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    (laurentRelationIdeal P M i).IsTwoSided := by
  constructor
  intro a b ha
  have he : a * b = b * a := by ring
  rw [he]
  exact (laurentRelationIdeal P M i).mul_mem_left b ha



/-- The positive polynomial quotient embeds in the original-height
Laurent presentation, without adding a normal period relation. -/
def positiveToLaurentQuotient (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    (Polynomial (Base M) ⧸ relationIdeal P M i) →+*
      (LaurentPolynomial (Base M) ⧸ laurentRelationIdeal P M i) :=
  Ideal.Quotient.lift (relationIdeal P M i)
    ((Ideal.Quotient.mk (laurentRelationIdeal P M i)).comp Polynomial.toLaurent)
    (fun _ hf => (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ hf))

@[simp] theorem positiveToLaurentQuotient_mk (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (f : Polynomial (Base M)) :
    positiveToLaurentQuotient P M i (Ideal.Quotient.mk (relationIdeal P M i) f) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i) (Polynomial.toLaurent f) := rfl





private def baseHeightMonomialHom (M : ℕ+) (i : Fin 4) :
    Multiplicative (Site 4) →* LaurentPolynomial (Base M) where
  toFun u := AddMonoidAlgebra.single (u.toAdd i)
    (faceChargeMonomial (periodPalette M) (Fin.removeNth i u.toAdd))
  map_one' := by
    change AddMonoidAlgebra.single (0 : ℤ) (Ideal.Quotient.mk
      (rectangleChargeIdeal (periodPalette M)) (latticeMonomial (0 : Site 3))) = 1
    have h : latticeMonomial (0 : Site 3) = 1 := map_one (AddMonoidAlgebra.of ℤ (Site 3))
    rw [h, map_one]
    rfl
  map_mul' u v := by
    rw [AddMonoidAlgebra.single_mul_single]
    change AddMonoidAlgebra.single (u.toAdd i + v.toAdd i)
      (faceChargeMonomial (periodPalette M) (Fin.removeNth i u.toAdd + Fin.removeNth i v.toAdd)) = _
    rw [faceChargeMonomial_add]

/-- Split a real four-dimensional Laurent charge into its literal height
exponent and its transverse coefficient in the period base. -/
def baseHeightLaurentHom (M : ℕ+) (i : Fin 4) :
    LaurentRing 4 →+* LaurentPolynomial (Base M) :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _) (baseHeightMonomialHom M i)
    (fun _ _ => Commute.intCast_left)

theorem baseHeightLaurentHom_monomial (M : ℕ+) (i : Fin 4) (u : Site 4) :
    baseHeightLaurentHom M i (latticeMonomial u) =
      LaurentPolynomial.C (faceChargeMonomial (periodPalette M) (Fin.removeNth i u)) *
        LaurentPolynomial.T (u i) := by
  unfold baseHeightLaurentHom latticeMonomial
  rw [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  exact LaurentPolynomial.single_eq_C_mul_T _ _

theorem baseHeightLaurentHom_transverse (M : ℕ+) (i : Fin 4) (j : Fin 3) :
    baseHeightLaurentHom M i (coordinateMonomial (i.succAbove j) : LaurentRing 4) =
      LaurentPolynomial.C (chargeCoordinate (periodPalette M) j : Base M) := by
  change baseHeightLaurentHom M i (latticeMonomial (Pi.single (i.succAbove j) 1)) = _
  rw [← insertZeroSite_single, baseHeightLaurentHom_monomial, insertZeroSite_apply_normal,
    LaurentPolynomial.T_zero, mul_one]
  have he : Fin.removeNth i (insertZeroSite i (Pi.single j 1)) = Pi.single j 1 := by
    funext k
    exact insertZeroSite_apply_transverse i (Pi.single j 1) k
  rw [he]
  rfl

theorem baseHeightLaurentHom_normal (M : ℕ+) (i : Fin 4) :
    baseHeightLaurentHom M i (coordinateMonomial i : LaurentRing 4) = LaurentPolynomial.T 1 := by
  change baseHeightLaurentHom M i (latticeMonomial (Pi.single i 1)) = _
  rw [baseHeightLaurentHom_monomial]
  have he : Fin.removeNth (α := fun _ : Fin 4 => ℤ) i (Pi.single i (1 : ℤ) : Site 4) = (0 : Site 3) := by
    funext j
    simp [Fin.removeNth, Fin.succAbove_ne]
  rw [he]
  have hz : faceChargeMonomial (periodPalette M) (0 : Site 3) = 1 := by
    change Ideal.Quotient.mk _ (latticeMonomial (0 : Site 3)) = 1
    rw [show latticeMonomial (0 : Site 3) = 1 from map_one (AddMonoidAlgebra.of ℤ (Site 3)), map_one]
  simp only [hz, map_one, one_mul, Pi.single_eq_same]

theorem baseHeightLaurentHom_rectangle (M : ℕ+) (i : Fin 4) (side : Fin 4 → ℕ) :
    baseHeightLaurentHom M i (rectangleLaurentPolynomial side) =
      geometricFactor (LaurentPolynomial.T 1) (side i) *
        LaurentPolynomial.C (rectangleCharge (periodPalette M) (fun j => side (i.succAbove j))) := by
  rw [rectangleLaurentPolynomial, map_prod, Fin.prod_univ_succAbove _ i,
    map_geometricFactor, baseHeightLaurentHom_normal]
  congr 1
  rw [rectangleCharge_eq_prod, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_geometricFactor, baseHeightLaurentHom_transverse, ← map_geometricFactor]

theorem baseHeightLaurentHom_tile {P : Finset (Box 4)} (M : ℕ+) (i : Fin 4) (R : ↥P) :
    baseHeightLaurentHom M i (rectangleLaurentPolynomial (fun j => (R.val j : ℕ))) =
      Polynomial.toLaurent (originalRelation M i R) := by
  rw [baseHeightLaurentHom_rectangle, originalRelation, map_mul, Polynomial.toLaurent_C,
    map_geometricFactor, Polynomial.toLaurent_X]
  unfold deleteAxisBox
  ring

/-- The actual original four-dimensional charge quotient maps to the
period-base Laurent array presentation. -/
def regionChargeToArrayLaurent (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4) :
    RectangleChargeRing P →+* (LaurentPolynomial (Base M) ⧸ laurentRelationIdeal P M i) :=
  Ideal.Quotient.lift (rectangleChargeIdeal P)
    ((Ideal.Quotient.mk (laurentRelationIdeal P M i)).comp (baseHeightLaurentHom M i)) (by
      intro f hf
      have hle : rectangleChargeIdeal P ≤ RingHom.ker
          ((Ideal.Quotient.mk (laurentRelationIdeal P M i)).comp (baseHeightLaurentHom M i)) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨R, hR, rfl⟩
        change Ideal.Quotient.mk (laurentRelationIdeal P M i)
          (baseHeightLaurentHom M i (rectangleLaurentPolynomial (fun j => (R j : ℕ)))) = 0
        rw [baseHeightLaurentHom_tile M i (⟨R, hR⟩ : ↥P)]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨R, hR⟩, rfl⟩)
      exact RingHom.mem_ker.mp (hle hf))

@[simp] theorem regionChargeToArrayLaurent_mk (P : Finset (Box 4)) (M : ℕ+) (i : Fin 4)
    (f : LaurentRing 4) :
    regionChargeToArrayLaurent P M i (Ideal.Quotient.mk (rectangleChargeIdeal P) f) =
      Ideal.Quotient.mk (laurentRelationIdeal P M i) (baseHeightLaurentHom M i f) := rfl















end ContinuousRectangleTilings.ProjectedArray



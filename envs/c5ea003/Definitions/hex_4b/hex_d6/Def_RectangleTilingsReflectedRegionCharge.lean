-- Prove2me | Definitions.hex_4b.hex_d6.Def_RectangleTilingsReflectedRegionCharge
-- name    : RectangleTilingsReflectedRegionCharge
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:55:53.850107+00:00
-- url     : https://prove2.me/theorems/4bd6730f-0ea7-5ceb-9e38-11ecbbd7b6e2
-- title:
--   RectangleTilingsReflectedRegionCharge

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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_6e.hex_13.Def_RectangleTilingsAssembly
import Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry

/-! Reflection acts on the genuine rectangle charge quotient. The
linear part preserves the tile ideal because every reflected tile is
again an actual tile of the same palette. The affine part is its
literal translation monomial, rather than an identification of the
two unreflected charges. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def axisNegation {d : ℕ} (axis : Fin d) : Site d →+ Site d where
  toFun u := Function.update u axis (-u axis)
  map_zero' := by funext j; by_cases h : j = axis <;> simp [h]
  map_add' u v := by
    funext j
    by_cases h : j = axis
    · subst j; simp only [Function.update_self, Pi.add_apply]; abel
    · simp only [Function.update_of_ne h, Pi.add_apply]

def axisNegationLaurent {d : ℕ} (axis : Fin d) : LaurentRing d →+* LaurentRing d :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (axisNegation axis)

theorem axisNegationLaurent_monomial {d : ℕ} (axis : Fin d) (u : Site d) :
    axisNegationLaurent axis (latticeMonomial u) = latticeMonomial (axisNegation axis u) := by
  exact AddMonoidAlgebra.mapDomain_single

private theorem axisNegation_eq_reflectSite {d : ℕ} (axis : Fin d) (u : Site d) :
    axisNegation axis u = reflectSite axis 1 u := by
  funext j
  by_cases h : j = axis
  · subst j; simp [axisNegation, reflectSite]
  · simp [axisNegation, reflectSite, Function.update_of_ne h]

 theorem axisNegationLaurent_originTile {d : ℕ} (axis : Fin d)
    (P : Finset (Box d)) (R : Box d) (hR : R ∈ P) :
    Ideal.Quotient.mk (rectangleChargeIdeal P)
      (axisNegationLaurent axis (rectangleLaurentPolynomial fun j => (R j : ℕ))) = 0 := by
  let T : AnchoredBox P := ⟨⟨R, hR⟩, 0⟩
  have hRegion : reflectRegion axis 1 T.finsetCells = (T.reflect axis 1).finsetCells := by
    ext u
    rw [mem_reflectRegion]
    exact (T.reflect_mem_finsetCells_iff axis 1 (reflectSite axis 1 u)).symm.trans (by
      rw [reflectSite_involutive])
  have hQ := (T.reflect axis 1).finiteRegionCharge_eq_zero
  rw [← hRegion] at hQ
  rw [rectangleLaurentPolynomial_eq_sum_offsets, map_sum, map_sum]
  convert hQ using 1
  unfold finiteRegionCharge reflectRegion AnchoredBox.finsetCells
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Equiv.toEmbedding_apply,
    axisNegationLaurent_monomial, axisNegation_eq_reflectSite, reflectSiteEquiv, T, zero_add]
  rfl

def axisNegationChargeMap {d : ℕ} (axis : Fin d) (P : Finset (Box d)) :
    RectangleChargeRing P →+* RectangleChargeRing P :=
  Ideal.Quotient.lift (rectangleChargeIdeal P)
    ((Ideal.Quotient.mk (rectangleChargeIdeal P)).comp (axisNegationLaurent axis)) (by
      intro x hx
      have hLe : rectangleChargeIdeal P ≤ RingHom.ker
          ((Ideal.Quotient.mk (rectangleChargeIdeal P)).comp (axisNegationLaurent axis)) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨R, hR, rfl⟩
        exact RingHom.mem_ker.mpr (axisNegationLaurent_originTile axis P R hR)
      exact RingHom.mem_ker.mp (hLe hx))



def reflectedChargeMap {d : ℕ} (P : Finset (Box d)) (axis : Fin d) (center : ℤ) :
    RectangleChargeRing P →+ RectangleChargeRing P where
  toFun q := Ideal.Quotient.mk (rectangleChargeIdeal P)
    (latticeMonomial (Pi.single axis (center - 1))) * axisNegationChargeMap axis P q
  map_zero' := by rw [map_zero, mul_zero]
  map_add' a b := by rw [map_add, mul_add]







end ContinuousRectangleTilings



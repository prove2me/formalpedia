-- Prove2me | Definitions.hex_79.hex_99.Def_RectangleTilingsReindexFiniteCharge
-- name    : RectangleTilingsReindexFiniteCharge
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:55:14.62877+00:00
-- url     : https://prove2.me/theorems/79996996-d202-52c7-a7f1-6b06eae67faa
-- title:
--   RectangleTilingsReindexFiniteCharge

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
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
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_b7.hex_18.Def_RectangleTilingsReindexFiniteTiling
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors

/-! Exact region charge is equivariant under ambient axis permutations. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {m n : ℕ}

def reindexLaurent (e : Fin m ≃ Fin n) : LaurentRing n →+* LaurentRing m :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (reindexSite e).toAddMonoidHom

theorem reindexLaurent_monomial (e : Fin m ≃ Fin n) (u : Site n) :
    reindexLaurent e (latticeMonomial u) = latticeMonomial (reindexSite e u) := by
  change AddMonoidAlgebra.mapDomain (reindexSite e).toAddMonoidHom
    (AddMonoidAlgebra.single u (1 : ℤ)) = AddMonoidAlgebra.single (reindexSite e u) 1
  exact AddMonoidAlgebra.mapDomain_single

theorem reindexLaurent_coordinate (e : Fin m ≃ Fin n) (i : Fin n) :
    reindexLaurent e (coordinateMonomial i : LaurentRing n) =
      (coordinateMonomial (e.symm i) : LaurentRing m) := by
  change reindexLaurent e (latticeMonomial (Pi.single i 1)) =
    latticeMonomial (Pi.single (e.symm i) 1)
  rw [reindexLaurent_monomial]
  congr 1
  funext j
  have h : e j = i ↔ j = e.symm i := by
    rw [← Equiv.apply_eq_iff_eq e, Equiv.apply_symm_apply]
  simp [Pi.single_apply, h]

theorem reindexLaurent_rectangle (e : Fin m ≃ Fin n) (side : Fin n → ℕ) :
    reindexLaurent e (rectangleLaurentPolynomial side) = rectangleLaurentPolynomial (side ∘ e) := by
  unfold rectangleLaurentPolynomial
  rw [map_prod, ← Equiv.prod_comp e]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_geometricFactor, reindexLaurent_coordinate, Equiv.symm_apply_apply]
  rfl

def reindexChargeMap (e : Fin m ≃ Fin n) (P : Finset (Box n)) :
    RectangleChargeRing P →+* RectangleChargeRing (reindexPalette e P) :=
  Ideal.Quotient.lift (rectangleChargeIdeal P)
    ((Ideal.Quotient.mk (rectangleChargeIdeal (reindexPalette e P))).comp (reindexLaurent e)) (by
      intro x hx
      have hLe : rectangleChargeIdeal P ≤ RingHom.ker
          ((Ideal.Quotient.mk (rectangleChargeIdeal (reindexPalette e P))).comp (reindexLaurent e)) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨R, hR, rfl⟩
        apply RingHom.mem_ker.mpr
        rw [RingHom.comp_apply, reindexLaurent_rectangle]
        exact rectangleCharge_eq_zero_of_mem (Finset.mem_map.mpr ⟨R, hR, rfl⟩ :
          reindexBox e R ∈ reindexPalette e P)
      exact RingHom.mem_ker.mp (hLe hx))

@[simp] theorem reindexChargeMap_monomial (e : Fin m ≃ Fin n) (P : Finset (Box n)) (u : Site n) :
    reindexChargeMap e P (Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial u)) =
      Ideal.Quotient.mk (rectangleChargeIdeal (reindexPalette e P)) (latticeMonomial (reindexSite e u)) := by
  unfold reindexChargeMap
  rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, reindexLaurent_monomial]





end ContinuousRectangleTilings



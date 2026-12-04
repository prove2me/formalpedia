-- Prove2me | Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
-- name    : RectangleTilingsCommonTransportBlocks
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:24:18.856889+00:00
-- url     : https://prove2.me/theorems/7f36c644-48b9-5b4b-88f6-3abbeb82107e
-- title:
--   RectangleTilingsCommonTransportBlocks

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
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_0e.hex_d6.Def_RectangleTilingsRoutedFatComplex
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Exact projected charge and positive lifting on common-transport blocks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- In three dimensions a single periodic side neutralizes a literal
box in the charge quotient, at every absolute coordinate phase. -/
theorem TwoAxisCondition.finiteRegionCharge_periodicSide_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j) (time : Fin 3)
    (hPeriod : (M : ℤ) ∣ B.upper time - B.lower time) :
    finiteRegionCharge Q B.finsetCells = 0 := by
  let side := latticeBoxSideLengths B
  have hside : (side time : ℤ) = B.upper time - B.lower time :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hB time))
  have hn : M ∣ side time := by
    have h : (M : ℤ) ∣ (side time : ℤ) := hside.symm ▸ hPeriod
    exact_mod_cast h
  have hm := finiteRegionCharge_eq_boxFactorCharge Q B.lower side
  rw [runGeometryBox_sideLengths_eq B hB] at hm
  change finiteRegionCharge Q B.finsetCells = _ at hm
  rw [hm, boxFactorCharge]
  apply Finset.prod_eq_zero (Finset.mem_univ time)
  unfold intervalFactorCharge
  obtain ⟨f, hf⟩ := geometricFactor_dvd_of_dvd (chargeCoordinate Q time : RectangleChargeRing Q) hn
  rw [hf, hQ.singleAxisCharge_eq_zero time M hM, zero_mul, mul_zero]





end ContinuousRectangleTilings



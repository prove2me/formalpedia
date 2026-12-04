-- Prove2me | Definitions.hex_5d.hex_09.Def_RectangleTilingsStationaryEnclosureAnnuli
-- name    : RectangleTilingsStationaryEnclosureAnnuli
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:37:29.83262+00:00
-- url     : https://prove2.me/theorems/5d099b3f-8b2c-55c4-920e-7acab8ecf778
-- title:
--   RectangleTilingsStationaryEnclosureAnnuli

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_c8.hex_a6.Def_RectangleTilingsLargeHoleAnnulus
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Independently tiled collars for charge-neutral stationary rods. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace ContinuousRectangleTilings

/-- A projected box is neutral as soon as one literal width is a
multiple of the common period. No alignment of the other endpoints is needed. -/
theorem TwoAxisCondition.latticeBoxCharge_zero_of_one_multiple_side_three
    {Q : Finset (Box 3)} (hQ : TwoAxisCondition Q) (M : ℕ)
    (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j)
    (i : Fin 3) (hi : (M : ℤ) ∣ B.upper i - B.lower i) :
    finiteRegionCharge Q B.finsetCells = 0 := by
  let n := latticeBoxSideLengths B
  have hCast : ((n i : ℕ) : ℤ) = B.upper i - B.lower i :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hB i))
  have hn : M ∣ n i := Int.natCast_dvd_natCast.mp (hCast.symm ▸ hi)
  have he := finiteRegionCharge_eq_boxFactorCharge Q B.lower n
  rw [runGeometryBox_sideLengths_eq _ hB] at he
  change finiteRegionCharge Q B.finsetCells = _ at he
  rw [he]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  obtain ⟨t, ht⟩ := geometricFactor_dvd_of_dvd (chargeCoordinate Q i : RectangleChargeRing Q) hn
  rw [intervalFactorCharge, ht, hQ.singleAxisCharge_eq_zero i M hM, zero_mul, mul_zero]



end ContinuousRectangleTilings



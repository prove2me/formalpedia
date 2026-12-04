-- Prove2me | Definitions.hex_28.hex_ad.Def_RectangleTilingsPeriodicStreamPair
-- name    : RectangleTilingsPeriodicStreamPair
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:24:51.444494+00:00
-- url     : https://prove2.me/theorems/28adcc71-ba5c-5e7c-80ff-43485b3e6c37
-- title:
--   RectangleTilingsPeriodicStreamPair

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Opposite literal stream clips retain zero projected charge after phase relocation. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem TwoAxisCondition.latticeBoxCharge_translate_periodic_three {Q : Finset (Box 3)}
    (hQ : TwoAxisCondition Q) (M : ℕ) (hM : ∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 3) (hB : ∀ j, B.lower j ≤ B.upper j)
    (shift : Site 3) (hShift : ∀ j, (M : ℤ) ∣ shift j) :
    finiteRegionCharge Q (B.translate shift).finsetCells = finiteRegionCharge Q B.finsetCells := by
  have hOrdered (j : Fin 3) : (B.translate shift).lower j ≤ (B.translate shift).upper j := by
    change shift j + B.lower j ≤ shift j + B.upper j
    have h := hB j
    omega
  have hLen (j : Fin 3) : latticeBoxSideLengths (B.translate shift) j = latticeBoxSideLengths B j := by
    change (shift j + B.upper j - (shift j + B.lower j)).toNat = (B.upper j - B.lower j).toNat
    congr 1
    ring
  have hAnchor (j : Fin 3) : Int.ModEq (M : ℤ) ((B.translate shift).lower j) (B.lower j) := by
    change Int.ModEq (M : ℤ) (shift j + B.lower j) (B.lower j)
    simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr (hShift j)).add (Int.ModEq.refl (B.lower j))
  have h := hQ.finiteRegionCharge_eq_of_box_modEq_three M hM (B.translate shift).lower B.lower
    (latticeBoxSideLengths (B.translate shift)) (latticeBoxSideLengths B) hAnchor
    (fun j => (hLen j) ▸ Nat.ModEq.refl _)
  rw [runGeometryBox_sideLengths_eq _ hOrdered, runGeometryBox_sideLengths_eq _ hB] at h
  exact h



end ContinuousRectangleTilings



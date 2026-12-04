-- Prove2me | Theorems.hex_bd.hex_ed.Thm_ContinuousRectangleTilings_ProjectedArray_exists_positivePrescribedNeutralArrayBirth_four
-- name    : ContinuousRectangleTilings.ProjectedArray.exists_positivePrescribedNeutralArrayBirth_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:07:30.390347+00:00
-- url     : https://prove2.me/theorems/bdedce08-7fc8-588f-ad9c-7df186e0cef5
-- title:
--   Positive prescribed neutral array birth
-- statement:
--   A neutral family of arrays at prescribed separated positions has a positive birth strip at the specified height. The output is the literal array tail together with bounded grouped top ports, with a positive tiling of the remaining strip.
-- source:
--   Lean project Theorems/RectangleTilingsPrescribedArrayBirth.lean, lines 15–107. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Finset.Sort
import Definitions.hex_85.hex_cb.Def_RectangleTilingsGroupedArrayConverters
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_de.hex_42.Def_RectangleTilingsArrayInventory
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Realize a neutral array birth at prescribed physical anchors. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray

open scoped BigOperators

variable {P : Finset (Box 4)}

theorem ContinuousRectangleTilings.ProjectedArray.exists_positivePrescribedNeutralArrayBirth_four (hP : TwoAxisCondition P) (M : ℕ+) (i : Fin 4)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ lower upper minScale : ℕ,
      0 < lower ∧ 0 < upper ∧ 0 < minScale ∧
      ∀ scale : ℕ, minScale ≤ scale → Nat.ModEq (M : ℕ) scale 1 →
      ∀ maxCount : ℕ, ∃ margin room bound : ℕ, 0 < margin ∧
      ∀ {n : ℕ}, n ≤ maxCount → ∀ (placed : Fin n → Atom P) (B : HalfOpenLatticeBox 3)
        (start : ℤ) (k height : ℕ),
        (∀ j, (placed j).height = k) → inventoryCharge M i (indexedArrayInventory placed) = 0 →
        lower ≤ k → k + upper ≤ height → (M : ℕ) ∣ height →
        (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
        (∀ j, (M : ℤ) ∣ B.upper j - B.lower j) →
        (∀ j t, B.lower t + (margin : ℤ) ≤ (arrayFootprint i (placed j) scale).lower t ∧
          (arrayFootprint i (placed j) scale).upper t + (margin : ℤ) ≤ B.upper t) →
        Pairwise (fun j t => (arrayFootprint i (placed j) scale).SeparatedBy
          (arrayFootprint i (placed t) scale) (margin : ℤ)) →
        ∃ R : GroupedArrayTopExports P M i upper bound (start + (k : ℤ)) (start + (height : ℤ))
            (B.finsetCells \ arrayRowBase i scale placed),
          FiniteRegionTiling P (extrudedRegion i start height B.finsetCells \
            (arrayOutputTail Finset.univ i scale start height placed ∪ R.region)) := by sorry

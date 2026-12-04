-- Prove2me | Theorems.hex_a6.hex_d9.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveInsetCapFourCellRelay_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positiveInsetCapFourCellRelay_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:25:26.811358+00:00
-- url     : https://prove2.me/theorems/a6d9160f-068a-5468-adc3-101adfd8ac36
-- title:
--   Positive cap relay across four projected cells
-- statement:
--   Within a three-dimensional cap chart with four adjacent cells and the required aperture and depth bounds, the body and inset cap export through the actual far layer of the tail. The output has the opposite finite-region charge, and its union with the body and cap tiles by the palette.
-- source:
--   Lean project Theorems/RectangleTilingsActualCapFourCellRelay.lean, lines 11–105. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_89.hex_38.Def_RectangleTilingsCapFourCellRelayChart
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! An actual early phase cap followed by the four literal relay cells. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positiveInsetCapFourCellRelay_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth faceWidth oldHeight fat clear : ℕ,
      0 < depth ∧ 0 < faceWidth ∧ 0 < oldHeight ∧ 0 < fat ∧ 0 < clear ∧ (M : ℕ) ∣ oldHeight ∧
    ∀ buffer lateGap outputHeight : ℕ,
      clear ≤ buffer → clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ outputHeight →
    ∀ (C F : HalfOpenLatticeBox 2) (cut : ℤ) (capHeight : ℕ) (upper : Bool),
      F.IsNestedIn C → depth ≤ capHeight → (∀ j, (faceWidth : ℤ) ≤ F.upper j - F.lower j) →
    ∀ cell : Fin 4 → HalfOpenLatticeBox 3,
    let cap := inwardCapPrism cut capHeight (!upper) C
    let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
    let tail := cell 3
    cell 0 = inwardCapPrism cut (oldHeight + buffer) upper F →
    (∀ v j, (fat : ℤ) ≤ (cell v).upper j - (cell v).lower j) →
    (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) →
    FatRectangularFaceAdjacent fat (cell 0) (cell 1) →
    FatRectangularFaceAdjacent fat (cell 1) (cell 2) →
    FatRectangularFaceAdjacent fat (cell 2) (cell 3) →
    Disjoint body cap.finsetCells →
    Disjoint cap.finsetCells (tail.farLayerBox 0 upper outputHeight).finsetCells →
    Disjoint body (tail.farLayerBox 0 upper outputHeight).finsetCells →
    ((a * (M : ℕ) + lateGap : ℕ) : ℤ) ≤ tail.upper 0 - tail.lower 0 →
    (∀ j ≠ (0 : Fin 3), (projectedOutletWindowWidth M a K lateGap : ℤ) ≤ tail.upper j - tail.lower j) →
    ∃ X : ExteriorReceiver P M a K lateGap tail,
      X.source = tail ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = outputHeight ∧
      (∀ j : Fin 2, tail.lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ tail.upper j.succ) ∧
      FiniteRegionTiling P ((cap.finsetCells ∪ body) ∪ X.output) ∧
      finiteRegionCharge P X.output = -finiteRegionCharge P (cap.finsetCells ∪ body) := by sorry

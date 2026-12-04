-- Prove2me | Theorems.hex_39.hex_18.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveSelectedCapEscapeWithLead_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positiveSelectedCapEscapeWithLead_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:51:47.844716+00:00
-- url     : https://prove2.me/theorems/39181df6-0bbb-5dde-b5c4-c50c23979032
-- title:
--   Positive selected cap escape with a terminal lead
-- statement:
--   An inset cap corner at a selected aligned location has a positive four-cell escape relay and a terminal exterior receiver. The relay body has zero charge and the receiver's output charge cancels the actual corner cap, with its frame in the lead cell.
-- source:
--   Lean project Theorems/RectangleTilingsPositiveSelectedCapEscapeWithLead.lean, lines 15–123. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_4c.hex_33.Def_RectangleTilingsCapCornerEscapeChain
import Definitions.hex_92.hex_63.Def_RectangleTilingsCapCornerLeadTail
import Definitions.hex_13.hex_17.Def_RectangleTilingsCapCornerLeadGeometry
import Definitions.hex_89.hex_38.Def_RectangleTilingsCapFourCellRelayChart
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Tile the literal cap and its selected four-cell escape through the
outgoing face of the extended receiver. The extra lead is periodic. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positiveSelectedCapEscapeWithLead_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth meshMin columnMin fat clear : ℕ,
      0 < depth ∧ 0 < meshMin ∧ 0 < columnMin ∧ 0 < fat ∧ 0 < clear ∧
    ∀ lateGap outputHeight : ℕ, clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ outputHeight →
    ∀ (C : HalfOpenLatticeBox 2) (q : Site 2) (cut z : ℤ)
      (capHeight height wide lead : ℕ) (upper lowerWall : Bool),
    depth ≤ capHeight → (∀ j, (meshMin : ℤ) ≤ C.upper j - C.lower j) →
    max fat (a * (M : ℕ) + lateGap) ≤ height →
    max fat (projectedOutletWindowWidth M a K lateGap) ≤ wide →
    (if upper then z + (height : ℤ) + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ z) →
    (if lowerWall then C.upper 1 + (fat : ℤ) ≤ q 1
      else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.lower 1) →
    z ≡ cut [ZMOD (M : ℤ)] → (M : ℕ) ∣ height → (M : ℕ) ∣ lead →
    let cap := inwardCapPrism cut capHeight (!upper) C
    let cell := capEscapeLeadCell C q cut z height wide lead upper lowerWall
    let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
    finiteRegionCharge P body = 0 ∧
    ∃ X : ExteriorReceiver P M a K lateGap (cell 3),
      X.source = cell 3 ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = outputHeight ∧
      (∀ j : Fin 2, (cell 3).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
        X.frame.frame.box.upper j.succ ≤ (cell 3).upper j.succ) ∧
      FiniteRegionTiling P ((cap.finsetCells ∪ body) ∪ X.output) ∧
      finiteRegionCharge P X.output = -finiteRegionCharge P cap.finsetCells := by sorry

-- Prove2me | Theorems.hex_a6.hex_35.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_oneSidedNativeOutlets_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_oneSidedNativeOutlets_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:49:38.061669+00:00
-- url     : https://prove2.me/theorems/a635cb9d-f5e6-5671-94dc-6a3b19d78727
-- title:
--   One-sided native outlets with old holes
-- statement:
--   A native escape prism with finitely many bounded old holes has a positive outlet from the actual target-square prism in either orientation. The frame stays inside the target square, and the output charge cancels the native escape region minus the original holes.
-- source:
--   Lean project Theorems/RectangleTilingsOneSidedNativeOutlets.lean, lines 16–119. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_b1.hex_bf.Def_RectangleTilingsTerminalEscapeExterior
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! An actual grouped cap inventory enters a native branch at its literal
producer face. The branch never requires padding into that producer. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_oneSidedNativeOutlets_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ (packetGap packetHeight : ℕ) (mesh : ℕ+),
      clear ≤ packetGap → a * M + packetGap ≤ packetHeight → fat ≤ mesh →
      2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
      ∀ (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ) (height : ℕ),
      (mesh : ℕ) ≤ height → (∀ j, (mesh : ℤ) ≤ T.upper j - T.lower j) →
      (T.upper 0 + (mesh : ℤ) ≤ q 0 ∨ q 0 + (mesh : ℤ) + mesh ≤ T.lower 0) →
      (∀ v ∈ live mesh T q y, ∀ j,
        (mesh : ℤ) ≤ (primitive mesh T q y v).upper j - (primitive mesh T q y v).lower j) →
      ∀ (oldN : ℕ) (old : Fin oldN → HalfOpenLatticeBox 3), oldN ≤ oldCount →
      (∀ p, (old p).IsNestedIn (tailPrismBox start height T)) →
      (∀ p j, (minimum : ℤ) ≤ (old p).upper j - (old p).lower j ∧
        (old p).upper j - (old p).lower j ≤ (oldBound : ℤ)) →
      (∀ p, (old p).lower 0 = start ∨ (clear : ℤ) ≤ (old p).lower 0 - start) →
      (∀ p, (old p).upper 0 = start + (height : ℤ) ∨ (clear : ℤ) ≤ start + (height : ℤ) - (old p).upper 0) →
      (∀ p j, (clear : ℤ) ≤ (old p).lower j.succ - T.lower j ∧
        (clear : ℤ) ≤ T.upper j - (old p).upper j.succ) →
      Pairwise (fun p r => (old p).SeparatedBy (old r) (clear : ℤ)) →
      ∀ reflected : Bool,
      ∃ X : ExteriorReceiver P M a K packetGap (tailPrismBox start height (hull mesh T q y)),
        X.source = tailPrismBox start height (square mesh q) ∧ X.axis = 0 ∧ X.reflected = reflected ∧
        X.height = packetHeight ∧
        (∀ j : Fin 2, q j ≤ X.frame.frame.box.lower j.succ ∧ X.frame.frame.box.upper j.succ ≤ q j + (mesh : ℤ)) ∧
        FiniteRegionTiling P ((tailPrismCells start height (cells mesh T q y) \
          Finset.univ.biUnion (fun p => (old p).finsetCells)) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P
          (tailPrismCells start height (cells mesh T q y) \ Finset.univ.biUnion (fun p => (old p).finsetCells)) := by sorry

-- Prove2me | Theorems.hex_f9.hex_fe.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_boundedCapCollar_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_boundedCapCollar_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:05:48.0793+00:00
-- url     : https://prove2.me/theorems/f9fe6403-3416-519d-840a-a1181f31de22
-- title:
--   A bounded primitive collar with cap wall margins
-- statement:
--   Choose an outer cap collar and its inner physical box under uniform size and clearance bounds. The collar gives a family of positively certified primitives, each with the requested normal wall padding. Geometry outside the outer collar stays separated from the inner box.
-- source:
--   Lean project Theorems/RectangleTilingsBoundedCapCollar.lean, lines 17–123. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual bounded-column collars with late workspace and fixed
original physical thickness. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000

noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open StationaryColumnCollar

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_boundedCapCollar_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (radius : ℤ) (hRadius : 0 ≤ radius)
    (pad : ℕ) :
    ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (A F : HalfOpenLatticeBox 3) (movie : Fin 4) (start : ℤ) (height W margin : ℕ) (space : ℤ),
      F.IsNestedIn A → (∀ j, (threshold : ℤ) ≤ F.upper j - F.lower j) →
      (∀ j, F.upper j - F.lower j < A.upper j - A.lower j) →
      (∀ j, (F.lower j = A.lower j ∨ ((W + max margin pad : ℕ) : ℤ) ≤ F.lower j - A.lower j) ∧
        (F.upper j = A.upper j ∨ ((W + max margin pad : ℕ) : ℤ) ≤ A.upper j - F.upper j)) →
      (M : ℕ) ∣ W → threshold ≤ W → threshold ≤ height →
      0 ≤ space → space + 2 * radius + (M : ℤ) < (W : ℤ) →
      let E := ambientColumnCollar A F W
      F.IsNestedIn E ∧ E.IsNestedIn A ∧
      (∀ j, (W : ℤ) ≤ E.upper j - E.lower j) ∧
      (∀ j, F.lower j - E.lower j ≤ (W : ℤ) ∧ E.upper j - F.upper j ≤ (W : ℤ)) ∧
      (∀ j,
        (E.lower j = A.lower j ∨ (margin : ℤ) ≤ E.lower j - A.lower j) ∧
        (E.upper j = A.upper j ∨ (margin : ℤ) ≤ A.upper j - E.upper j)) ∧
      (∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn A → (∀ j, Q.lower j < Q.upper j) →
        Q.SeparatedBy E 0 → Q.SeparatedBy F space) ∧
      ∃ S : CapCollarPrimitives P M movie start height radius space E F,
        ∀ p, let j := S.normal p
          (S.box p).lower j ≥ A.lower j + (pad : ℤ) ∧ (S.box p).upper j + (pad : ℤ) ≤ A.upper j := by sorry

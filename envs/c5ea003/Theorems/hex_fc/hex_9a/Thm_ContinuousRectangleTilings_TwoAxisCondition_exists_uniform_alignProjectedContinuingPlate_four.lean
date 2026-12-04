-- Prove2me | Theorems.hex_fc.hex_9a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniform_alignProjectedContinuingPlate_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_alignProjectedContinuingPlate_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:46:07.223237+00:00
-- url     : https://prove2.me/theorems/fc9ae0d3-2da5-583d-a8fc-83987a411e55
-- title:
--   Phase alignment of a continuing plate with a positive collar
-- statement:
--   Enlarge a projected continuing plate only along the selected phase axis. The new ends of its clipped section have the specified residues, original ends outside the window stay fixed, the enlargement is bounded, and the four-dimensional extrusion of the added projected material tiles positively.
-- source:
--   Lean project Theorems/RectangleTilingsAlignedProjectedContinuingPlate.lean, lines 13–115. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Data.Finset.Sort
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Align the actual stationary carrier using its already periodic
movie interval and a perpendicular periodic side from positive padding. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniform_alignProjectedContinuingPlate_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
    ∀ (A B : HalfOpenLatticeBox 3) (movie : Fin 4) (axis helper : Fin 3)
      (time : ℤ) (height : ℕ) (start finish phase : ℤ),
      axis ≠ helper → (M : ℕ) ∣ height → C ≤ height →
      ((M : ℤ) ∣ B.upper helper - B.lower helper) →
      (∀ j ≠ axis, (C : ℤ) ≤ B.upper j - B.lower j) →
      B.IsNestedIn A →
      A.lower axis ≤ start → finish ≤ A.upper axis → start ≤ finish →
      start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
      B.lower axis < finish → start < B.upper axis →
      (B.lower axis ≤ start ∨ (C : ℤ) + (M : ℤ) ≤ B.lower axis - start) →
      (finish ≤ B.upper axis ∨ (C : ℤ) + (M : ℤ) ≤ finish - B.upper axis) →
      ∃ E : HalfOpenLatticeBox 3, E.IsNestedIn A ∧ B.IsNestedIn E ∧
        max start (E.lower axis) ≡ phase [ZMOD (M : ℤ)] ∧
        min finish (E.upper axis) ≡ phase [ZMOD (M : ℤ)] ∧
        (E.lower axis < start → E.lower axis = B.lower axis) ∧
        (finish < E.upper axis → E.upper axis = B.upper axis) ∧
        (∀ j ≠ axis, E.lower j = B.lower j ∧ E.upper j = B.upper j) ∧
        (∀ j, B.lower j - E.lower j < (C : ℤ) + (M : ℤ) ∧
          E.upper j - B.upper j < (C : ℤ) + (M : ℤ)) ∧
        FiniteRegionTiling P (extrudedRegion movie time height (E.finsetCells \ B.finsetCells)) := by sorry

-- Prove2me | Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
-- name    : RectangleTilingsStartingCollarPieceWidths
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:44:51.575825+00:00
-- url     : https://prove2.me/theorems/b4250a9d-e8e7-5ab6-98a2-5a6f3b50ccc2
-- title:
--   RectangleTilingsStartingCollarPieceWidths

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_d1.hex_dc.Def_RectangleTilingsStartingCollarProjectedWrapper
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A single width lower bound suffices for every positive collar piece. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.StartingColumnCollar

theorem positivePiece_widths (C : StartingColumnCollar) (minimum : ℕ)
    (hFoot : ∀ j, minimum ≤ C.footprintWidth j)
    (hCollar : ∀ k, minimum ≤ C.collarWidth k)
    (hExt : ∀ k, minimum ≤ C.extensionWidth k) :
    (∀ k j, (minimum : ℤ) ≤ (C.extension k).upper j - (C.extension k).lower j) ∧
    (∀ j, (minimum : ℤ) ≤ C.corner.upper j - C.corner.lower j) ∧
    (∀ k j, (minimum : ℤ) ≤ (C.wrapperRemainder k).upper j - (C.wrapperRemainder k).lower j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k j
    fin_cases k <;> fin_cases j <;>
      simp [extension, openCornerRect_width, Nat.cast_add] <;>
      first | exact hFoot _ | exact hCollar _ | exact hExt _
  · intro j
    fin_cases j <;>
      simp [corner, openCornerRect_width, Nat.cast_add] <;>
      first | exact hFoot _ | exact hCollar _
  · intro k j
    fin_cases k <;> fin_cases j <;>
      simp [wrapperRemainder, openCornerRect_width, Nat.cast_add] <;>
      first | exact hFoot _ | exact hCollar _ | exact hExt _

end ContinuousRectangleTilings.StartingColumnCollar



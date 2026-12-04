-- Prove2me | Theorems.hex_47.hex_53.Thm_ContinuousRectangleTilings_exists_uniform_outerCapAuxiliaryCover
-- name    : ContinuousRectangleTilings.exists_uniform_outerCapAuxiliaryCover
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:53:19.367129+00:00
-- url     : https://prove2.me/theorems/47536f62-ca16-5fd8-895d-6075006122a4
-- title:
--   A uniform auxiliary cover of an outer cap with real wall contacts
-- statement:
--   For the auxiliary palette built from the period and two coprime long lengths, the theorem gives a bounded primitive cover of a neutral three-dimensional cap box with finitely many disjoint holes. The holes may meet the ambient boundary, with the other endpoints meeting the stated clearance bounds.
-- source:
--   Lean project Theorems/RectangleTilingsUniformOuterCapCover.lean, lines 13–135. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and count-first bounds (lines 194–204).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A uniform auxiliary cover of one literal box with boundary-attached reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open BoundedHoleSchedule

theorem ContinuousRectangleTilings.exists_uniform_outerCapAuxiliaryCover (M c d : ℕ+) (hcd : Nat.Coprime c d) (width : ℕ)
    (hc : width ≤ c) (hd : width ≤ d) :
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ countBound oldBound : ℕ,
      ∃ fat margin bound : ℕ, 0 < fat ∧
      ∀ {ι : Type} (B : HalfOpenLatticeBox 3) (old : Finset ι) (H : ι → HalfOpenLatticeBox 3),
      old.card ≤ countBound → (∀ j, (fat : ℤ) ≤ B.upper j - B.lower j) →
      (∀ p ∈ old, (H p).IsNestedIn B) →
      (∀ p ∈ old, ∀ j, (minimum : ℤ) ≤ (H p).upper j - (H p).lower j ∧
        (H p).upper j - (H p).lower j ≤ (oldBound : ℤ)) →
      (∀ p ∈ old, ∀ j,
        ((H p).lower j = B.lower j ∨ (margin : ℤ) ≤ (H p).lower j - B.lower j) ∧
        ((H p).upper j = B.upper j ∨ (margin : ℤ) ≤ B.upper j - (H p).upper j)) →
      ((old : Set ι).Pairwise fun p q => (H p).SeparatedBy (H q) (margin : ℤ)) →
      let U := B.finsetCells \ old.biUnion (fun p => (H p).finsetCells)
      finiteRegionCharge (auxiliaryBarPalette M c d) U = 0 →
      Nonempty (AuxiliaryBasePrimitiveCover M width bound U) := by sorry

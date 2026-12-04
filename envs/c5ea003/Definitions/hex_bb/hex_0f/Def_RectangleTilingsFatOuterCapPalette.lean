-- Prove2me | Definitions.hex_bb.hex_0f.Def_RectangleTilingsFatOuterCapPalette
-- name    : RectangleTilingsFatOuterCapPalette
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:52:43.635186+00:00
-- url     : https://prove2.me/theorems/bb0f191d-9134-5c4e-ba76-7918656fa3db
-- title:
--   RectangleTilingsFatOuterCapPalette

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
import Definitions.hex_cc.hex_11.Def_RectangleTilingsFatStretchedAuxCover
import Definitions.hex_82.hex_c8.Def_RectangleTilingsThickAuxiliaryPalette
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A sufficiently fat auxiliary cap palette with exactly the original period ideal. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

theorem exists_fatOuterCapPalette (M : ℕ+) (width : ℕ) :
    ∃ (Q : Finset (Box 3)) (N : ℕ+),
      TwoAxisCondition Q ∧ (M : ℕ) ∣ (N : ℕ) ∧
      (∀ R ∈ Q, ∀ j, (R j : ℕ) ∣ (N : ℕ)) ∧
      (∀ R ∈ Q, ∃ j : Fin 3, (M : ℕ) ∣ (R j : ℕ)) ∧
      (∀ R ∈ Q, ∀ j, width ≤ (R j : ℕ)) ∧
      rectangleChargeIdeal Q = rectangleChargeIdeal (periodPalette M) := by
  obtain ⟨c, d, _, hcd, _, _, hc, hd, _, _, _⟩ := exists_auxiliaryBarScales M width
  let a : ℕ+ := ⟨width + 1, Nat.succ_pos _⟩
  let b : ℕ+ := ⟨(a : ℕ) + 1, Nat.succ_pos _⟩
  let Q := thickAuxiliaryPalette M c d a
  let N : ℕ+ := (M * a) * b * c * d
  have hWidth : width ≤ (M : ℕ) * (a : ℕ) := by
    have hm := Nat.mul_le_mul_right (a : ℕ) M.pos
    rw [Nat.one_mul] at hm
    exact (Nat.le_succ width).trans hm
  have hShape (R : Box 3) (hR : R ∈ Q) := thickAuxiliaryPalette_shape M c d a hR
  refine ⟨Q, N, thickAuxiliaryPalette_twoAxisCondition M c d a hcd, ?_, ?_, ?_, ?_,
    thickAuxiliaryPalette_chargeIdeal M c d a hcd⟩
  · change (M : ℕ) ∣ (M : ℕ) * (a : ℕ) * (b : ℕ) * (c : ℕ) * (d : ℕ)
    refine ⟨(a : ℕ) * (b : ℕ) * (c : ℕ) * (d : ℕ), ?_⟩
    ring
  · intro R hR j
    change R ∈ auxiliaryBarPalette (M * a) c d ∪ auxiliaryBarPalette (M * b) c d at hR
    rcases Finset.mem_union.mp hR with ha | hb
    · apply (auxiliaryBar_commonPeriod (M * a) c d ha j).trans
      refine ⟨(b : ℕ), ?_⟩
      change (M : ℕ) * (a : ℕ) * (b : ℕ) * (c : ℕ) * (d : ℕ) =
        (M : ℕ) * (a : ℕ) * (c : ℕ) * (d : ℕ) * (b : ℕ)
      ring
    · apply (auxiliaryBar_commonPeriod (M * b) c d hb j).trans
      refine ⟨(a : ℕ), ?_⟩
      change (M : ℕ) * (a : ℕ) * (b : ℕ) * (c : ℕ) * (d : ℕ) =
        (M : ℕ) * (b : ℕ) * (c : ℕ) * (d : ℕ) * (a : ℕ)
      ring
  · intro R hR
    obtain ⟨j, hj, _, _⟩ := hShape R hR
    exact ⟨j, hj⟩
  · intro R hR j
    obtain ⟨k, _, hk, ht⟩ := hShape R hR
    by_cases he : j = k
    · exact he.symm ▸ hWidth.trans hk
    · rcases ht j he with h | h
      · rw [h]
        exact hc
      · rw [h]
        exact hd

end ContinuousRectangleTilings



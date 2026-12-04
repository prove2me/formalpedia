-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_runCapCollarBox
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:35:05.442+00:00
-- url     : https://prove2.me/submissions/368f1304-7c7e-414b-8927-ba47782113b7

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
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Extending the base of a run wrapper with positive cap space keeps
its original normal endpoints available for the eventual restoration. -/

set_option autoImplicit false

noncomputable section

namespace ContinuousRectangleTilings

/-- The long axis can end at arbitrary normal phases. If its remaining
boundary gap would be too small, the outside reserve absorbs that gap
all the way to the ambient face. The transverse margins retain their
periodic length and exact original face contacts. -/
theorem exists_runCapCollarBox_p2mProof_f93d143cb72a (ambient inner : HalfOpenLatticeBox 3) (normal : Fin 3)
    (M : ℕ+) (cutoff pad margin : ℕ) (hPad : cutoff ≤ pad)
    (hPadPeriod : (M : ℕ) ∣ pad) (hIn : inner.IsNestedIn ambient)
    (hIPer : ∀ j, (M : ℤ) ∣ inner.upper j - inner.lower j)
    (hLow : ∀ j,
      inner.lower j = ambient.lower j ∨
        ((if j = normal then cutoff else pad + margin : ℕ) : ℤ) ≤ inner.lower j - ambient.lower j)
    (hHigh : ∀ j,
      inner.upper j = ambient.upper j ∨
        ((if j = normal then cutoff else pad + margin : ℕ) : ℤ) ≤ ambient.upper j - inner.upper j) :
    ∃ outer : HalfOpenLatticeBox 3, inner.IsNestedIn outer ∧ outer.IsNestedIn ambient ∧
      (∀ j ≠ normal, (M : ℤ) ∣ outer.upper j - outer.lower j) ∧
      (∀ j, (inner.lower j - outer.lower j = 0 ∨ (cutoff : ℤ) ≤ inner.lower j - outer.lower j) ∧
        (outer.upper j - inner.upper j = 0 ∨ (cutoff : ℤ) ≤ outer.upper j - inner.upper j)) ∧
      (∀ j, (outer.lower j = ambient.lower j ∨ (pad : ℤ) ≤ inner.lower j - outer.lower j) ∧
        (outer.upper j = ambient.upper j ∨ (pad : ℤ) ≤ outer.upper j - inner.upper j)) ∧
      (∀ j, inner.lower j - outer.lower j ≤ ((pad + margin : ℕ) : ℤ) ∧
        outer.upper j - inner.upper j ≤ ((pad + margin : ℕ) : ℤ)) ∧
      (∀ j, (outer.lower j = ambient.lower j ∨ (margin : ℤ) ≤ outer.lower j - ambient.lower j) ∧
        (outer.upper j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - outer.upper j)) := by
  let growLow (j : Fin 3) := if j = normal then
    if inner.lower j - ambient.lower j ≤ ((pad + margin : ℕ) : ℤ) then ambient.lower j
      else inner.lower j - (pad : ℤ)
    else if inner.lower j = ambient.lower j then inner.lower j else inner.lower j - (pad : ℤ)
  let growHigh (j : Fin 3) := if j = normal then
    if ambient.upper j - inner.upper j ≤ ((pad + margin : ℕ) : ℤ) then ambient.upper j
      else inner.upper j + (pad : ℤ)
    else if inner.upper j = ambient.upper j then inner.upper j else inner.upper j + (pad : ℤ)
  let outer : HalfOpenLatticeBox 3 := ⟨growLow, growHigh⟩
  have hPad' : (cutoff : ℤ) ≤ pad := Int.ofNat_le.mpr hPad
  have low (j : Fin 3) : ambient.lower j ≤ growLow j ∧ growLow j ≤ inner.lower j ∧
      (inner.lower j - growLow j = 0 ∨ (cutoff : ℤ) ≤ inner.lower j - growLow j) ∧
      (growLow j = ambient.lower j ∨ (pad : ℤ) ≤ inner.lower j - growLow j) ∧
      inner.lower j - growLow j ≤ ((pad + margin : ℕ) : ℤ) ∧
      (growLow j = ambient.lower j ∨ (margin : ℤ) ≤ growLow j - ambient.lower j) := by
    have hj := hIn j
    have h := hLow j
    dsimp only [growLow]
    split
    · rename_i hn
      rw [if_pos hn] at h
      split <;> omega
    · rename_i hn
      rw [if_neg hn] at h
      split <;> omega
  have high (j : Fin 3) : inner.upper j ≤ growHigh j ∧ growHigh j ≤ ambient.upper j ∧
      (growHigh j - inner.upper j = 0 ∨ (cutoff : ℤ) ≤ growHigh j - inner.upper j) ∧
      (growHigh j = ambient.upper j ∨ (pad : ℤ) ≤ growHigh j - inner.upper j) ∧
      growHigh j - inner.upper j ≤ ((pad + margin : ℕ) : ℤ) ∧
      (growHigh j = ambient.upper j ∨ (margin : ℤ) ≤ ambient.upper j - growHigh j) := by
    have hj := hIn j
    have h := hHigh j
    dsimp only [growHigh]
    split
    · rename_i hn
      rw [if_pos hn] at h
      split <;> omega
    · rename_i hn
      rw [if_neg hn] at h
      split <;> omega
  have hPD : (M : ℤ) ∣ (pad : ℤ) := by exact_mod_cast hPadPeriod
  refine ⟨outer, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(low j).2.1, (hIn j).2.1, (high j).1⟩
  · intro j
    exact ⟨(low j).1, (low j).2.1.trans ((hIn j).2.1.trans (high j).1), (high j).2.1⟩
  · intro j hj
    have hl : (M : ℤ) ∣ inner.lower j - growLow j := by
      dsimp only [growLow]
      rw [if_neg hj]
      split
      · rw [sub_self]
        exact dvd_zero _
      · rw [sub_sub_cancel]
        exact hPD
    have hu : (M : ℤ) ∣ growHigh j - inner.upper j := by
      dsimp only [growHigh]
      rw [if_neg hj]
      split
      · rw [sub_self]
        exact dvd_zero _
      · rw [add_sub_cancel_left]
        exact hPD
    change (M : ℤ) ∣ growHigh j - growLow j
    have he : growHigh j - growLow j = growHigh j - inner.upper j +
      (inner.upper j - inner.lower j) + (inner.lower j - growLow j) := by omega
    rw [he]
    exact dvd_add (dvd_add hu (hIPer j)) hl
  · exact fun j => ⟨(low j).2.2.1, (high j).2.2.1⟩
  · exact fun j => ⟨(low j).2.2.2.1, (high j).2.2.2.1⟩
  · exact fun j => ⟨(low j).2.2.2.2.1, (high j).2.2.2.2.1⟩
  · exact fun j => ⟨(low j).2.2.2.2.2, (high j).2.2.2.2.2⟩






end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_runCapCollarBox_p2mProof_f93d143cb72a := @ContinuousRectangleTilings.exists_runCapCollarBox_p2mProof_f93d143cb72a

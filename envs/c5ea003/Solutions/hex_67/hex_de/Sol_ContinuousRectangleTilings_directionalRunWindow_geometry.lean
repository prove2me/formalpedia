-- Prove2me | solution 1 for ContinuousRectangleTilings.directionalRunWindow_geometry
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T08:15:29.966142+00:00
-- url     : https://prove2.me/submissions/b762631b-44e9-4389-a9e2-39902d96bdea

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Exact movie windows for long runs and the cap that they touch. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings





/-- A run can touch either cap. Extend its assigned band to that
literal outer face. A bounded movie width prevents touching both caps. -/
theorem directionalRunWindow_geometry_p2mProof_1cd6b4f5107c (ambient hole : HalfOpenLatticeBox 4) (movie normal : Fin 4)
    (hne : normal ≠ movie) (M minimum bound G bottom top padding : ℕ) (band : EventInterval)
    (hPhysical : DirectionalHoleAdmissible ambient hole movie M minimum bound G (.baseRun normal hne))
    (hWide : (bound : ℤ) < ambient.upper movie - ambient.lower movie)
    (hBand : ambient.lower movie + (bottom : ℤ) ≤ band.lower ∧ band.upper ≤ ambient.upper movie - (top : ℤ))
    (hLow : if hole.lower movie = ambient.lower movie then band.lower = ambient.lower movie + (bottom : ℤ)
      else band.lower + (padding : ℤ) ≤ hole.lower movie)
    (hUp : if hole.upper movie = ambient.upper movie then band.upper = ambient.upper movie - (top : ℤ)
      else hole.upper movie + (padding : ℤ) ≤ band.upper) :
    let start := directionalRunWindowLower ambient hole movie band
    let finish := directionalRunWindowUpper ambient hole movie band
    ambient.lower movie ≤ start ∧ start ≤ hole.lower movie ∧ hole.upper movie ≤ finish ∧ finish ≤ ambient.upper movie ∧
    start ≤ band.lower ∧ band.upper ≤ finish ∧ finish - start ≤ ((band.width + bottom + top : ℕ) : ℤ) ∧
    (if hole.upper movie = ambient.upper movie then
      start + (padding : ℤ) ≤ hole.lower movie ∧ finish = hole.upper movie
    else
      (start = hole.lower movie ∨ start + (padding : ℤ) ≤ hole.lower movie) ∧
      hole.upper movie + (padding : ℤ) ≤ finish) := by
  intro start finish
  have hBound := hPhysical.side_condition.2 movie (Ne.symm hne)
  have hW := band.width_cast
  have hL (h : hole.lower movie = ambient.lower movie) : start = ambient.lower movie :=
    if_pos h
  have hL' (h : hole.lower movie ≠ ambient.lower movie) : start = band.lower :=
    if_neg h
  have hU (h : hole.upper movie = ambient.upper movie) : finish = ambient.upper movie :=
    if_pos h
  have hU' (h : hole.upper movie ≠ ambient.upper movie) : finish = band.upper :=
    if_neg h
  have hLoSpan₀ (h : hole.lower movie = ambient.lower movie) :
      ambient.lower movie ≤ start ∧ start ≤ hole.lower movie ∧ start ≤ band.lower ∧
        band.lower - start = (bottom : ℤ) := by
    rw [if_pos h] at hLow
    rw [hL h]
    omega
  have hLoSpan₁ (h : hole.lower movie ≠ ambient.lower movie) :
      ambient.lower movie ≤ start ∧ start ≤ hole.lower movie ∧ start ≤ band.lower ∧
        band.lower - start = 0 := by
    rw [if_neg h] at hLow
    rw [hL' h]
    have hb := hBand.1
    omega
  have hUpSpan₀ (h : hole.upper movie = ambient.upper movie) :
      hole.upper movie ≤ finish ∧ finish ≤ ambient.upper movie ∧ band.upper ≤ finish ∧
        finish - band.upper = (top : ℤ) := by
    rw [if_pos h] at hUp
    rw [hU h]
    omega
  have hUpSpan₁ (h : hole.upper movie ≠ ambient.upper movie) :
      hole.upper movie ≤ finish ∧ finish ≤ ambient.upper movie ∧ band.upper ≤ finish ∧
        finish - band.upper = 0 := by
    rw [if_neg h] at hUp
    rw [hU' h]
    have hb := hBand.2
    omega
  have hStart : ambient.lower movie ≤ start ∧ start ≤ hole.lower movie ∧ start ≤ band.lower ∧
      band.lower - start ≤ (bottom : ℤ) := by
    by_cases h : hole.lower movie = ambient.lower movie
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hLoSpan₀ h
      exact ⟨h₁, h₂, h₃, h₄.le⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hLoSpan₁ h
      exact ⟨h₁, h₂, h₃, h₄.trans_le (Int.natCast_nonneg _)⟩
  have hFinish : hole.upper movie ≤ finish ∧ finish ≤ ambient.upper movie ∧ band.upper ≤ finish ∧
      finish - band.upper ≤ (top : ℤ) := by
    by_cases h : hole.upper movie = ambient.upper movie
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hUpSpan₀ h
      exact ⟨h₁, h₂, h₃, h₄.le⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hUpSpan₁ h
      exact ⟨h₁, h₂, h₃, h₄.trans_le (Int.natCast_nonneg _)⟩
  refine ⟨hStart.1, hStart.2.1, hFinish.1, hFinish.2.1, hStart.2.2.1, hFinish.2.2.1, ?_, ?_⟩
  · have hl := hStart.2.2.2
    have hu := hFinish.2.2.2
    push_cast
    omega
  · by_cases h : hole.upper movie = ambient.upper movie
    · have hnot : hole.lower movie ≠ ambient.lower movie := by intro he; omega
      rw [if_neg hnot] at hLow
      rw [if_pos h, hL' hnot, hU h]
      exact ⟨hLow, h.symm⟩
    · rw [if_neg h, hU' h]
      rw [if_neg h] at hUp
      refine ⟨?_, hUp⟩
      by_cases he : hole.lower movie = ambient.lower movie
      · exact Or.inl ((hL he).trans he.symm)
      · rw [if_neg he] at hLow
        rw [hL' he]
        exact Or.inr hLow

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings



end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.directionalRunWindow_geometry_p2mProof_1cd6b4f5107c := @ContinuousRectangleTilings.directionalRunWindow_geometry_p2mProof_1cd6b4f5107c

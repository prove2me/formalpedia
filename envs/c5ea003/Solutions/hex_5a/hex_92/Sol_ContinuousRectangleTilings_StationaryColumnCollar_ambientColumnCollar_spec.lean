-- Prove2me | solution 1 for ContinuousRectangleTilings.StationaryColumnCollar.ambientColumnCollar_spec
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:35:33.350478+00:00
-- url     : https://prove2.me/submissions/e0e49d36-aa2d-4902-8df2-6ec0c8e9969a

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_7d.hex_5f.Def_RectangleTilingsColumnCollarPlacement
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid

/-! Choose each stationary collar inside the actual ambient box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.HalfOpenLatticeBox



end ContinuousRectangleTilings.HalfOpenLatticeBox

namespace ContinuousRectangleTilings.StationaryColumnCollar



/-- A collar grows by exactly `W` at every free endpoint and zero at each
actual contact. A bounded footprint with larger ambient widths has at least
one free side on each axis. -/
theorem ambientColumnCollar_spec_p2mProof_18fdae332ab2 (ambient physical : HalfOpenLatticeBox 3) (W : ℕ) (hW : 0 < W)
    (hP : physical.IsNestedIn ambient)
    (hFree : ∀ j, physical.upper j - physical.lower j < ambient.upper j - ambient.lower j)
    (hGap : ∀ j,
      (physical.lower j = ambient.lower j ∨ (W : ℤ) ≤ physical.lower j - ambient.lower j) ∧
      (physical.upper j = ambient.upper j ∨ (W : ℤ) ≤ ambient.upper j - physical.upper j)) :
    let E := ambientColumnCollar ambient physical W
    physical.IsNestedIn E ∧ E.IsNestedIn ambient ∧
    (∀ j, 0 ≤ physical.lower j - E.lower j ∧ physical.lower j - E.lower j ≤ (W : ℤ) ∧
      0 ≤ E.upper j - physical.upper j ∧ E.upper j - physical.upper j ≤ (W : ℤ)) ∧
    (∀ j b, let w := annularGridInterval E physical j (some b)
      w.2 - w.1 = 0 ∨ w.2 - w.1 = (W : ℤ)) ∧
    (∀ j, ∃ b : Bool, (j, b) ∈ availableFaces E physical) := by
  intro E
  have hEnds (j : Fin 3) :
      (E.lower j = physical.lower j ∧ physical.lower j = ambient.lower j ∨
        E.lower j = physical.lower j - (W : ℤ) ∧ physical.lower j ≠ ambient.lower j) ∧
      (E.upper j = physical.upper j ∧ physical.upper j = ambient.upper j ∨
        E.upper j = physical.upper j + (W : ℤ) ∧ physical.upper j ≠ ambient.upper j) := by
    constructor
    · by_cases h : physical.lower j = ambient.lower j
      · exact Or.inl ⟨by simp [E, ambientColumnCollar, h], h⟩
      · exact Or.inr ⟨by simp [E, ambientColumnCollar, h], h⟩
    · by_cases h : physical.upper j = ambient.upper j
      · exact Or.inl ⟨by simp [E, ambientColumnCollar, h], h⟩
      · exact Or.inr ⟨by simp [E, ambientColumnCollar, h], h⟩
  have hGrow (j : Fin 3) : 0 ≤ physical.lower j - E.lower j ∧ physical.lower j - E.lower j ≤ (W : ℤ) ∧
      0 ≤ E.upper j - physical.upper j ∧ E.upper j - physical.upper j ≤ (W : ℤ) := by
    obtain ⟨hl, hu⟩ := hEnds j
    rcases hl with ⟨hl, _⟩ | ⟨hl, _⟩ <;> rcases hu with ⟨hu, _⟩ | ⟨hu, _⟩ <;> omega
  refine ⟨?_, ?_, hGrow, ?_, ?_⟩
  · intro j
    obtain ⟨hl, _, hu, _⟩ := hGrow j
    exact ⟨by omega, (hP j).2.1, by omega⟩
  · intro j
    obtain ⟨hl, hu⟩ := hEnds j
    have hp := hP j
    have hg := hGap j
    have hr := hGrow j
    constructor
    · rcases hl with ⟨he, hc⟩ | ⟨he, hn⟩
      · omega
      · have hh := hg.1.resolve_left hn
        omega
    · constructor
      · omega
      · rcases hu with ⟨he, hc⟩ | ⟨he, hn⟩
        · omega
        · have hh := hg.2.resolve_left hn
          omega
  · intro j b
    cases b
    · rcases (hEnds j).1 with ⟨hl, _⟩ | ⟨hl, _⟩ <;> simp [annularGridInterval, hl]
    · rcases (hEnds j).2 with ⟨hu, _⟩ | ⟨hu, _⟩ <;> simp [annularGridInterval, hu]
  · intro j
    have hW' : (0 : ℤ) < W := by exact_mod_cast hW
    rcases (hEnds j).1 with ⟨hl, hc⟩ | ⟨hl, _⟩
    · rcases (hEnds j).2 with ⟨hu, hc'⟩ | ⟨hu, _⟩
      · have h := hFree j; omega
      · refine ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        change physical.upper j < E.upper j
        omega
    · refine ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      change E.lower j < physical.lower j
      omega





end ContinuousRectangleTilings.StationaryColumnCollar

end

theorem solution : type_of% @ContinuousRectangleTilings.StationaryColumnCollar.ambientColumnCollar_spec_p2mProof_18fdae332ab2 := @ContinuousRectangleTilings.StationaryColumnCollar.ambientColumnCollar_spec_p2mProof_18fdae332ab2

-- Prove2me | Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
-- name    : RectangleTilingsDirectionalBandFootprints
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:57:55.266359+00:00
-- url     : https://prove2.me/theorems/469d130e-4a0b-5b1d-8701-65f600262b3f
-- title:
--   RectangleTilingsDirectionalBandFootprints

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
import Definitions.hex_1e.hex_c4.Def_RectangleTilingsStationaryMovieInterval
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting

/-! Physical geometry shared by every hole meeting a short event band. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

/-- In a band shorter than the physical separation, the original
separating coordinate is transverse to the movie. The bound stays
valid for the band together with its adjoining outer cap. -/
theorem HalfOpenLatticeBox.SeparatedBy.projected_of_shortMovieBand
    {B C : HalfOpenLatticeBox 4} {gap : ℤ} (hSep : B.SeparatedBy C gap)
    (movie : Fin 4) (lo hi b c : ℤ) (hWidth : hi - lo ≤ gap)
    (hb : lo ≤ b ∧ b < hi ∧ B.lower movie ≤ b ∧ b < B.upper movie)
    (hc : lo ≤ c ∧ c < hi ∧ C.lower movie ≤ c ∧ c < C.upper movie) :
    (projectedLatticeBox B movie).SeparatedBy (projectedLatticeBox C movie) gap := by
  obtain ⟨j, hj⟩ := hSep
  obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove movie j
  · subst j
    rcases hj with h | h <;> omega
  · exact ⟨k, hj⟩

/-- Bounded complete workspaces with a controlled endpoint expansion
retain a prescribed gap in the original separating coordinate. -/
theorem HalfOpenLatticeBox.SeparatedBy.expanded_both {d : ℕ}
    {A B E F : HalfOpenLatticeBox d} {left right gap : ℤ}
    (hSep : A.SeparatedBy B (gap + left + right))
    (hA : ∀ j, A.lower j - E.lower j ≤ left ∧ E.upper j - A.upper j ≤ left)
    (hB : ∀ j, B.lower j - F.lower j ≤ right ∧ F.upper j - B.upper j ≤ right) :
    E.SeparatedBy F gap := by
  obtain ⟨j, hj⟩ := hSep
  have h₁ := hA j
  have h₂ := hB j
  refine ⟨j, ?_⟩
  rcases hj with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end ContinuousRectangleTilings



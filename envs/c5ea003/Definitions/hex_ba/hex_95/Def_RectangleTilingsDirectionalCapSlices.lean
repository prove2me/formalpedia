-- Prove2me | Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
-- name    : RectangleTilingsDirectionalCapSlices
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:53:32.565354+00:00
-- url     : https://prove2.me/theorems/ba957fc6-12c7-54e9-85e3-290c8705cacb
-- title:
--   RectangleTilingsDirectionalCapSlices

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
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Fixed cap heights and their exact stationary physical slices. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace ContinuousRectangleTilings



/-- At any height within a cap thinner than the physical minimum, the
active holes are exactly those touching its prescribed exterior face. -/
theorem DirectionalHoleAdmissible.cap_active_iff {ambient B : HalfOpenLatticeBox 4}
    {movie : Fin 4} {M g₀ B₀ G : ℕ} {kind : DirectionalHoleKind movie}
    (h : DirectionalHoleAdmissible ambient B movie M g₀ B₀ G kind)
    (upper : Bool) (height : ℕ) (hHeight : height < g₀) (z : ℤ)
    (hz : if upper then ambient.upper movie - (height : ℤ) ≤ z ∧ z < ambient.upper movie
      else ambient.lower movie ≤ z ∧ z < ambient.lower movie + (height : ℤ)) :
    (B.lower movie ≤ z ∧ z < B.upper movie) ↔
      (if upper then B.upper movie = ambient.upper movie else B.lower movie = ambient.lower movie) := by
  have hWide := h.minimum_width movie
  have hBound := h.boundary_gaps movie
  rw [DirectionalHoleKind.requiredGap.eq_def, if_pos rfl] at hBound
  cases upper
  · change ambient.lower movie ≤ z ∧ z < ambient.lower movie + (height : ℤ) at hz
    change (B.lower movie ≤ z ∧ z < B.upper movie) ↔ B.lower movie = ambient.lower movie
    constructor
    · intro hActive
      rcases hBound.1 with hh | hh
      · exact hh
      · omega
    · intro he
      exact ⟨by omega, by omega⟩
  · change ambient.upper movie - (height : ℤ) ≤ z ∧ z < ambient.upper movie at hz
    change (B.lower movie ≤ z ∧ z < B.upper movie) ↔ B.upper movie = ambient.upper movie
    constructor
    · intro hActive
      rcases hBound.2 with hh | hh
      · exact hh
      · omega
    · intro he
      exact ⟨by omega, by omega⟩





end ContinuousRectangleTilings



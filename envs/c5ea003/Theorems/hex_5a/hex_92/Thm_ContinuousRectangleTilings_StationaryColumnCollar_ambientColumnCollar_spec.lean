-- Prove2me | Theorems.hex_5a.hex_92.Thm_ContinuousRectangleTilings_StationaryColumnCollar_ambientColumnCollar_spec
-- name    : ContinuousRectangleTilings.StationaryColumnCollar.ambientColumnCollar_spec
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:34:44.904393+00:00
-- url     : https://prove2.me/theorems/5a921027-9cdc-5221-b7c7-8c91d6e1878f
-- title:
--   Exact padding and free faces of a stationary collar
-- statement:
--   A stationary column collar grows by the prescribed amount at each free endpoint and leaves each actual ambient wall contact fixed. Under the ambient width and clearance assumptions it stays inside the ambient box and has at least one available face on each axis.
-- source:
--   Lean project Theorems/RectangleTilingsColumnCollarPlacement.lean, lines 33–100. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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

section
namespace ContinuousRectangleTilings.StationaryColumnCollar
end ContinuousRectangleTilings.StationaryColumnCollar
open ContinuousRectangleTilings
open ContinuousRectangleTilings.StationaryColumnCollar

theorem ContinuousRectangleTilings.StationaryColumnCollar.ambientColumnCollar_spec (ambient physical : HalfOpenLatticeBox 3) (W : ℕ) (hW : 0 < W)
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
    (∀ j, ∃ b : Bool, (j, b) ∈ availableFaces E physical) := by sorry

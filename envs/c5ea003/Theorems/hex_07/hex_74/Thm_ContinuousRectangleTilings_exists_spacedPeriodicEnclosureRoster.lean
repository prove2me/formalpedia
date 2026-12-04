-- Prove2me | Theorems.hex_07.hex_74.Thm_ContinuousRectangleTilings_exists_spacedPeriodicEnclosureRoster
-- name    : ContinuousRectangleTilings.exists_spacedPeriodicEnclosureRoster
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:26:22.933691+00:00
-- url     : https://prove2.me/theorems/0774c816-2489-5027-b1bc-4f4e689ef635
-- title:
--   Spaced enclosing cuts with unchanged inner phases
-- statement:
--   Enlarge a finite family of projected boxes inside a common ambient box. With enough wall clearance and enough slots in the cut budget, the added endpoints retain the inner residues, the full endpoint roster stays separated and contains the fixed cuts, and all padding is bounded while the inner boxes remain literal.
-- source:
--   Lean project Theorems/RectangleTilingsSpacedPeriodicEnclosures.lean, lines 35–147. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Associated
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
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Phase-preserving asymmetric collars with a common spaced roster of
outer endpoints. Every inner body remains literal. -/

set_option autoImplicit false
set_option maxHeartbeats 5800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_spacedPeriodicEnclosureRoster {ι : Type} (I : Finset ι)
    (B : HalfOpenLatticeBox 3) (X : ι → HalfOpenLatticeBox 3)
    (fixed : Fin 3 → Finset ℤ) (M margin spacing budget : ℕ) (hM : 0 < M)
    (hCount : ∀ j, (fixed j).card + 2 * I.card ≤ budget)
    (hFixedGap : ∀ j, ∀ x ∈ fixed j, ∀ y ∈ fixed j, x < y → (spacing : ℤ) ≤ y - x)
    (hFaces : ∀ j, B.lower j ∈ fixed j ∧ B.upper j ∈ fixed j)
    (hInner : ∀ p ∈ I, (X p).IsNestedIn B)
    (hRoom : ∀ p ∈ I, ∀ j,
      let reach := margin + endpointAvoidanceWidth budget M spacing
      ((X p).lower j = B.lower j ∨ (reach : ℤ) ≤ (X p).lower j - B.lower j) ∧
      ((X p).upper j = B.upper j ∨ (reach : ℤ) ≤ B.upper j - (X p).upper j)) :
    Nonempty (SpacedPeriodicEnclosureRoster I B X fixed M margin spacing budget) := by sorry

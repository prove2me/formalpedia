-- Prove2me | Theorems.hex_62.hex_f8.Thm_ContinuousRectangleTilings_TwoAxisCondition_positive_twoPeriodicCapBox_at_annulusCutoff_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.positive_twoPeriodicCapBox_at_annulusCutoff_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:59:07.935129+00:00
-- url     : https://prove2.me/theorems/62f80df7-4b69-58af-9e70-c34654c83671
-- title:
--   Positive filling of a two-periodic extruded box
-- statement:
--   Fix a four-dimensional palette satisfying the two-axis condition, a common tile period $M$, and a movie axis. A sufficiently thick positive-height extrusion of a three-dimensional box whose sides exceed the annulus cutoff is tileable by the original palette if two distinct projected widths are divisible by $M$. The same cutoff as for the positive two-periodic annulus suffices.
-- source:
--   Lean project Theorems/RectangleTilingsTwoPeriodicCapAnnulus.lean, lines 59–145.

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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Definitions.hex_5d.hex_b1.Def_RectangleTilingsTwoPeriodicCapAnnulus
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restore neutral cap reservations through the actual cap height.
The inner box, outer face increments, and all annular pieces have the
same two periodic transverse directions. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.positive_twoPeriodicCapBox_at_annulusCutoff_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (movie : Fin 4) (start : ℤ) (height : ℕ) (B : HalfOpenLatticeBox 3)
    (i j : Fin 3) (hij : i ≠ j) :
    let cutoff := (hP.exists_positive_twoPeriodicCapAnnulus_four M hM).choose
    cutoff ≤ height →
    (∀ k, (cutoff : ℤ) ≤ B.upper k - B.lower k) →
    (M : ℤ) ∣ B.upper i - B.lower i → (M : ℤ) ∣ B.upper j - B.lower j →
    FiniteRegionTiling P (extrudedRegion movie start height B.finsetCells) := by sorry

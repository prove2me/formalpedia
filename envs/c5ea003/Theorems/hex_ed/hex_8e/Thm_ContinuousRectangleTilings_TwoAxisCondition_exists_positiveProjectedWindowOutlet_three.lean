-- Prove2me | Theorems.hex_ed.hex_8e.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveProjectedWindowOutlet_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positiveProjectedWindowOutlet_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:09:21.921674+00:00
-- url     : https://prove2.me/theorems/ed8ec6a1-3fb2-53c3-9751-ff6b2a1754c5
-- title:
--   A positive projected outlet through a selected face window
-- statement:
--   For a bounded projected exterior chart and a sufficiently wide emitting subbox of its marked cell, the theorem constructs a receiver through the designated ambient face. The outgoing frame lies within the subbox transversely. The full original chart region and receiver output tile together, and the receiver output has the opposite charge to the chart region.
-- source:
--   Lean project Theorems/RectangleTilingsProjectedWindowOutlet.lean, lines 19–154. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and protected routing geometry (lines 194–204).

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Positive native outlets in a prescribed proper subwindow of one marked cell. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

attribute [local irreducible] boundedChargeSumCatalogue boxChargeCatalogueThree

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positiveProjectedWindowOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {U : Finset (Site 3)} (R : HalfOpenLatticeBox 3) (A : ExteriorFatChart fat U)
        (v : Fin A.count) (S : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      A.count ≤ N → U ⊆ R.finsetCells → (A.cell v).IsNestedIn R → S.IsNestedIn (A.cell v) →
      (if reflected then S.lower i = R.lower i else S.upper i = R.upper i) →
      ((a * M + gap : ℕ) : ℤ) ≤ S.upper i - S.lower i →
      (∀ j ≠ i, 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ S.upper j - S.lower j) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.source = S ∧ X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, S.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ S.upper j) ∧
        FiniteRegionTiling P (U ∪ X.output) ∧ finiteRegionCharge P X.output = -finiteRegionCharge P U := by sorry

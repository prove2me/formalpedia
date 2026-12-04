-- Prove2me | Theorems.hex_27.hex_df.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positivePhysicalWindowOutlet_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positivePhysicalWindowOutlet_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:19:18.804486+00:00
-- url     : https://prove2.me/theorems/27dfb3a4-fc59-5bff-85b4-7c531e4be44b
-- title:
--   Positive physical outlet with one old hole
-- statement:
--   A marked three-dimensional source window gives a positive exterior outlet in the presence of one retained old hole. The output frame lies over the original source in transverse directions, and the resulting positive tiling covers the source region minus the old hole together with the outlet output. Its output charge cancels the residual charge.
-- source:
--   Lean project Theorems/RectangleTilingsPhysicalWindowOutlet.lean, lines 19–229. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_07.hex_61.Def_RectangleTilingsPhysicalWindowOutlet
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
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

/-! Positive native charge outlets retaining an actual whole physical hole. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

attribute [local irreducible] boundedChargeSumCatalogue boxChargeCatalogueThree

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positivePhysicalWindowOutlet_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ N oldBound : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap height : ℕ, clear ≤ gap → a * M + gap ≤ height →
      ∀ {U : Finset (Site 3)} (R : HalfOpenLatticeBox 3) (A : ExteriorFatChart fat U)
        (oldMark sourceMark : Fin A.count) (old source : HalfOpenLatticeBox 3) (i : Fin 3) (reflected : Bool),
      oldMark ≠ sourceMark → A.count ≤ N → U ⊆ R.finsetCells →
      old.IsNestedIn (A.cell oldMark) →
      (∀ j, (minimum : ℤ) ≤ old.upper j - old.lower j ∧ old.upper j - old.lower j ≤ (oldBound : ℤ)) →
      A.HoleClear clear oldMark old →
      (A.cell sourceMark).IsNestedIn R → source.IsNestedIn (A.cell sourceMark) →
      (if reflected then source.lower i = R.lower i else source.upper i = R.upper i) →
      ((a * M + gap : ℕ) : ℤ) ≤ source.upper i - source.lower i →
      (∀ j ≠ i, 2 * ((a * M + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ source.upper j - source.lower j) →
      ∃ X : ExteriorReceiver P M a K gap R,
        X.source = source ∧ X.axis = i ∧ X.reflected = reflected ∧ X.height = height ∧
        (∀ j ≠ i, source.lower j ≤ X.frame.frame.box.lower j ∧ X.frame.frame.box.upper j ≤ source.upper j) ∧
        FiniteRegionTiling P ((U \ old.finsetCells) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (U \ old.finsetCells) := by sorry

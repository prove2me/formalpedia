-- Prove2me | Theorems.hex_22.hex_ad.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_jointCollaredCapExports_widthFirst_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_jointCollaredCapExports_widthFirst_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:09:52.388487+00:00
-- url     : https://prove2.me/theorems/22adfc11-6b5e-5876-bdab-245ec993d921
-- title:
--   Joint exports from cap cores and nested collars
-- statement:
--   For a cap core and a disjoint family of nested collars in dimension four, a single early aperture works for the normal ports of the core and of all emitting collar pieces. The resulting positive tiling covers the punctured cap body after deleting the literal incoming region and the joint port family.
-- source:
--   Lean project Theorems/RectangleTilingsJointCollaredCap.lean, lines 13–235. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select all cap-core and stationary-collar outlets at once. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_jointCollaredCapExports_widthFirst_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (floor : ℕ) :
    ∃ C : ℕ, 0 < C ∧ floor ≤ C ∧ ∀ (guard : ℤ), 0 ≤ guard →
    ∃ minimum : ℕ, ∃ radius : ℤ, 0 < radius ∧
    ∀ {ι : Type} (I : Finset ι) (B : HalfOpenLatticeBox 3) (E F : ι → HalfOpenLatticeBox 3)
      (movie : Fin 4) (start : ℤ) (height width bound : ℕ) (space : ℤ)
      (arrays : Finset (Site 3)) (hHeight : minimum ≤ height),
    (∀ p ∈ I, (F p).finsetCells ⊆ (E p).finsetCells) →
    (∀ p ∈ I, (E p).finsetCells ⊆ B.finsetCells) →
    ((I : Set ι).PairwiseDisjoint fun p => (E p).finsetCells) →
    let core := B.finsetCells \ I.biUnion (fun p => (E p).finsetCells)
    arrays ⊆ core →
    ∀ (cover : AuxiliaryBasePrimitiveCover M width bound (core \ arrays))
      (base : Fin cover.count → Site 3)
      (S : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (E p.val) (F p.val)),
    (∀ p j, j ≠ cover.normal p → (cover.box p).lower j + radius ≤ base p j ∧
      base p j + radius < (cover.box p).upper j ∧ (M : ℤ) ∣ base p j - (cover.box p).lower j) →
    let slots := Σ p : ↥I, Fin (S p).count
    let keys := Fin cover.count ⊕ slots
    let normal : keys → Fin 3 := Sum.elim cover.normal (fun p => (S p.1).normal p.2)
    let primitive : keys → HalfOpenLatticeBox 3 := Sum.elim cover.box (fun p => (S p.1).box p.2)
    ∃ Q : keys → HalfOpenLatticeBox 4,
      let removed := (Finset.univ : Finset keys).biUnion fun p => (Q p).finsetCells
      let incoming := extrudedRegion movie start height arrays
      let body := extrudedRegion movie start height (B.finsetCells \ I.biUnion fun p => (F p).finsetCells)
      (∀ p : keys, let i := movie.succAbove (normal p)
        (Q p).lower i = (primitive p).lower (normal p) ∧
        (Q p).upper i = (primitive p).upper (normal p) ∧
        (Q p).lower i < (Q p).upper i ∧ (M : ℤ) ∣ (Q p).upper i - (Q p).lower i ∧
        (Q p).upper movie = start + (height : ℤ) ∧
        (∀ j ≠ i, (C : ℤ) ≤ (Q p).upper j - (Q p).lower j ∧
          (Q p).upper j - (Q p).lower j < (C : ℤ) + (M : ℤ))) ∧
      (∀ p, (Q p).finsetCells ⊆ extrudedRegion movie start height (primitive p).finsetCells) ∧
      Pairwise (fun p q : keys => (projectedLatticeBox (Q p) movie).SeparatedBy
        (projectedLatticeBox (Q q) movie) guard) ∧
      (∀ p : slots, (projectedLatticeBox (Q (.inr p)) movie).SeparatedBy (F p.1.val) space) ∧
      Disjoint incoming removed ∧ incoming ∪ removed ⊆ body ∧
      FiniteRegionTiling P (body \ (incoming ∪ removed)) ∧
      (∀ p j, j ≠ normal p → (primitive p).lower j + guard ≤ (Q p).lower (movie.succAbove j) ∧
        (Q p).upper (movie.succAbove j) + guard ≤ (primitive p).upper j) := by sorry

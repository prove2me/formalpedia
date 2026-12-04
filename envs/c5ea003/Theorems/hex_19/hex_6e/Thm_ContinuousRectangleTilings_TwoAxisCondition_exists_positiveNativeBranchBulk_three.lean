-- Prove2me | Theorems.hex_19.hex_6e.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveNativeBranchBulk_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positiveNativeBranchBulk_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:09:40.096884+00:00
-- url     : https://prove2.me/theorems/196e8932-3b74-5c30-aad3-3ea9ae84e8d0
-- title:
--   Positive bulk filling with actual native and array holes
-- statement:
--   Given a three-dimensional exterior chart containing distinct designated cells for native packets and array holes, the theorem locates the actual native outputs inside the region outside the arrays and shows they are pairwise disjoint. If the remaining region has zero charge, it has a finite tiling.
-- source:
--   Lean project Theorems/RectangleTilingsNativeBranchBulk.lean, lines 12–134. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and positive local geometry (lines 194–204).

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
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Close the late auxiliary bulk around actual native branch packets and the array slots. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positiveNativeBranchBulk_three
    {H : Finset (Box 3)} (hH : TwoAxisCondition H) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ H, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a K N arrayCount arrayBound : ℕ, minimum ≤ a → ∃ fat clearance : ℕ,
      0 < fat ∧ 0 < clearance ∧ ∀ gap : ℕ, clearance ≤ gap →
      ∀ {region : Finset (Site 3)} (A : ExteriorFatChart fat region)
        {κ τ : Type} [Fintype κ] [Fintype τ]
        (R : κ → HalfOpenLatticeBox 3) (X : ∀ i, ExteriorReceiver H M a K gap (R i))
        (mark : κ ⊕ τ → Fin A.count) (oldCount : τ → ℕ)
        (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3),
      Function.Injective mark → A.count ≤ N →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        B.lower (X i).axis ≤ (X i).receivingBox.lower (X i).axis ∧
          (X i).receivingBox.upper (X i).axis ≤ B.upper (X i).axis) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ (X i).axis, B.lower j ≤ (X i).frame.frame.box.lower j ∧
          (X i).frame.frame.box.upper j ≤ B.upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        ∀ j ≠ (X i).axis, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := A.cell (mark (.inl i))
        if (X i).reflected then B.upper (X i).axis = (R i).lower (X i).axis
        else B.lower (X i).axis = (R i).upper (X i).axis) →
      (∀ t, oldCount t ≤ arrayCount) →
      (∀ t p, (old t p).IsNestedIn (A.cell (mark (.inr t)))) →
      (∀ t p j, (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (arrayBound : ℤ)) →
      (∀ t p, A.HoleClear clearance (mark (.inr t)) (old t p)) →
      (∀ t, Pairwise fun p q => (old t p).SeparatedBy (old t q) (clearance : ℤ)) →
      let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
      let packets := Finset.univ.biUnion fun i => (X i).output
      (∀ i, (X i).output ⊆ region \ arrays) ∧
      (Pairwise fun i j => Disjoint (X i).output (X j).output) ∧
      (finiteRegionCharge H ((region \ arrays) \ packets) = 0 →
        FiniteRegionTiling H ((region \ arrays) \ packets)) := by sorry

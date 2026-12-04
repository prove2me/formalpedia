-- Prove2me | Theorems.hex_ea.hex_ee.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_alignedPrivateCollector_edges_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_alignedPrivateCollector_edges_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:22:41.434368+00:00
-- url     : https://prove2.me/theorems/eaeee985-f426-5606-9231-f56da85afa00
-- title:
--   Positive filling of an aligned private collector
-- statement:
--   For an aligned private collector arena with periodic room and edge data and the prescribed widths, wall clearances and separations of stationary boxes, zero charge of its residual region implies a positive three-dimensional tiling.
-- source:
--   Lean project Theorems/RectangleTilingsAlignedPrivateCollector.lean, lines 14–110. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_29.hex_0e.Def_RectangleTilingsPrivateColumnDeparture
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_bc.hex_ab.Def_RectangleTilingsPrivateCollectorInventories
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The private collector mesh can respect any previously chosen lateral
alignment, without altering the original packet period or baseline. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open SparseDetours TerminalEscapes TerminalEscapePartition

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_alignedPrivateCollector_edges_three {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
      ∀ oldCount oldBound : ℕ, ∃ _K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
      ∀ N : ℕ, ∀ alignment : ℕ+, ∃ mesh : ℕ+, (M : ℕ) ∣ (mesh : ℕ) ∧ (alignment : ℕ) ∣ (mesh : ℕ) ∧
      ∀ {κ ι : Type} [Fintype κ] {J : Finset ι} {T : κ → HalfOpenLatticeBox 2} {R : ι → HalfOpenLatticeBox 3}
        {normal : ι → Fin 3} {own : κ → ι} {start : κ → ℤ} {height : κ → ℕ}
        {B : HalfOpenLatticeBox 2} {lower upper phase : ℤ} {rodCount width gap margin length : ℕ}
        {q : κ → Site 2} {y : κ → ℤ} {level spineY : ℤ}
        (_S : PrivateWrapper.SelectedPlacement J T R normal own start height B lower upper phase
          N rodCount mesh width mesh gap margin length q y level spineY),
      ∀ left right : ℤ, (mesh : ℤ) ≤ right - left →
      (∀ i, left ≤ q i 0 ∧ q i 0 + (mesh : ℤ) ≤ right) →
      (∀ i, (mesh : ℕ) ≤ height i) → (mesh : ℕ) ≤ length → (mesh : ℕ) ≤ gap →
      (∀ i v, v ∈ live mesh (T i) (q i) (y i) → ∀ j,
        (mesh : ℤ) ≤ (primitive mesh (T i) (q i) (y i) v).upper j - (primitive mesh (T i) (q i) (y i) v).lower j) →
      ∀ (oldN : κ → ℕ) (old : ∀ i, Fin (oldN i) → HalfOpenLatticeBox 3),
      (∀ i, oldN i ≤ oldCount) → (∀ i p, (old i p).IsNestedIn (tailPrismBox (start i) (height i) (T i))) →
      (∀ i p j, (minimum : ℤ) ≤ (old i p).upper j - (old i p).lower j ∧
        (old i p).upper j - (old i p).lower j ≤ (oldBound : ℤ)) →
      (∀ i p, (old i p).lower 0 = start i ∨ (oldClear : ℤ) ≤ (old i p).lower 0 - start i) →
      (∀ i p, (old i p).upper 0 = start i + (height i : ℤ) ∨
        (oldClear : ℤ) ≤ start i + (height i : ℤ) - (old i p).upper 0) →
      (∀ i p j, (oldClear : ℤ) ≤ (old i p).lower j.succ - (T i).lower j ∧
        (oldClear : ℤ) ≤ (T i).upper j - (old i p).upper j.succ) →
      (∀ i, Pairwise fun p r => (old i p).SeparatedBy (old i r) (oldClear : ℤ)) →
      let arena := PrivateWrapper.arena mesh T q y start height level length
        left right spineY
      let holes := Finset.univ.biUnion fun i => Finset.univ.biUnion fun p => (old i p).finsetCells
      finiteRegionCharge P (arena \ holes) = 0 → FiniteRegionTiling P (arena \ holes) := by sorry

-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_selectedProducerScalarBudget
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T10:49:22.916806+00:00
-- url     : https://prove2.me/submissions/6a1276c0-7bbb-4df8-87ec-adbd7cd83e4d

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_de.hex_18.Def_RectangleTilingsPrivateWrapper
import Definitions.hex_1c.hex_30.Def_RectangleTilingsPrivateColumnComb
import Definitions.hex_67.hex_c8.Def_RectangleTilingsNativeRegularEndpoints
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid
import Definitions.hex_1a.hex_5a.Def_RectangleTilingsRegisteredRibSliceExterior
import Definitions.hex_db.hex_da.Def_RectangleTilingsClippedBoxRemoval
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
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_0a.hex_2c.Def_RectangleTilingsLatticeShellConnectivity
import Definitions.hex_fd.hex_27.Def_RectangleTilingsPrivateColumnExterior
import Definitions.hex_31.hex_3b.Def_RectangleTilingsCapLeadSliceShapes
import Definitions.hex_81.hex_4b.Def_RectangleTilingsLiteralProducerCatalogue
import Definitions.hex_b9.hex_67.Def_RectangleTilingsTerminalEscapes
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_dc.hex_02.Def_RectangleTilingsProducerWindowGeometry
import Definitions.hex_32.hex_1c.Def_RectangleTilingsNativeCapAnnulus
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_de.hex_c3.Def_RectangleTilingsRodTerminalEscapes
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsPrivateSpinePlacement
import Definitions.hex_65.hex_62.Def_RectangleTilingsPrivateCommonInterval
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement

/-! The late collector parameters can be chosen simultaneously before
the ambient dimensions. The cap lead is chosen last and does not enter
the rod-width input, so there is no feedback through that lead. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ContinuousRectangleTilings

open SparseDetours PrivateColumnPlacement RodTerminalEscapes

theorem exists_selectedProducerScalarBudget_p2mProof_1b2923f7c10c (mesh : ℕ+) (frameBound rodBound N K : ℕ)
    (collarFloor gapFloor marginFloor lengthFloor seedDepthFloor nativeBound : ℕ) :
    ∃ height gap margin length lateralMin normalMin guard lead : ℕ,
      (mesh : ℕ) ≤ height ∧ collarFloor ≤ height ∧ (mesh : ℕ) ∣ height ∧
      (mesh : ℕ) ≤ gap ∧ gapFloor ≤ gap ∧ (mesh : ℕ) ∣ gap ∧
      (mesh : ℕ) ≤ margin ∧ marginFloor ≤ margin ∧ (mesh : ℕ) ∣ margin ∧
      (mesh : ℕ) ≤ length ∧ lengthFloor ≤ length ∧ (mesh : ℕ) ∣ length ∧
      0 < guard ∧ guard + seedDepthFloor ≤ lead ∧ (mesh : ℕ) ∣ lead ∧
      let width := frameBound + 4 * (mesh : ℕ) + rodBound
      let r := radius N K mesh width mesh gap margin
      r + gap + ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ) ∧
      2 * r + gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ) ∧
      2 * (lookupWidth N (N + K) mesh width mesh gap : ℤ) + mesh + 2 * margin ≤ (lateralMin : ℤ) ∧
      2 * reach N mesh mesh mesh gap + mesh ≤ (lateralMin : ℤ) ∧
      2 * PrivateSpinePlacement.searchRadius N K mesh width mesh gap + mesh + 2 * margin ≤ (lateralMin : ℤ) ∧
      ((2 * margin + 5 * (mesh : ℕ) : ℕ) : ℤ) ≤ (lateralMin : ℤ) ∧
      (width : ℤ) + 2 * r < (lateralMin : ℤ) ∧
      2 * reach (N + 1) 1 (PrivateWrapper.selectedHullBound N K mesh width mesh gap margin) 1 0 + 1 ≤ (lateralMin : ℤ) ∧
      (PrivateCommonInterval.budget N K mesh length (height + rodBound) gap : ℤ) + mesh + 2 * margin ≤ (normalMin : ℤ) ∧
      ((nativeBound + 2 * height : ℕ) : ℤ) ≤ (normalMin : ℤ) := by
  let height : ℕ := mesh * (collarFloor + 1)
  let gap : ℕ := mesh * (gapFloor + 1)
  let margin : ℕ := mesh * (marginFloor + 1)
  let length : ℕ := mesh * (lengthFloor + 1)
  let width := frameBound + 4 * (mesh : ℕ) + rodBound
  let r := radius N K mesh width mesh gap margin
  let guard : ℕ := (2 * r + gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ)).toNat + 1
  let lead : ℕ := mesh * (guard + seedDepthFloor + 1)
  let need₁ : ℤ := 2 * (lookupWidth N (N + K) mesh width mesh gap : ℤ) + mesh + 2 * margin
  let need₂ : ℤ := 2 * reach N mesh mesh mesh gap + mesh
  let need₃ : ℤ := 2 * PrivateSpinePlacement.searchRadius N K mesh width mesh gap + mesh + 2 * margin
  let need₄ : ℤ := ((2 * margin + 5 * (mesh : ℕ) : ℕ) : ℤ)
  let need₅ : ℤ := (width : ℤ) + 2 * r + 1
  let need₆ : ℤ := 2 * reach (N + 1) 1 (PrivateWrapper.selectedHullBound N K mesh width mesh gap margin) 1 0 + 1
  let lateralMin := need₁.toNat + need₂.toNat + need₃.toNat + need₄.toNat + need₅.toNat + need₆.toNat + 1
  let normalNeed : ℤ := (PrivateCommonInterval.budget N K mesh length (height + rodBound) gap : ℤ) + mesh + 2 * margin
  let normalMin : ℕ := normalNeed.toNat + nativeBound + 2 * height
  have mult (n : ℕ) : (mesh : ℕ) ≤ (mesh : ℕ) * (n + 1) ∧ n ≤ (mesh : ℕ) * (n + 1) := by
    have h₁ := Nat.le_mul_of_pos_right (mesh : ℕ) (by omega : 0 < n + 1)
    have h₂ := Nat.le_mul_of_pos_left (n + 1) mesh.pos
    exact ⟨h₁, (Nat.le_succ n).trans h₂⟩
  have hr : (0 : ℤ) ≤ r := by
    have hReach := reach_nonneg N mesh mesh mesh gap mesh.pos
    dsimp [r, radius]
    positivity
  have hPair : 2 * r + gap + 2 * ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ) := by
    dsimp [guard]
    omega
  have hSeed : r + gap + ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) ≤ (guard : ℤ) := by
    have hh : (0 : ℤ) ≤ ((height + 2 * (mesh : ℕ) : ℕ) : ℤ) := Int.natCast_nonneg _
    omega
  have needBound (v : ℤ) : v ≤ (v.toNat : ℤ) := by omega
  have h₁ := needBound need₁
  have h₂ := needBound need₂
  have h₃ := needBound need₃
  have h₄ := needBound need₄
  have h₅ := needBound need₅
  have h₆ := needBound need₆
  have hNormal := needBound normalNeed
  have hHeightNonneg : (0 : ℤ) ≤ height := Int.natCast_nonneg _
  have hGapNonneg : (0 : ℤ) ≤ gap := Int.natCast_nonneg _
  have hMarginNonneg : (0 : ℤ) ≤ margin := Int.natCast_nonneg _
  have hLengthNonneg : (0 : ℤ) ≤ length := Int.natCast_nonneg _
  refine ⟨height, gap, margin, length, lateralMin, normalMin, guard, lead,
    (mult collarFloor).1, (mult collarFloor).2, dvd_mul_right _ _,
    (mult gapFloor).1, (mult gapFloor).2, dvd_mul_right _ _,
    (mult marginFloor).1, (mult marginFloor).2, dvd_mul_right _ _,
    (mult lengthFloor).1, (mult lengthFloor).2, dvd_mul_right _ _,
    by dsimp [guard]; omega, (mult (guard + seedDepthFloor)).2, dvd_mul_right _ _,
    hSeed, hPair, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [lateralMin, normalMin, need₁, need₂, need₃, need₄, need₅, need₆, normalNeed,
    width, r, height, gap, margin, length] at *
  all_goals push_cast at *
  all_goals omega

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_selectedProducerScalarBudget_p2mProof_1b2923f7c10c := @ContinuousRectangleTilings.exists_selectedProducerScalarBudget_p2mProof_1b2923f7c10c

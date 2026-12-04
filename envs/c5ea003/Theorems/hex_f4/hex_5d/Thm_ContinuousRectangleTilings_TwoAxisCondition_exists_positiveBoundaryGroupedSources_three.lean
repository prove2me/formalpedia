-- Prove2me | Theorems.hex_f4.hex_5d.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveBoundaryGroupedSources_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positiveBoundaryGroupedSources_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:15:23.297499+00:00
-- url     : https://prove2.me/theorems/f45d3af8-68f3-5049-86b1-b99323db052c
-- title:
--   Positive filling around grouped boundary holes and reserved regions
-- statement:
--   For a three-dimensional palette with the two-axis condition, the theorem chooses uniform packet and clearance bounds for separated groups of bounded holes on the two boundary faces, together with native and foreign reserved boxes. Under the stated connectivity, width, mesh and charge hypotheses, it tiles their exact complement.
-- source:
--   Lean project Theorems/RectangleTilingsPositiveBoundaryGroupedSources.lean, lines 17–203. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_3b.hex_fd.Def_RectangleTilingsWholeFingerPositiveOutlets
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_20.hex_f5.Def_RectangleTilingsSelectedWrapperPhaseSlices
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_d2.hex_fc.Def_RectangleTilingsGroupedBoundaryRoomPlacement
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The actual grouped input configuration at the two movie faces is
positively filled. Native room placement, local fillers, outgoing packets
and the common positive bulk are all constructed, preserving every input. -/

set_option autoImplicit false
set_option maxHeartbeats 11500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open SparseDetours ProjectedRodExterior
open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positiveBoundaryGroupedSources_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧ ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldCount oldBound : ℕ, ∃ K oldFat oldClear : ℕ, 0 < oldFat ∧ 0 < oldClear ∧
    ∀ nativeCount carrierCount : ℕ, ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∀ (packetGap packetHeight C frameBound : ℕ) (mesh : ℕ+),
    oldClear ≤ packetGap → clear ≤ packetGap → a * M + packetGap ≤ packetHeight →
    packetHeight ≤ C → 27 * fat < C → oldFat ≤ mesh →
    2 * (a * M + packetGap) + 2 * packetGap + K * (a * M + M + packetGap) ≤ mesh →
    oldBound + oldClear ≤ mesh → frameBound + 8 * C ≤ mesh →
    ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
      (I J : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
      (F : ↥J → HalfOpenLatticeBox 2) (upper : ↥J → Bool)
      (oldN : ↥J → ℕ) (old : ∀ r, Fin (oldN r) → HalfOpenLatticeBox 3),
    J ⊆ I → Fintype.card V ≤ nativeCount → I.card ≤ carrierCount →
    (∀ j : Fin 2, ((5 * (mesh : ℕ) + 8 * C : ℕ) : ℤ) ≤ B.upper j.succ - B.lower j.succ) →
    ((2 * (mesh : ℕ) + 6 * C + 1 : ℕ) : ℤ) ≤ B.upper 0 - B.lower 0 →
    (∀ v, HasRegularEndpoints B C (W v)) →
    RegionPathConnected LatticeUnitAdjacent
      (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))) →
    (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty →
    (∀ r ∈ I \ J, (foreign r).IsNestedIn B) →
    (∀ r ∈ I \ J, ∀ j, (C : ℤ) ≤ (foreign r).upper j - (foreign r).lower j) →
    (∀ r ∈ I \ J, NonspanningTwo B (foreign r)) →
    (∀ r ∈ I \ J, ∀ j, (foreign r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (foreign r).lower j - B.lower j) →
    (∀ r ∈ I \ J, ∀ j, (foreign r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (foreign r).upper j) →
    (((I \ J : Finset ι) : Set ι).Pairwise fun r t => (foreign r).SeparatedBy (foreign t) (6 * (C : ℤ) + 1)) →
    (∀ r ∈ I \ J, ∀ v, (foreign r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) →
    (∀ r, (F r).IsNestedIn (tailLatticeBox B)) →
    (∀ r j, (F r).upper j - (F r).lower j ≤ (frameBound : ℤ)) →
    (Pairwise fun r s => upper r = upper s → (F r).SeparatedBy (F s) (6 * (mesh : ℤ) + 6 * (C : ℤ) + 1)) →
    (∀ s r, r ∈ I \ J → (F s).SeparatedBy (tailLatticeBox (foreign r)) (3 * (mesh : ℤ) + 6 * (C : ℤ) + 1)) →
    (∀ s v, (F s).SeparatedBy (tailLatticeBox (W v)) (3 * (mesh : ℤ) + 3 * (C : ℤ) + 1)) →
    (∀ r, oldN r ≤ oldCount) →
    (∀ r j, (old r j).IsNestedIn B) →
    (∀ r j, if upper r then (old r j).upper 0 = B.upper 0 else (old r j).lower 0 = B.lower 0) →
    (∀ r j k, (minimum : ℤ) ≤ (old r j).upper k - (old r j).lower k ∧
      (old r j).upper k - (old r j).lower k ≤ (oldBound : ℤ)) →
    (∀ r j k, (oldClear : ℤ) ≤ (old r j).lower k.succ - (F r).lower k ∧
      (oldClear : ℤ) ≤ (F r).upper k - (old r j).upper k.succ) →
    (∀ r, Pairwise fun j k => (old r j).SeparatedBy (old r k) (oldClear : ℤ)) →
    let reserved := (Finset.univ.biUnion fun v => (W v).finsetCells) ∪ (I \ J).biUnion fun r => (foreign r).finsetCells
    let holes := Finset.univ.biUnion fun r => Finset.univ.biUnion fun j => (old r j).finsetCells
    finiteRegionCharge P (B.finsetCells \ (reserved ∪ holes)) = 0 →
    FiniteRegionTiling P (B.finsetCells \ (reserved ∪ holes)) := by sorry

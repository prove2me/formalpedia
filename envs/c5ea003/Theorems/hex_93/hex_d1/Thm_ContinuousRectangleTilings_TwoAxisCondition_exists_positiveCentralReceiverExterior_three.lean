-- Prove2me | Theorems.hex_93.hex_d1.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positiveCentralReceiverExterior_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positiveCentralReceiverExterior_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:06:15.228713+00:00
-- url     : https://prove2.me/theorems/93d1d099-5c12-5527-bea3-f7d04a236ad9
-- title:
--   Positive exterior around the central network and receiver outputs
-- statement:
--   For a connected regular network complement with separated raw reserved boxes and native exterior receivers, the receiver outputs lie in the actual exterior and are pairwise disjoint. If the exterior with those precise outputs removed has zero charge, it has a positive tiling.
-- source:
--   Lean project Theorems/RectangleTilingsCentralReceiverExterior.lean, lines 150–311. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Data.Finset.Max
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_58.hex_a6.Def_RectangleTilingsNetworkExteriorDetours
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The common projected exterior absorbs literal outgoing receiver fragments. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes ProjectedRodExterior



namespace ContinuousRectangleTilings.ExteriorReceiver

variable {P : Finset (Box 3)} {M a K gap : ℕ} {R : HalfOpenLatticeBox 3}















end ContinuousRectangleTilings.ExteriorReceiver

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positiveCentralReceiverExterior_three
    {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ (a K NW NR : ℕ), minimum ≤ a →
      ∃ fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
      ∀ gap C : ℕ, clear ≤ gap → 27 * fat < C →
      ∀ {V ι : Type} [Fintype V] (B : HalfOpenLatticeBox 3) (W : V → HalfOpenLatticeBox 3)
        (I J : Finset ι) (R : ι → HalfOpenLatticeBox 3)
        (X : ∀ r : ↥J, ExteriorReceiver P M a K gap (R r)),
      J ⊆ I → Fintype.card V ≤ NW → I.card ≤ NR →
      (∀ j, (C : ℤ) ≤ B.upper j - B.lower j) →
      (∀ v, HasRegularEndpoints B C (W v)) →
      RegionPathConnected LatticeUnitAdjacent
        (B.cells \ ((Finset.univ.biUnion fun v => (W v).finsetCells) : Set (Site 3))) →
      (B.finsetCells \ Finset.univ.biUnion (fun v => (W v).finsetCells)).Nonempty →
      (∀ r ∈ I, (R r).IsNestedIn B) →
      (∀ r ∈ I, ∀ j, (C : ℤ) ≤ (R r).upper j - (R r).lower j) →
      (∀ r ∈ I, NonspanningTwo B (R r)) →
      (∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ 4 * (C : ℤ) ≤ (R r).lower j - B.lower j) →
      (∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ 4 * (C : ℤ) ≤ B.upper j - (R r).upper j) →
      ((I : Set ι).Pairwise fun r t => (R r).SeparatedBy (R t) (6 * (C : ℤ) + 1)) →
      (∀ r ∈ I, ∀ v, (R r).SeparatedBy (W v) (3 * (C : ℤ) + 1)) →
      (∀ r, (X r).height ≤ C ∧ if (X r).reflected then B.lower (X r).axis < (R r).lower (X r).axis
        else (R r).upper (X r).axis < B.upper (X r).axis) →
      let exterior := B.finsetCells \
        ((Finset.univ.biUnion fun v => (W v).finsetCells) ∪ I.biUnion fun r => (R r).finsetCells)
      let outputs := (Finset.univ : Finset ↥J).biUnion (fun r => (X r).output)
      outputs ⊆ exterior ∧ (Pairwise fun r s : ↥J => Disjoint (X r).output (X s).output) ∧
      (finiteRegionCharge P (exterior \ outputs) = 0 → FiniteRegionTiling P (exterior \ outputs)) := by sorry

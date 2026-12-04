-- Prove2me | Theorems.hex_2c.hex_1b.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_uniformProjectedPhaseSpine_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_uniformProjectedPhaseSpine_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:15:50.495562+00:00
-- url     : https://prove2.me/theorems/2c1b112d-cc37-51e1-9895-903cf3c6e8b9
-- title:
--   A uniform positive projected spine between two cap cuts
-- statement:
--   For a three-dimensional palette satisfying the two-axis condition, sufficiently large common periods admit uniform size and clearance bounds for a positive projected spine. The inputs are the specified physical and foreign boxes, phase-aligned cuts and cap rooms, and zero charge of the ambient region with the physical boxes removed. The resulting spine has a bounded family of indexed contributors and clears the protected foreign boxes.
-- source:
--   Lean project Theorems/RectangleTilingsUniformProjectedPhaseSpine.lean, lines 33–487. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and positive local geometry (lines 194–204).

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_af.hex_ac.Def_RectangleTilingsUniformProjectedPhaseSpine
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_e6.hex_9f.Def_RectangleTilingsProjectedPhaseInputs
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bc.hex_bd.Def_RectangleTilingsBilateralInsetCapPartition
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Construct the complete projected phase wrapper from raw bounded
physical boxes and the actual reserved continuing catalogue. -/

set_option autoImplicit false
set_option maxHeartbeats 18000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes TerminalEscapePartition SparseDetours
open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_uniformProjectedPhaseSpine_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ capMinimum fineMinimum : ℕ, 0 < capMinimum ∧ 0 < fineMinimum ∧
    ∀ (fine : ℕ+) (physicalBound rodBound capDepth nativeCount foreignCount earlyGap : ℕ),
      fineMinimum ≤ (fine : ℕ) → (M : ℕ) ∣ (fine : ℕ) →
    ∃ guard width height : ℤ, 0 < guard ∧ 0 < width ∧ 0 < height ∧
    ∀ {κ ι : Type} [Fintype κ] (A : HalfOpenLatticeBox 3)
      (raw : κ → HalfOpenLatticeBox 3) (J I : Finset ι) (foreign : ι → HalfOpenLatticeBox 3)
      (normal helper : ι → Fin 3) (lo hi : ℤ) (grid : Site 3),
    Fintype.card κ ≤ nativeCount → J.card ≤ foreignCount →
    (∀ b : Bool, phaseCapSideDepth A lo hi b = 0 ∨ capMinimum ≤ phaseCapSideDepth A lo hi b) →
    lo - A.lower 0 ≤ (capDepth : ℤ) → A.upper 0 - hi ≤ (capDepth : ℤ) →
    ProjectedPhaseInputs A raw J I foreign normal helper lo hi grid M fine minimum physicalBound rodBound earlyGap
      guard width height →
    let physical := Finset.univ.biUnion (fun i => (raw i).finsetCells)
    let outside := I.biUnion (fun r => (foreign r).finsetCells)
    finiteRegionCharge P (A.finsetCells \ physical) = 0 →
    Nonempty (ActualPositivePhaseSpine P A lo hi M fine grid physical outside J foreign
      (8 * (nativeCount + 8) + 1 + nativeCount + 32) earlyGap) := by sorry

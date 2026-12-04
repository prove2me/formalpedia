-- Prove2me | Theorems.hex_61.hex_4b.Thm_ContinuousRectangleTilings_exists_scheduledCapInputFootprints_of_geometry_four
-- name    : ContinuousRectangleTilings.exists_scheduledCapInputFootprints_of_geometry_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:10:26.201477+00:00
-- url     : https://prove2.me/theorems/614ba918-ff92-55f3-8fda-5bd4d7282891
-- title:
--   Exact projected inputs for a scheduled cap
-- statement:
--   For either cap of the original movie, construct its projected physical inventory with the specified separation and zero residual projected charge. A regular input is the original projected hole, while a run input is the projection of its actual scheduled reserve with the correct normal axis, periodic widths and wall margins.
-- source:
--   Lean project Theorems/RectangleTilingsScheduledCapInputs.lean, lines 28–191. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3e.hex_25.Def_RectangleTilingsAllocatedDirectionalRuns
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Extract the exact mixed projected cap inventory from its physical
slice and the complete scheduled wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_scheduledCapInputFootprints_of_geometry_four {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι β : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4) (B : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (kind : ι → DirectionalHoleKind movie) (assign : PhysicalRunIndex I kind → β)
    (band : β → EventInterval) (g0 B0 G bottom top expansion separation shortGap : ℕ)
    (pack : ∀ p : PhysicalRunIndex I kind,
      ScheduledRunFootprint A (B p.val) movie (physicalRunAxis p).val M bottom top expansion (band (assign p)))
    (hPhys : ∀ p ∈ I, DirectionalHoleAdmissible A (B p) movie M g0 B0 G (kind p))
    (hSep : (I : Set ι).Pairwise fun p q => (B p).SeparatedBy (B q) (G : ℤ))
    (hZero : finiteRegionCharge P (A.finsetCells \ I.biUnion (fun p => (B p).finsetCells)) = 0)
    (hSepBudget : separation + 2 * expansion ≤ G) (hShortBudget : shortGap + expansion ≤ G)
    (upper : Bool) (height : ℕ) (hHeight : height < g0) (z : ℤ)
    (hInside : A.lower movie ≤ z ∧ z < A.upper movie)
    (hz : if upper then A.upper movie - (height : ℤ) ≤ z ∧ z < A.upper movie
      else A.lower movie ≤ z ∧ z < A.lower movie + (height : ℤ)) :
    let J := physicalCapInventory I A B movie upper
    let ambient := projectedLatticeBox A movie
    ∃ Q : ι → HalfOpenLatticeBox 3, ∃ normal : ι → Fin 3,
      (∀ p ∈ J, (Q p).IsNestedIn ambient) ∧
      (∀ p ∈ J, ∀ j, (g0 : ℤ) ≤ (Q p).upper j - (Q p).lower j) ∧
      ((J : Set ι).Pairwise fun p q => (Q p).SeparatedBy (Q q) (separation : ℤ)) ∧
      finiteRegionCharge (deleteAxisPalette P movie) (ambient.finsetCells \ J.biUnion (fun p => (Q p).finsetCells)) = 0 ∧
      (∀ p ∈ J, (kind p).isBaseRun = false → Q p = projectedLatticeBox (B p) movie) ∧
      (∀ p (hpJ : p ∈ J) (hp : (kind p).isBaseRun = true), let r : PhysicalRunIndex I kind :=
          ⟨p, ((mem_physicalCapInventory I A B movie upper p).mp hpJ).1, hp⟩
        Q p = projectedLatticeBox (pack r).reserve movie ∧
        movie.succAbove (normal p) = (physicalRunAxis r).val ∧
        (∀ j, (M : ℤ) ∣ (Q p).upper j - (Q p).lower j) ∧
        (∀ j ≠ normal p, (Q p).upper j - (Q p).lower j ≤ (expansion : ℤ)) ∧
        ∀ j, let need : ℤ := ((if j = normal p then g0 else shortGap : ℕ) : ℤ)
          ((Q p).lower j = ambient.lower j ∨ need ≤ (Q p).lower j - ambient.lower j) ∧
          ((Q p).upper j = ambient.upper j ∨ need ≤ ambient.upper j - (Q p).upper j)) := by sorry

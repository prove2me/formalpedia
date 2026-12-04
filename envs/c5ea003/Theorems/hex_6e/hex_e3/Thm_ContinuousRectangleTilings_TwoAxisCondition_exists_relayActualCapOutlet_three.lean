-- Prove2me | Theorems.hex_6e.hex_e3.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_relayActualCapOutlet_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_relayActualCapOutlet_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:52:02.620712+00:00
-- url     : https://prove2.me/theorems/6ee3f3b5-f3bf-51ed-bb3b-20bfb608a2d2
-- title:
--   Relaying an actual cap outlet through a finite chart
-- statement:
--   Given a positively tiled cap and its old outlet, together with the required exterior chart and separated tail layer, construct a receiver on the actual tail face. Its output and the cap augmented by the chart region tile positively, and its charge is the negative of the cap and chart region's charge.
-- source:
--   Lean project Theorems/RectangleTilingsCapRelayPositive.lean, lines 13–121. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_7a.hex_bd.Def_RectangleTilingsFinitePhysicalWindowOutlet
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_52.hex_da.Def_RectangleTilingsProducerCollarInventory
import Definitions.hex_a7.hex_80.Def_RectangleTilingsFixedReceiverBuffer
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_08.hex_a7.Def_RectangleTilingsPhaseCapCellOutlet
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Preserve an actual early cap outlet while routing through a four-cell
relay. Only the final cell needs the late outgoing width and gap. -/

set_option autoImplicit false
set_option maxHeartbeats 5700000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_relayActualCapOutlet_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∀ oldK : ℕ, ∃ K fat clear : ℕ, 0 < fat ∧ 0 < clear ∧
    ∀ earlyGap lateGap lateHeight : ℕ,
      clear ≤ earlyGap → clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ lateHeight →
    ∀ {cap : HalfOpenLatticeBox 3}
      (oldX : ExteriorReceiver P M a oldK earlyGap cap) (F : HalfOpenLatticeBox 2)
      (oldHeight buffer : ℕ) (upper : Bool),
      oldX.axis = 0 → oldX.reflected = upper → a * (M : ℕ) + earlyGap ≤ oldX.height →
      oldX.height ≤ oldHeight → clear ≤ buffer →
      (∀ j : Fin 2, F.lower j ≤ oldX.frame.frame.box.lower j.succ ∧
        oldX.frame.frame.box.upper j.succ ≤ F.upper j) →
    let receiver := tailPrismBox (oldX.sourceCollarStart oldHeight) oldHeight F
    let early := fixedReceiverBuffer receiver 0 upper buffer
    ∀ {U : Finset (Site 3)} (A : ExteriorFatChart fat U) (head tail : Fin A.count),
      A.count ≤ 4 → head ≠ tail → A.cell head = early → A.closedFace head 0 upper →
      Disjoint cap.finsetCells U →
      Disjoint cap.finsetCells ((A.cell tail).farLayerBox 0 upper lateHeight).finsetCells →
      Disjoint U ((A.cell tail).farLayerBox 0 upper lateHeight).finsetCells →
      ((a * (M : ℕ) + lateGap : ℕ) : ℤ) ≤ (A.cell tail).upper 0 - (A.cell tail).lower 0 →
      (∀ j ≠ (0 : Fin 3), (projectedOutletWindowWidth M a K lateGap : ℤ) ≤
        (A.cell tail).upper j - (A.cell tail).lower j) →
      FiniteRegionTiling P (cap.finsetCells ∪ oldX.output) →
      ∃ X : ExteriorReceiver P M a K lateGap (A.cell tail),
        X.source = A.cell tail ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = lateHeight ∧
        (∀ j : Fin 2, (A.cell tail).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
          X.frame.frame.box.upper j.succ ≤ (A.cell tail).upper j.succ) ∧
        FiniteRegionTiling P ((cap.finsetCells ∪ U) ∪ X.output) ∧
        finiteRegionCharge P X.output = -finiteRegionCharge P (cap.finsetCells ∪ U) := by sorry

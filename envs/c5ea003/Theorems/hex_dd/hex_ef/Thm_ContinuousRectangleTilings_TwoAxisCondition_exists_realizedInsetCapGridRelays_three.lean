-- Prove2me | Theorems.hex_dd.hex_ef.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_realizedInsetCapGridRelays_three
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_realizedInsetCapGridRelays_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:09:09.745695+00:00
-- url     : https://prove2.me/theorems/ddef5b50-0708-5d38-bec7-de954138c6ee
-- title:
--   Positive inset-cap relays on a prescribed grid
-- statement:
--   Given an inset cap geometry with a compatible grid, protected rods and sufficient room, the theorem partitions the literal cap and constructs a relay for each corner piece. The relay cells align to the prescribed cuts. They and the terminal layer satisfy the stated obstacle clearance. The corner, relay cells and receiving outlet tile together, with outlet charge opposite the original corner charge.
-- source:
--   Lean project Theorems/RectangleTilingsRealizedInsetCapGridRelays.lean, lines 17–166. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face routing and clearance geometry (lines 189–204).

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_72.hex_1c.Def_RectangleTilingsSharedWindowPlaneGrid
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_a3.hex_58.Def_RectangleTilingsCapCornerReservedBand
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_94.hex_29.Def_RectangleTilingsPrivateCapProducerGeometry
import Definitions.hex_4c.hex_33.Def_RectangleTilingsCapCornerEscapeChain
import Definitions.hex_92.hex_63.Def_RectangleTilingsCapCornerLeadTail
import Definitions.hex_13.hex_17.Def_RectangleTilingsCapCornerLeadGeometry
import Definitions.hex_89.hex_38.Def_RectangleTilingsCapFourCellRelayChart
import Definitions.hex_12.hex_cd.Def_RectangleTilingsInsetLiteralCapPartition
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_52.hex_39.Def_RectangleTilingsProjectedOverlapOutlet
import Definitions.hex_38.hex_6f.Def_RectangleTilingsOppositeReceiverFrame
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_49.hex_1a.Def_RectangleTilingsInsetPhaseCapGrid
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_3d.hex_ef.Def_RectangleTilingsCapRelayNeighborhoods
import Definitions.hex_1e.hex_d4.Def_RectangleTilingsCapEscapeEnvelope
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! An actual phase cap is partitioned before any late escape is selected.
Each uncovered corner then receives an inward phased, positive export. -/

set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open SparseDetours

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_realizedInsetCapGridRelays_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ D : ℕ, 0 < D ∧
    ∀ (M : ℕ+) (_hM : ∀ T ∈ P, ∀ j, (T j : ℕ) ∣ (M : ℕ)), D ≤ (M : ℕ) →
    ∃ minimum : ℕ, 0 < minimum ∧
    ∀ a : ℕ, minimum ≤ a → Nat.ModEq (M : ℕ) a 1 →
    ∃ K depth meshMin columnMin fat clear : ℕ,
      0 < depth ∧ 0 < meshMin ∧ 0 < columnMin ∧ 0 < fat ∧ 0 < clear ∧
    ∀ {ι ν : Type} (I : Finset ι) (R : ι → HalfOpenLatticeBox 3)
      (J : Finset ν) (F : ν → HalfOpenLatticeBox 3) (own : ν → Fin 3)
      (A : HalfOpenLatticeBox 3) (B : HalfOpenLatticeBox 2)
      (phase : Site 2) (mesh : ℕ+) (rodBound N height wide lead outputHeight earlyGap lateGap geometryGap margin : ℕ)
      (cut start finish : ℤ) (capHeight : ℕ) (upper : Bool),
    let U := tailLatticeBox A
    let cap := inwardCapPrism cut capHeight (!upper) U
    let total := height + lead + outputHeight
    let cornerReach := reach N mesh rodBound wide geometryGap + ((2 * (mesh : ℕ) + 3 * (mesh : ℕ) + wide + margin : ℕ) : ℤ) +
      3 * (mesh : ℤ) + wide
    (capHeight = 0 ∨ depth ≤ capHeight) → meshMin ≤ (mesh : ℕ) → (M : ℕ) ∣ (mesh : ℕ) →
    (∀ j, (mesh : ℤ) ≤ B.lower j - U.lower j ∧ (mesh : ℤ) ≤ U.upper j - B.upper j) →
    (∀ j, B.lower j - U.lower j < ((2 * (mesh : ℕ) : ℕ) : ℤ) ∧
      U.upper j - B.upper j < ((2 * (mesh : ℕ) : ℕ) : ℤ)) →
    (∀ j, B.lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ B.upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
    (∀ j, ((2 * (mesh : ℕ) : ℕ) : ℤ) ≤ B.upper j - B.lower j) →
    (∀ i ∈ I, ((R i).upper 0 ≤ cap.lower 0 ∨ cap.upper 0 ≤ (R i).lower 0) ∨
      (R i).lower 0 ≤ cap.lower 0 ∧ cap.upper 0 ≤ (R i).upper 0) →
    (∀ i ∈ I, (R i).lower 0 ≤ cap.lower 0 → cap.upper 0 ≤ (R i).upper 0 →
      ∀ j, (tailLatticeBox (R i)).lower j ∈ insetPhaseCapCuts U B phase mesh j ∧
        (tailLatticeBox (R i)).upper j ∈ insetPhaseCapCuts U B phase mesh j) →
    (∀ r ∈ J, (F r).lower 0 ≤ (F r).upper 0) →
    (∀ r ∈ J, ∀ j ≠ own r, (F r).upper j - (F r).lower j ≤ (rodBound : ℤ)) →
    (∀ r ∈ J, ∀ j ≠ own r, A.lower j + ((3 * (mesh : ℕ) + earlyGap : ℕ) : ℤ) ≤ (F r).lower j ∧
      (F r).upper j + ((3 * (mesh : ℕ) + earlyGap : ℕ) : ℤ) ≤ A.upper j) →
    J.card ≤ N → (M : ℕ) ∣ height → (M : ℕ) ∣ lead → (M : ℕ) ∣ outputHeight →
    (mesh : ℕ) ∣ wide → (mesh : ℕ) ∣ margin →
    clear ≤ lateGap → a * (M : ℕ) + lateGap ≤ outputHeight →
    max fat (a * (M : ℕ) + lateGap) ≤ height →
    max fat (projectedOutletWindowWidth M a K lateGap) ≤ wide →
    (∀ j, 2 * reach N mesh rodBound wide geometryGap + (wide : ℤ) + 2 * (margin : ℤ) ≤ B.upper j - B.lower j) →
    earlyGap ≤ geometryGap → 3 * (mesh : ℕ) + fat ≤ margin →
    start ≡ cut [ZMOD (M : ℤ)] →
    (if upper then finish + (columnMin : ℤ) ≤ cut else cut + (columnMin : ℤ) ≤ start) →
    ((((J.card + 1) * ((total + rodBound + 2 * geometryGap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start →
    ∃ S : InsetLiteralCapPartition P U B I R phase mesh cut capHeight upper,
      ∀ C : ↥S.corners, ∃ (band : ℤ) (q : Site 2),
        let z := capEscapeTurnStart band lead outputHeight upper
        let lowerWall := decide (C.val.lower 1 = A.lower 2)
        let cell := capEscapeLeadCell C.val q cut z height wide lead upper lowerWall
        let body := Finset.univ.biUnion (fun v => (cell v).finsetCells)
        let envelope := capEscapeEnvelope C.val q wide
        start ≤ band ∧ band + (total : ℤ) ≤ finish ∧
        (∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j) ∧
        (if lowerWall then C.val.upper 1 + (fat : ℤ) ≤ q 1
          else q 1 + (wide : ℤ) + (fat : ℤ) ≤ C.val.lower 1) ∧
        (square wide q).IsNestedIn B ∧ NearSameCapCorner U C.val envelope cornerReach ∧
        (∀ v, (tailLatticeBox (cell v)).IsNestedIn envelope) ∧
        (tailLatticeBox ((cell 3).farLayerBox 0 upper outputHeight)).IsNestedIn envelope ∧
        (∀ v j, (cell v).lower j.succ ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh ∧
          (cell v).upper j.succ ∈ wallTrimmedGridCuts (U.lower j) (U.upper j) (phase j) mesh) ∧
        (∀ v, (cell v).lower 0 ≡ cut [ZMOD (M : ℤ)] ∧ (cell v).upper 0 ≡ cut [ZMOD (M : ℤ)]) ∧
        finiteRegionCharge P body = 0 ∧
        (∀ r ∈ J, (cell 0).SeparatedBy (F r) (earlyGap : ℤ) ∧ (cell 1).SeparatedBy (F r) (earlyGap : ℤ) ∧
          (cell 2).SeparatedBy (F r) (geometryGap : ℤ) ∧ (cell 3).SeparatedBy (F r) (geometryGap : ℤ) ∧
          ((cell 3).farLayerBox 0 upper outputHeight).SeparatedBy (F r) (geometryGap : ℤ)) ∧
        ∃ X : ExteriorReceiver P M a K lateGap (cell 3),
          X.source = cell 3 ∧ X.axis = 0 ∧ X.reflected = upper ∧ X.height = outputHeight ∧
          (∀ j : Fin 2, (cell 3).lower j.succ ≤ X.frame.frame.box.lower j.succ ∧
            X.frame.frame.box.upper j.succ ≤ (cell 3).upper j.succ) ∧
          FiniteRegionTiling P (((inwardCapPrism cut capHeight (!upper) C.val).finsetCells ∪ body) ∪ X.output) ∧
          finiteRegionCharge P X.output = -finiteRegionCharge P (inwardCapPrism cut capHeight (!upper) C.val).finsetCells := by sorry

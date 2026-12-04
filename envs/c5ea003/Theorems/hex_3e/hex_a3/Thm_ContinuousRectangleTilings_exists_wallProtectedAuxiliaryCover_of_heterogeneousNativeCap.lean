-- Prove2me | Theorems.hex_3e.hex_a3.Thm_ContinuousRectangleTilings_exists_wallProtectedAuxiliaryCover_of_heterogeneousNativeCap
-- name    : ContinuousRectangleTilings.exists_wallProtectedAuxiliaryCover_of_heterogeneousNativeCap
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:53:50.959482+00:00
-- url     : https://prove2.me/theorems/3ea348ce-aca7-59ac-9fc1-bbaa1887e97a
-- title:
--   Wall-protected auxiliary covers for heterogeneous caps
-- statement:
--   A heterogeneous projected cap with zero auxiliary bar charge has an exact auxiliary primitive cover of the region outside its held arrays together with the prescribed input and path regions. The cover retains the designated alternatives at its normal walls and a minimum normal contact width.
-- source:
--   Lean project Theorems/RectangleTilingsWallProtectedHeterogeneousCap.lean, lines 14–228. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_d5.hex_5e.Def_RectangleTilingsAuxiliaryCutAtlasCover
import Definitions.hex_17.hex_5d.Def_RectangleTilingsCompressedCutFamilies
import Definitions.hex_e1.hex_62.Def_RectangleTilingsCompressedNativeInput
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_bb.hex_d1.Def_RectangleTilingsCentralReceiverExterior
import Definitions.hex_f2.hex_e0.Def_RectangleTilingsRoutedPhysicalFillerFloors
import Definitions.hex_f3.hex_35.Def_RectangleTilingsProjectedWindowOutlet
import Definitions.hex_8d.hex_c4.Def_RectangleTilingsNativePathChart
import Definitions.hex_90.hex_52.Def_RectangleTilingsNativeLandingChart
import Definitions.hex_e1.hex_8e.Def_RectangleTilingsNativeCorePrefix
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_b2.hex_ea.Def_RectangleTilingsWallReserveCharts
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cc.hex_47.Def_RectangleTilingsPeriodicSourceWallSplit
import Definitions.hex_83.hex_c9.Def_RectangleTilingsNativeAtlasWallEligibility
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Apply the actual positive auxiliary solver after taking out an early wall reserve. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open EarlyWallReserve

theorem ContinuousRectangleTilings.exists_wallProtectedAuxiliaryCover_of_heterogeneousNativeCap
    (M c d : ℕ+) (width : ℕ) (hWide : 0 < width) (hc : width ≤ c) (hd : width ≤ d)
    (hcd : Nat.Coprime c d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (period : ℕ+)
      (_hPeriod : ∀ R ∈ auxiliaryBarPalette M c d, ∀ j, (R j : ℕ) ∣ (period : ℕ))
      (_hM : (M : ℕ) ∣ (period : ℕ)), D ≤ (period : ℕ) →
      ∀ reserve : ℕ, (period : ℤ) ∣ (reserve : ℤ) →
      ∃ minimum : ℕ, 0 < minimum ∧
      ∀ a : ℕ, minimum ≤ a → Nat.ModEq (period : ℕ) a 1 →
      ∃ K nativeFat nativeClear : ℕ, 0 < nativeFat ∧ 0 < nativeClear ∧
      ∀ N arrayCount arrayBound nativeCount arrayGroups : ℕ, ∃ regularFat regularClear : ℕ,
        0 < regularFat ∧ 0 < regularClear ∧
      ∀ gap depth : ℕ, nativeClear ≤ gap → regularClear ≤ gap → a * period + gap ≤ depth →
      ∃ bound : ℕ,
      ∀ (A : HalfOpenLatticeBox 3) {region : Finset (Site 3)}
        (G : ExteriorFatChart ((regularFat : ℤ) + 2 * (reserve : ℤ)) region)
        {κ τ : Type} [Fintype κ] [Fintype τ]
        (input path : κ → Finset (Site 3))
        (C : ∀ i, ExteriorFatChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (path i))
        (first last : ∀ i, Fin (C i).count)
        (F : ∀ i, CohortInputBoxChart ((nativeFat : ℤ) + 2 * (reserve : ℤ)) (input i) ((C i).cell (first i)))
        (R S : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3) (side : κ → Bool)
        (mark : κ ⊕ τ → Fin G.count) (oldCount : τ → ℕ)
        (old : ∀ t, Fin (oldCount t) → HalfOpenLatticeBox 3),
      (∀ j, A.lower j + 2 * (reserve : ℤ) < A.upper j) →
      Function.Injective mark → G.count ≤ N → Fintype.card κ ≤ nativeCount → Fintype.card τ ≤ arrayGroups →
      (∀ i, (C i).count ≤ 7) → (∀ i, Disjoint (input i) (path i)) →
      (Pairwise fun i j => Disjoint (input i ∪ path i) (input j ∪ path j)) →
      (∀ i, input i ∪ path i ⊆ (R i).finsetCells) →
      (∀ i, Disjoint region (R i).finsetCells) → (∀ i j, (R i).lower j < (R i).upper j) →
      (∀ i, ((C i).cell (last i)).IsNestedIn (R i) ∧ (S i).IsNestedIn ((C i).cell (last i))) →
      (∀ i, if side i then (S i).lower (axis i) = (R i).lower (axis i)
        else (S i).upper (axis i) = (R i).upper (axis i)) →
      (∀ i, ((a * period + gap : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper (axis i) - (S i).lower (axis i)) →
      (∀ i j, j ≠ axis i → 2 * ((a * period + gap : ℕ) : ℤ) + 2 * (gap : ℤ) +
        ((K * (a * period + period + gap) : ℕ) : ℤ) + 2 * (reserve : ℤ) ≤ (S i).upper j - (S i).lower j) →
      (∀ i, let B := G.cell (mark (.inl i))
        (depth : ℤ) + 2 * (reserve : ℤ) ≤ B.upper (axis i) - B.lower (axis i)) →
      (∀ i, let B := G.cell (mark (.inl i))
        ∀ j ≠ axis i, B.lower j ≤ (S i).lower j ∧ (S i).upper j ≤ B.upper j) →
      (∀ i, let B := G.cell (mark (.inl i))
        ∀ j ≠ axis i, (R i).lower j ≤ B.lower j ∧ B.upper j ≤ (R i).upper j) →
      (∀ i, let B := G.cell (mark (.inl i))
        if side i then B.upper (axis i) = (R i).lower (axis i)
        else B.lower (axis i) = (R i).upper (axis i)) →
      (∀ t, oldCount t ≤ arrayCount) →
      (∀ t p j, (minimum : ℤ) ≤ (old t p).upper j - (old t p).lower j ∧
        (old t p).upper j - (old t p).lower j ≤ (arrayBound : ℤ)) →
      (∀ t p j, let B := G.cell (mark (.inr t))
        (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ (old t p).lower j - B.lower j ∧
        (regularClear : ℤ) + 2 * (reserve : ℤ) ≤ B.upper j - (old t p).upper j) →
      (∀ t, Pairwise fun p q => (old t p).SeparatedBy (old t q) ((regularClear : ℤ) + 2 * (reserve : ℤ))) →
      (∀ v, EligibleBox A (G.cell v) reserve) →
      (∀ i v, EligibleBox A ((C i).cell v) reserve) →
      (∀ i v, EligibleBox A ((F i).box v) reserve) →
      (∀ i, EligibleBox A (R i) reserve ∧ EligibleBox A (S i) reserve) →
      (∀ t p j, (A.lower j + (reserve : ℤ) < (old t p).lower j ∧ (old t p).lower j < A.upper j - (reserve : ℤ)) ∧
        (A.lower j + (reserve : ℤ) < (old t p).upper j ∧ (old t p).upper j < A.upper j - (reserve : ℤ))) →
      let arrays := Finset.univ.biUnion fun t => Finset.univ.biUnion fun p => (old t p).finsetCells
      let active := (region \ arrays) ∪ Finset.univ.biUnion (fun i => input i ∪ path i)
      active ⊆ A.finsetCells → finiteRegionCharge (auxiliaryBarPalette M c d) active = 0 →
      ∃ W : AuxiliaryBasePrimitiveCover M width bound active,
        ∀ p, (W.box p).NormalWallMargins A (W.normal p) reserve ∧
          (W.box p).NormalContactWidth A (W.normal p) reserve := by sorry

-- Prove2me | Theorems.hex_0b.hex_b1.Thm_ContinuousRectangleTilings_FixedApertureBentExit_exists_restoredStartingLandingChart
-- name    : ContinuousRectangleTilings.FixedApertureBentExit.exists_restoredStartingLandingChart
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:17:24.167179+00:00
-- url     : https://prove2.me/theorems/0bb1c799-65da-5629-bdec-7d0f95e6c9a9
-- title:
--   Restoring the sleeve of a starting landing arm
-- statement:
--   Given the fixed bent endpoint geometry, a positive cell width $f$ supported by the landing bounds, and a width-$f$ exterior chart on the starting landing region, suppose the old cuts and literal arm levels together are at least $f$ apart. The exterior chart extends to the union with the actual arm sleeve, preserves its old cells, and adds at most 27 cells.
-- source:
--   Lean project Theorems/RectangleTilingsRestoredStartingLanding.lean, lines 46–136.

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_a3.hex_00.Def_RectangleTilingsNativeArmRoof
import Definitions.hex_f8.hex_7b.Def_RectangleTilingsStartingCollarLandingChart
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_e9.hex_e2.Def_RectangleTilingsNativeTrackGridChart
import Definitions.hex_ff.hex_6c.Def_RectangleTilingsNativeTrackCuts
import Definitions.hex_19.hex_18.Def_RectangleTilingsNativeArmCore
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_b7.Def_RectangleTilingsBentExitFamily
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Restore the literal G shoulder while keeping the periodic collar reserved. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.FixedApertureBentExit.exists_restoredStartingLandingChart
    {J : Type} [Fintype J] {banned : Fin 3 → Finset ℤ}
    {T pad minSpan turnMargin extra : ℕ} {F : HalfOpenLatticeBox 3} {f L : Fin 3 → ℕ}
    {s : Fin 3 → Bool} {cut : ℤ}
    (X : FixedApertureBentExit J banned T pad minSpan turnMargin extra F f L s 1 cut)
    (w u : Fin 2 → ℕ) (lo hi : Site 3) (wing fat : ℕ) (level : ℤ)
    (hFat : 0 < fat) (hT : fat ≤ T) (hPad : fat ≤ pad) (hy : fat ≤ f 1)
    (hx : f 0 + fat ≤ L 0)
    (hL : ∀ j, f j ≤ L j) (hLo : ∀ j, lo j ≤ 0)
    (hHi : ∀ j, (openCornerReach f L j : ℤ) + 1 ≤ hi j)
    (hTurn : (openCornerReach f L 0 : ℤ) ≤ cut)
    (hLevel : if s 2 then level ≤ openCornerAnchor F s 2 - 1 - (f 2 : ℤ)
      else openCornerAnchor F s 2 + (f 2 : ℤ) < level) :
    let a := openCornerAnchor F s
    let A := openCornerBox a s lo hi
    let box := X.startingLandingBoxes w u A wing level
    let levels := bentTrackChartLevels A box
    let full (j : Fin 3) := levels j ∪ nativeRawPhysicalLevels a s f L j
    let U := cohortCommonExterior A Finset.univ box
    let arm := nativeExitArm a s f L 1
    let sleeve := arm.finsetCells \ X.native.literalArmCore.finsetCells
    ∀ C : ExteriorFatChart fat U,
      (∀ v, (C.cell v).IsGridCell levels) →
      (∀ j x y, x ∈ full j → y ∈ full j → x < y → (fat : ℤ) ≤ y - x) →
      ∃ D : ExteriorFatChart fat (U ∪ sleeve),
        D.count ≤ C.count + 27 ∧ ∀ v : Fin C.count, ∃ t, D.cell t = C.cell v := by sorry

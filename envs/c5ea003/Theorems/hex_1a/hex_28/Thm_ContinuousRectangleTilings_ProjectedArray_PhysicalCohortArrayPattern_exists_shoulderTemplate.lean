-- Prove2me | Theorems.hex_1a.hex_28.Thm_ContinuousRectangleTilings_ProjectedArray_PhysicalCohortArrayPattern_exists_shoulderTemplate
-- name    : ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern.exists_shoulderTemplate
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:17:13.52171+00:00
-- url     : https://prove2.me/theorems/1a288c20-64a5-5581-90c5-1410f3f0fdb4
-- title:
--   Compact shoulder template for literal array atoms
-- statement:
--   Construct an array pattern in a compressed room whose surrounding shoulders have one auxiliary period of width. A monotone phase-preserving stretch restores all marked old cuts and expands the shoulders to the prescribed real width while leaving every atom's side length fixed.
-- source:
--   Lean project Theorems/RectangleTilingsOrdinaryArrayShoulderTemplate.lean, lines 227–323. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_9e.hex_a9.Def_RectangleTilingsCohortStretchCover
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_72.hex_15.Def_RectangleTilingsDiagonalFootprintPlacement
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch
import Definitions.hex_6b.hex_e5.Def_RectangleTilingsCapRoomTemplate
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Wide shoulders for the exact finite cohort array without altering its surrounding marked cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section

namespace ContinuousRectangleTilings







end ContinuousRectangleTilings

section
namespace ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern
end ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern

open scoped BigOperators

theorem ContinuousRectangleTilings.ProjectedArray.PhysicalCohortArrayPattern.exists_shoulderTemplate
    {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {input : Finset (Site 3)} {old : HalfOpenLatticeBox 3} {scale oldGap front bound : ℕ}
    (X : PhysicalCohortArrayPattern P M movie input old scale oldGap front bound)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (hScale : Nat.ModEq (M : ℕ) scale 1)
    (hScalePos : 0 < scale)
    (room : HalfOpenLatticeBox 3) (levels : Fin 3 → Finset ℤ) (N floor gap W : ℕ) (period : ℕ+)
    (hLevels : ∀ j, (levels j).card ≤ N) (hGap : 2 * (period : ℕ) < gap)
    (hW : (period : ℕ) ≤ W) (hPeriod : (period : ℕ) ∣ W) :
    let keep := max floor (footprintPackingWidth (M : ℕ) scale gap bound)
    let growth := 2 * bound * (W - (period : ℕ))
    (∀ j, (capRoomTemplateWidth (period : ℕ) keep N growth : ℤ) ≤ room.upper j - room.lower j) →
    ∃ lo hi : Site 3,
    ∃ C : ∀ j, FiniteCutCompression (insert (lo j) (insert (hi j) (levels j))) period keep,
    ∃ g : Fin 3 → ℤ → ℤ,
    let compact := compressCutBox C ⟨lo, hi⟩
    ∃ Y : PhysicalCohortArrayPattern P M movie input compact scale gap front bound,
      Y.count = X.count ∧
      (∀ j, StrictMono (g j)) ∧ (∀ j u, g j u ≡ u [ZMOD (period : ℤ)]) ∧
      (∀ j u, u ∈ levels j → g j ((C j).compressed u) = u) ∧
      (∀ j, g j (compact.lower j) = lo j ∧ g j (compact.upper j) = hi j) ∧
      (∀ j, room.lower j ≤ lo j ∧ lo j < hi j ∧ hi j ≤ room.upper j) ∧
      ∀ p j, let F := arrayFootprint movie (Y.array p) scale
        g j (F.upper j) - g j (F.lower j) = F.upper j - F.lower j ∧
        g j (F.lower j - (period : ℤ)) = g j (F.lower j) - (W : ℤ) ∧
        g j (F.upper j + (period : ℤ)) = g j (F.upper j) + (W : ℤ) := by sorry

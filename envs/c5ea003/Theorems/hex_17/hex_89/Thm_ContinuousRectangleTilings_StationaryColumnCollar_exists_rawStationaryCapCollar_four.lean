-- Prove2me | Theorems.hex_17.hex_89.Thm_ContinuousRectangleTilings_StationaryColumnCollar_exists_rawStationaryCapCollar_four
-- name    : ContinuousRectangleTilings.StationaryColumnCollar.exists_rawStationaryCapCollar_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:39:30.056435+00:00
-- url     : https://prove2.me/theorems/1789409a-a3ac-5021-b5db-89d0c08f8e0e
-- title:
--   Raw stationary cap collar with at most six face patches
-- statement:
--   Partition the shell of a stationary projected box into at most six disjoint face patches and a direct positive remainder. Each patch supplies a period-divisible normal span and a phase-compatible transverse baseline that gives future outlets the required clearance from the inner physical stock.
-- source:
--   Lean project Theorems/RectangleTilingsRawStationaryCapCollar.lean, lines 14–154. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_bb.hex_0f.Def_RectangleTilingsFatOuterCapPalette
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_cb.hex_da.Def_RectangleTilingsBoundedMacroHoleFiller
import Definitions.hex_bb.hex_12.Def_RectangleTilingsRoutedFragmentHoles
import Definitions.hex_4e.hex_43.Def_RectangleTilingsCohortUpperChart
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_31.hex_5e.Def_RectangleTilingsCohortCompressedCapGeometry
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Prepare the full stationary collar before choosing ports. -/

set_option autoImplicit false
set_option maxHeartbeats 2650000
noncomputable section

section
namespace ContinuousRectangleTilings.StationaryColumnCollar
end ContinuousRectangleTilings.StationaryColumnCollar
open ContinuousRectangleTilings
open ContinuousRectangleTilings.StationaryColumnCollar

open ProjectedArray

theorem ContinuousRectangleTilings.StationaryColumnCollar.exists_rawStationaryCapCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (radius : ℤ) (hR : 0 ≤ radius) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3) (W space : ℤ)
      (movie : Fin 4) (start : ℤ) (height : ℕ),
      inner.IsNestedIn outer →
      (∀ j, (cutoff : ℤ) ≤ inner.upper j - inner.lower j) →
      (∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j) →
      (∀ j b, let a := annularGridInterval outer inner j (some b)
        a.2 - a.1 = 0 ∨ a.2 - a.1 = W) →
      (∀ j, ∃ b : Bool, (j, b) ∈ availableFaces outer inner) →
      0 ≤ space → space + 2 * radius + (M : ℤ) < W → (cutoff : ℤ) ≤ W →
      (M : ℤ) ∣ W → cutoff ≤ height →
      let faces := availableFaces outer inner
      let shell := outer.finsetCells \ inner.finsetCells
      ∃ (selected : Fin 3 → Bool) (base : ↥faces → Site 3) (direct : Finset (Site 3)),
        let patch (f : ↥faces) := facePatch outer inner selected f.val
        let faceCells := Finset.univ.biUnion fun f => (patch f).finsetCells
        faces.card ≤ 6 ∧
        (∀ f, let n := f.val.1
          (patch f).lower n < (patch f).upper n ∧
          (M : ℤ) ∣ (patch f).upper n - (patch f).lower n ∧
          (∀ j ≠ n, (patch f).lower j + radius ≤ base f j ∧ base f j + radius < (patch f).upper j ∧
            (M : ℤ) ∣ base f j - (patch f).lower j) ∧
          ∀ Q : HalfOpenLatticeBox 3,
            (∀ j ≠ n, base f j ≤ Q.lower j ∧ Q.upper j ≤ base f j + radius) →
            Q.SeparatedBy inner space) ∧
        Pairwise (fun f g => Disjoint (patch f).finsetCells (patch g).finsetCells) ∧
        Disjoint faceCells direct ∧ faceCells ∪ direct = shell ∧
        FiniteRegionTiling P (extrudedRegion movie start height direct) ∧
        finiteRegionCharge (periodPalette M) shell = 0 := by sorry

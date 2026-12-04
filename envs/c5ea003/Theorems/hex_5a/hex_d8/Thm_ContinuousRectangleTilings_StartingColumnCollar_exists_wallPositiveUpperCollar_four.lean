-- Prove2me | Theorems.hex_5a.hex_d8.Thm_ContinuousRectangleTilings_StartingColumnCollar_exists_wallPositiveUpperCollar_four
-- name    : ContinuousRectangleTilings.StartingColumnCollar.exists_wallPositiveUpperCollar_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:11:10.558487+00:00
-- url     : https://prove2.me/theorems/5ad8a814-8cf7-53f8-b0e2-4012b99cae1c
-- title:
--   A positive starting upper collar with two protected outlets
-- statement:
--   For a starting collar satisfying the stated periodic widths and clearance bounds, the theorem produces exactly two positive-width outlets through the two collar faces. They have the specified wall and physical-footprint clearance. The extruded faces and corner tile after removing those outlets, whose total charge equals that of the complete collar patch.
-- source:
--   Lean project Theorems/RectangleTilingsWallStartingUpper.lean, lines 24–146. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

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
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_39.hex_e9.Def_RectangleTilingsStartingColumnCollarCore
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The positive literal starting-column collar, including its directly tiled corner. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
noncomputable section

section
namespace ContinuousRectangleTilings.StartingColumnCollar
end ContinuousRectangleTilings.StartingColumnCollar
open ContinuousRectangleTilings
open ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

theorem ContinuousRectangleTilings.StartingColumnCollar.exists_wallPositiveUpperCollar_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (width : ℕ) (hWidth : 0 < width) (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ minimum : ℕ, ∃ radius : ℤ, 0 < minimum ∧ 0 < radius ∧
      ∀ (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3) (clearance margin : ℤ)
        (movie : Fin 4) (start : ℤ) (height : ℕ),
      0 ≤ clearance → C.original.carrier.IsNestedIn B → (∀ k, (C.face k).IsNestedIn B) →
      (∀ k, margin ≤ (C.footprintWidth (normal k) : ℤ)) →
      (∀ k, margin ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k) →
      (∀ k, 0 < C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k) →
      (∀ k, 2 * (clearance + radius + 1) + (M : ℤ) ≤ (C.extensionWidth k : ℤ)) →
      (∀ j ≠ (0 : Fin 3), 2 * (radius + 1) + (M : ℤ) ≤ (C.footprintWidth j : ℤ)) →
      (∀ j, (minimum : ℤ) ≤ C.corner.upper j - C.corner.lower j) →
      max minimum (2 * width + (M : ℕ)) ≤ height →
      let full := extrudedRegion movie start height (((C.face 0).finsetCells ∪ (C.face 1).finsetCells) ∪ C.corner.finsetCells)
      ∃ (ports : Finset (Site 4)) (S : LiteralMoviePorts M movie (start + (height : ℤ)) (width + M) 2 true ports),
        S.count = 2 ∧
        (∀ t j, j ≠ S.normal t → (width : ℤ) ≤ (S.box t).upper j - (S.box t).lower j) ∧
        (∀ t, ∃ k : Fin 2, S.normal t = movie.succAbove (normal k) ∧
          (S.box t).lower (S.normal t) = (C.face k).lower (normal k) ∧
          (S.box t).upper (S.normal t) = (C.face k).upper (normal k) ∧
          B.lower (normal k) + margin ≤ (S.box t).lower (S.normal t) ∧
          (S.box t).upper (S.normal t) + margin ≤ B.upper (normal k)) ∧
        (∀ t, (S.footprint t).SeparatedBy C.original.footprint clearance) ∧
        (Pairwise fun t u => (S.footprint t).SeparatedBy (S.footprint u) guard) ∧
        ports ⊆ full ∧ FiniteRegionTiling P (full \ ports) ∧
         finiteRegionCharge P ports = finiteRegionCharge P full ∧
         (∀ t, if C.reflected 0 then (S.footprint t).upper 0 + clearance ≤ C.original.footprint.lower 0
           else C.original.footprint.upper 0 + clearance ≤ (S.footprint t).lower 0) ∧
         (∀ t j, movie.succAbove j ≠ S.normal t →
           guard ≤ (S.box t).lower (movie.succAbove j) - B.lower j ∧
           guard ≤ B.upper j - (S.box t).upper (movie.succAbove j)) := by sorry

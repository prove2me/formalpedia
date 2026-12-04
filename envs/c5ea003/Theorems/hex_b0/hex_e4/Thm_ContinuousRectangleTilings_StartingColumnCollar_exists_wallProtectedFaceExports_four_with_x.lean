-- Prove2me | Theorems.hex_b0.hex_e4.Thm_ContinuousRectangleTilings_StartingColumnCollar_exists_wallProtectedFaceExports_four_with_x
-- name    : ContinuousRectangleTilings.StartingColumnCollar.exists_wallProtectedFaceExports_four_with_x
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:07:08.464687+00:00
-- url     : https://prove2.me/theorems/b0e4f120-d12d-5902-a3f4-9ed0ff6d5be8
-- title:
--   Wall-protected top exports from the two starting collar faces
-- statement:
--   For the two prescribed faces of a starting column collar, choose top ports at a fixed aperture and within the same positive collar domains. They keep the exact normal spans, have the requested wall and pair guards and clear the original footprint along the first projected coordinate.
-- source:
--   Lean project Theorems/RectangleTilingsWallStartingFaceExports.lean, lines 22–137. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Actual protected upper exports in the two free extensions of a starting column. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

section
namespace ContinuousRectangleTilings.StartingColumnCollar
end ContinuousRectangleTilings.StartingColumnCollar
open ContinuousRectangleTilings
open ContinuousRectangleTilings.StartingColumnCollar

theorem ContinuousRectangleTilings.StartingColumnCollar.exists_wallProtectedFaceExports_four_with_x {P : Finset (Box 4)}
    (M : ℕ+) (width : ℕ) (hWidth : 0 < width) (retile : PrimitiveWindowRetiler P M width)
    (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ radius : ℤ, 0 < radius ∧
      ∀ (C : StartingColumnCollar) (B : HalfOpenLatticeBox 3) (clearance margin : ℤ)
        (movie : Fin 4) (start : ℤ) (height : ℕ),
      0 ≤ clearance → C.original.carrier.IsNestedIn B → (∀ k, (C.face k).IsNestedIn B) →
      (∀ k, margin ≤ (C.footprintWidth (normal k) : ℤ)) →
      (∀ k, margin ≤ (C.carrierWidth (normal k) : ℤ) - C.footprintWidth (normal k) - C.collarWidth k) →
      (∀ k, 0 < C.collarWidth k ∧ (M : ℕ) ∣ C.collarWidth k) →
      (∀ k, 2 * (clearance + radius + 1) + (M : ℤ) ≤ (C.extensionWidth k : ℤ)) →
      (∀ j ≠ (0 : Fin 3), 2 * (radius + 1) + (M : ℤ) ≤ (C.footprintWidth j : ℤ)) →
      2 * width + (M : ℕ) ≤ height →
      ∃ Q : Fin 2 → HalfOpenLatticeBox 4,
        (∀ k, let support := movie.succAbove (normal k)
          (Q k).lower support = (C.face k).lower (normal k) ∧
          (Q k).upper support = (C.face k).upper (normal k) ∧
          (Q k).upper movie = start + (height : ℤ) ∧
          (∀ j ≠ support, (width : ℤ) ≤ (Q k).upper j - (Q k).lower j ∧
            (Q k).upper j - (Q k).lower j < (width : ℤ) + M) ∧
          B.lower (normal k) + margin ≤ (Q k).lower support ∧
          (Q k).upper support + margin ≤ B.upper (normal k) ∧
          (projectedLatticeBox (Q k) movie).SeparatedBy C.original.footprint clearance ∧
          (Q k).finsetCells ⊆ extrudedRegion movie start height (C.face k).finsetCells ∧
          FiniteRegionTiling P (extrudedRegion movie start height (C.face k).finsetCells \ (Q k).finsetCells) ∧
          finiteRegionCharge P (Q k).finsetCells =
            finiteRegionCharge P (extrudedRegion movie start height (C.face k).finsetCells)) ∧
        (Pairwise fun k l => (projectedLatticeBox (Q k) movie).SeparatedBy (projectedLatticeBox (Q l) movie) guard) ∧
        (∀ k, if C.reflected 0 then
          (projectedLatticeBox (Q k) movie).upper 0 + clearance ≤ C.original.footprint.lower 0
          else C.original.footprint.upper 0 + clearance ≤ (projectedLatticeBox (Q k) movie).lower 0) ∧
        (∀ k j, j ≠ normal k →
          guard ≤ (Q k).lower (movie.succAbove j) - B.lower j ∧ guard ≤ B.upper j - (Q k).upper (movie.succAbove j)) := by sorry

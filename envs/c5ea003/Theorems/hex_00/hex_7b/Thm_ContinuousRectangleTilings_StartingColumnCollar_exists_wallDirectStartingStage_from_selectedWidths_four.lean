-- Prove2me | Theorems.hex_00.hex_7b.Thm_ContinuousRectangleTilings_StartingColumnCollar_exists_wallDirectStartingStage_from_selectedWidths_four
-- name    : ContinuousRectangleTilings.StartingColumnCollar.exists_wallDirectStartingStage_from_selectedWidths_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:31:06.676584+00:00
-- url     : https://prove2.me/theorems/007b372b-7e3e-566d-897f-535edc597302
-- title:
--   A direct starting stage from the same selected collar widths
-- statement:
--   For a four-dimensional palette with the two-axis condition and a primitive retiler, the theorem chooses an early aperture and end-time margins. When the starting collar has the specified widths, it gives a positive direct stage with exactly two protected outlets and no emitted array atoms. The outlets' total charge equals the charge of the exact direct tail.
-- source:
--   Lean project Theorems/RectangleTilingsWallSelectedStartingStage.lean, lines 15–152. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and contact geometry (lines 194–204).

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
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_d3.hex_17.Def_RectangleTilingsWallCompiledLiteralCohorts
import Definitions.hex_f8.hex_59.Def_RectangleTilingsWallStartingStage
import Definitions.hex_b4.hex_25.Def_RectangleTilingsStartingCollarPieceWidths
import Definitions.hex_5d.hex_b5.Def_RectangleTilingsStartingColumnCollarGeometry
import Definitions.hex_8b.hex_93.Def_RectangleTilingsStartingCollarStage
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_6a.hex_5c.Def_RectangleTilingsLiteralCohortArrayStage
import Definitions.hex_93.hex_4d.Def_RectangleTilingsFixedWindowExportSelectors
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A positive direct starting patch from the collar widths selected in the grid. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

section
namespace ContinuousRectangleTilings.StartingColumnCollar
end ContinuousRectangleTilings.StartingColumnCollar
open ContinuousRectangleTilings
open ContinuousRectangleTilings.StartingColumnCollar

open ProjectedArray

theorem ContinuousRectangleTilings.StartingColumnCollar.exists_wallDirectStartingStage_from_selectedWidths_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (width : ℕ) (hWidth : 0 < width) (retile : PrimitiveWindowRetiler P M width) (guard : ℤ) (hGuard : 0 ≤ guard) :
    ∃ front rear aperture : ℕ, ∃ widthNeed : ℕ → Fin 3 → ℕ, 0 < front ∧ 0 < rear ∧ 0 < aperture ∧
      (∀ clear j, aperture ≤ widthNeed clear j) ∧
      (∀ clear (j : Fin 3), j ≠ 0 → widthNeed clear j = aperture) ∧
      ∀ (a : Site 3) (s : Fin 3 → Bool) (f L : Fin 3 → ℕ) (w u : Fin 2 → ℕ)
        (B : HalfOpenLatticeBox 3) (clear margin buffer : ℕ)
        (movie : Fin 4) (start cut : ℤ) (height scale : ℕ),
      let C : StartingColumnCollar := ⟨a, s, f, L, w, u⟩
      let widths (j : Fin 3) := (![u 0, w 0, w 1] : Fin 3 → ℕ) j
      C.original.carrier.IsNestedIn B → C.directBase ⊆ B.finsetCells → buffer ≤ margin → u 0 = u 1 →
      (∀ j, max aperture margin ≤ f j) →
      (∀ j, widthNeed clear j ≤ widths j ∧ (M : ℕ) ∣ widths j ∧ f j + widths j + margin ≤ L j) →
      start + (front : ℤ) ≤ cut → cut + (rear : ℤ) ≤ start + (height : ℤ) →
      ∃ X : LiteralCohortStageCertificate P M movie scale (width + M) 2 start cut height C.directBase C.directInput
          (Fin.elim0 : Fin 0 → Atom P),
        X.streams.count = 2 ∧
        (∀ t j, j ≠ X.streams.normal t → (width : ℤ) ≤ (X.streams.box t).upper j - (X.streams.box t).lower j) ∧
        (∀ t, ∃ k : Fin 2, X.streams.normal t = movie.succAbove (normal k) ∧
          (X.streams.box t).lower (X.streams.normal t) = (C.face k).lower (normal k) ∧
          (X.streams.box t).upper (X.streams.normal t) = (C.face k).upper (normal k) ∧
          B.lower (normal k) + (margin : ℤ) ≤ (X.streams.box t).lower (X.streams.normal t) ∧
          (X.streams.box t).upper (X.streams.normal t) + (margin : ℤ) ≤ B.upper (normal k)) ∧
        (∀ t, (X.streams.footprint t).SeparatedBy C.original.footprint clear) ∧
        (Pairwise fun t v => (X.streams.footprint t).SeparatedBy (X.streams.footprint v) guard) ∧
        finiteRegionCharge P X.ports =
          finiteRegionCharge P (literalTailRegion movie cut (start + (height : ℤ)) C.directBase) ∧
        (∀ t, if s 0 then (X.streams.footprint t).upper 0 + (clear : ℤ) ≤ C.original.footprint.lower 0
          else C.original.footprint.upper 0 + (clear : ℤ) ≤ (X.streams.footprint t).lower 0) ∧
        (∀ t, EventStreamProtection B movie (X.streams.box t) (X.streams.normal t) buffer guard) := by sorry

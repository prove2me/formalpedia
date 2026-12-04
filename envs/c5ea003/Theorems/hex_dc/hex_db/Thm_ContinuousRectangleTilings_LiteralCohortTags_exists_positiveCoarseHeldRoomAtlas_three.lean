-- Prove2me | Theorems.hex_dc.hex_db.Thm_ContinuousRectangleTilings_LiteralCohortTags_exists_positiveCoarseHeldRoomAtlas_three
-- name    : ContinuousRectangleTilings.LiteralCohortTags.exists_positiveCoarseHeldRoomAtlas_three
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:01:32.583546+00:00
-- url     : https://prove2.me/theorems/dcdb7b3a-31b4-5723-9d9e-ecafe6708c64
-- title:
--   Positive coarse atlas for the actual held array rooms
-- statement:
--   Prescribed separated phase-aligned rooms of allowed coarse widths form a positive stationary atlas around their actual held arrays. Each atlas box is the original room, and the positive projected excess is taken outside the exact footprint support.
-- source:
--   Lean project Theorems/RectangleTilingsPositiveCoarseHeldRoomAtlas.lean, lines 55–136. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Logic.Equiv.Fin.Basic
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
import Definitions.hex_eb.hex_c9.Def_RectangleTilingsStationaryArrayHold
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_44.hex_de.Def_RectangleTilingsPhysicalArrayUpdates
import Definitions.hex_b4.hex_7b.Def_RectangleTilingsLiteralArrayTracks
import Definitions.hex_9e.hex_be.Def_RectangleTilingsPositiveMovieSlices
import Definitions.hex_33.hex_3e.Def_RectangleTilingsOrdinaryHeldStationaryRegistry
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The independent cap and other held rooms may span several coarse mesh cells. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section

section
namespace ContinuousRectangleTilings.LiteralCohortTags
end ContinuousRectangleTilings.LiteralCohortTags
open ContinuousRectangleTilings
open ContinuousRectangleTilings.LiteralCohortTags

open ProjectedArray

theorem ContinuousRectangleTilings.LiteralCohortTags.exists_positiveCoarseHeldRoomAtlas_three {P : Finset (Box 4)} (hP : TwoAxisCondition P) (movie : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (_hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum : ℕ, 0 < minimum ∧
      ∀ scale : ℕ, minimum ≤ scale → ∀ bound : ℕ, ∃ gap depth : ℕ,
      ∀ {ι : Type} (B : HalfOpenLatticeBox 3) (phase : Site 3) (mesh fat actualGap widthBound : ℕ)
        (room : ι → HalfOpenLatticeBox 3) (array : ι → ArrayBoundary P movie scale)
        (long : ι → Fin 3),
      0 < mesh → fat ≤ mesh → (M : ℕ) ∣ mesh → gap ≤ actualGap → depth ≤ mesh →
      (∀ p, (array p).carriers.card ≤ bound) →
      (∀ p q, q ∈ (array p).carriers → ∀ j,
        (room p).lower j + (actualGap : ℤ) ≤ (arrayFootprint movie ((array p).atom q) scale).lower j ∧
        (arrayFootprint movie ((array p).atom q) scale).upper j + (actualGap : ℤ) ≤ (room p).upper j) →
      (∀ p, ((array p).carriers : Set (ArrayCarrier P)).Pairwise fun q r =>
        (arrayFootprint movie ((array p).atom q) scale).SeparatedBy
          (arrayFootprint movie ((array p).atom r) scale) (actualGap : ℤ)) →
      (∀ p j, (mesh : ℤ) ≤ (room p).upper j - (room p).lower j ∧ (room p).upper j - (room p).lower j ≤ (widthBound : ℤ)) →
      (∀ p j, (room p).lower j ≡ phase j [ZMOD (mesh : ℤ)] ∧ (room p).upper j ≡ phase j [ZMOD (mesh : ℤ)]) →
      (∀ p j, B.lower j + (max fat 1 : ℕ) ≤ (room p).lower j ∧
        (room p).upper j + (max fat 1 : ℕ) ≤ B.upper j) →
      (Pairwise fun p q => (room p).SeparatedBy (room q) 1) →
      ∃ R : OrdinaryStationaryAtlas (deleteAxisPalette P movie) B phase mesh fat (widthBound + 2)
        (fun p => (array p).footprintSupport) long, R.box = room := by sorry

-- Prove2me | Theorems.hex_e2.hex_fb.Thm_ContinuousRectangleTilings_ProjectedArray_exists_outsideArrayTrackPlacement_with_fixed_ends
-- name    : ContinuousRectangleTilings.ProjectedArray.exists_outsideArrayTrackPlacement_with_fixed_ends
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T12:03:05.717192+00:00
-- url     : https://prove2.me/theorems/e2fb6382-de3a-5de5-9828-55606f5e7e02
-- title:
--   Array track placement with fixed outside endpoints
-- statement:
--   Place the array tracks in the specified room while leaving the input and output atoms at their actual positions. The resulting atoms keep their tiles, heights and footprint charges, have the stated room fit and separation, and recover both exact boundary inventories.
-- source:
--   Lean project Theorems/RectangleTilingsOutsideArrayEndpoints.lean, lines 190–290. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_a5.hex_35.Def_RectangleTilingsParallelArrayTracks
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_60.hex_5d.Def_RectangleTilingsArrayGeometry
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Fixed outside carriers and their exact residue inventories. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

section
namespace ContinuousRectangleTilings.ProjectedArray
end ContinuousRectangleTilings.ProjectedArray
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ProjectedArray

open scoped Classical

variable {P : Finset (Box 4)}



namespace ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

variable {movie : Fin 4} {scale : ℕ}













end ContinuousRectangleTilings.ProjectedArray.ArrayBoundary

namespace ContinuousRectangleTilings.ProjectedArray.ArrayTrack





















end ContinuousRectangleTilings.ProjectedArray.ArrayTrack

theorem ContinuousRectangleTilings.ProjectedArray.exists_outsideArrayTrackPlacement_with_fixed_ends {movie : Fin 4} {scale : ℕ}
    (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (n gap width : ℕ) (ha : Nat.ModEq (M : ℕ) scale 1)
    (room : HalfOpenLatticeBox 3) (t : Fin n → ArrayTrack P)
    (A B : ArrayBoundary P movie scale)
    (hInput : ArrayTrack.inputInventory ((Finset.univ : Finset (Fin n)).val.map t) = A.residueInventory M)
    (hOutput : ArrayTrack.outputInventory ((Finset.univ : Finset (Fin n)).val.map t) M movie = B.residueInventory M)
    (hHeight : ∀ j, (t j).source.height < (M : ℕ))
    (hInputSlots : A.InputRoomSlots M room width gap) (hOutputSlots : B.OutputRoomSlots M room width gap)
    (hInputSep : (A.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (A.atom p) scale).SeparatedBy (arrayFootprint movie (A.atom q) scale) (gap : ℤ))
    (hOutputSep : (B.carriers : Set (ArrayCarrier P)).Pairwise fun p q =>
      (arrayFootprint movie (B.atom p) scale).SeparatedBy (arrayFootprint movie (B.atom q) scale) (gap : ℤ))
    (hWide : footprintPackingWidth (M : ℕ) scale gap n ≤ width)
    (hDepth : (footprintPackingWidth (M : ℕ) scale gap n : ℤ) ≤ room.upper 2 - room.lower 2)
    (hRows : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ room.upper 0 - room.lower 0)
    (hCols : (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ) ≤ room.upper 1 - room.lower 1) :
    ∃ placed : Fin n → Atom P,
      (∀ j, (t j).kind = .input ∨ (t j).kind = .output → placed j = (t j).source) ∧
      (∀ j, (placed j).tile = (t j).source.tile ∧ (placed j).height = (t j).source.height ∧
        (t j).source.height < (M : ℕ) ∧ footprintCharge M movie (placed j) = footprintCharge M movie (t j).source) ∧
      (∀ j, ArrayTrack.RoomFits M movie scale room width gap (t j) (placed j)) ∧
      Pairwise (fun j k => (arrayFootprint movie (placed j) scale).SeparatedBy
        (arrayFootprint movie (placed k) scale) (gap : ℤ)) ∧
      ((Finset.univ.filter fun j => (t j).kind = .input).image fun j => (placed j).carrier) = A.carriers ∧
      ((Finset.univ.filter fun j => (t j).kind = .output).image fun j => (placed j).carrier) = B.carriers := by sorry

-- Prove2me | Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
-- name    : RectangleTilingsSparsePaletteSeparation
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:00:24.841767+00:00
-- url     : https://prove2.me/theorems/70805d96-4b8c-5be4-9ac9-dcab20773779
-- title:
--   RectangleTilingsSparsePaletteSeparation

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
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Positive pair clearance from sparse private palette indices

Use physical slot `3*color+1`. A halo of width G fits in the corresponding
three-slot block when G does not exceed one pitch. Actual global palette
separation of the halos gives the literal SeparatedBy G condition required
by the directional filler, including exchanged face/run directions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def paletteHalo {d : ℕ} (B : HalfOpenLatticeBox d) (guard : ℕ) : HalfOpenLatticeBox d :=
  ⟨fun i => B.lower i - (guard : ℤ), fun i => B.upper i + (guard : ℤ)⟩

theorem InProtectedLane.sparse_halo {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {pitch clearance color guard : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center (pitch : ℤ) (clearance : ℤ) (3 * color + 1) side i)
    (hguard : guard ≤ pitch) :
    InProtectedLane (paletteHalo B guard) center ((3 * pitch : ℕ) : ℤ) (clearance : ℤ) color side i := by
  have hg : (guard : ℤ) ≤ pitch := by exact_mod_cast hguard
  rcases h with ⟨hl, hu⟩
  cases side <;>
    simp only [InProtectedLane, protectedLaneLower, Bool.false_eq_true, if_false, if_true,
      paletteHalo, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hl hu ⊢
  all_goals constructor <;> nlinarith

def CoreRodPalette.sparse_halo {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent pitch clearance color guard : ℕ} {kind : CoreRodPaletteKind}
    (T : CoreRodPalette B center (extent : ℤ) (pitch : ℤ) (clearance : ℤ) (3 * color + 1) kind)
    (hguard : guard ≤ pitch) :
    CoreRodPalette (paletteHalo B guard) center ((extent + guard : ℕ) : ℤ)
      ((3 * pitch : ℕ) : ℤ) (clearance : ℤ) color kind := by
  cases kind with
  | core cuts =>
    refine ⟨T.side, ?_, fun i hi => (T.free_lane i hi).sparse_halo hguard⟩
    intro i hi
    have h := T.cut_tube i hi
    simp only [paletteHalo, Nat.cast_add]
    exact ⟨by omega, by omega⟩
  | rod face run =>
    refine ⟨T.side, ?_, fun i hf hr => (T.free_lane i hf hr).sparse_halo hguard⟩
    have h := T.face_tube
    simp only [paletteHalo, Nat.cast_add]
    exact ⟨by omega, by omega⟩











end ContinuousRectangleTilings



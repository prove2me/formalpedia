-- Prove2me | Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
-- name    : RectangleTilingsLaneSeparation
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:29.964094+00:00
-- url     : https://prove2.me/theorems/e3e112b6-ac20-59b7-a09d-7e6b79eeb96b
-- title:
--   RectangleTilingsLaneSeparation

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
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Separating compact carriers and long face rods

A core uses at most three cut coordinates. A face rod has one cut
coordinate, one long direction, and two private lane coordinates.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace HalfOpenLatticeBox

/-- The two coordinate intervals do not overlap. -/
def SeparatedOnAxis {d : ℕ} (B C : HalfOpenLatticeBox d) (i : Fin d) : Prop :=
  B.upper i ≤ C.lower i ∨ C.upper i ≤ B.lower i

theorem SeparatedOnAxis.disjoint {d : ℕ} {B C : HalfOpenLatticeBox d} {i : Fin d}
    (h : B.SeparatedOnAxis C i) : Disjoint B.cells C.cells := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  have hB := hu i
  have hC := hv i
  rcases h with h | h <;> omega



end HalfOpenLatticeBox













/-- Start an interval in its private slot with the required residue. -/
def residueLaneStart (M : ℕ) (origin pitch residue : ℤ) (slot : ℕ) : ℤ :=
  residue + roundUpMultiple M (origin + (slot : ℤ) * pitch - residue)

theorem residueLaneStart_spec (M : ℕ) (hM : 0 < M) (origin pitch residue : ℤ) (slot : ℕ) :
    let lo := origin + (slot : ℤ) * pitch
    lo ≤ residueLaneStart M origin pitch residue slot ∧
      residueLaneStart M origin pitch residue slot < lo + (M : ℤ) ∧
      Int.ModEq (M : ℤ) (residueLaneStart M origin pitch residue slot) residue := by
  have ⟨hd, hlo, hhi⟩ := roundUpMultiple_spec hM (origin + (slot : ℤ) * pitch - residue)
  dsimp [residueLaneStart]
  refine ⟨by omega, by omega, Int.modEq_iff_dvd.mpr ?_⟩
  have he : residue - (residue + roundUpMultiple M (origin + (slot : ℤ) * pitch - residue)) =
      -roundUpMultiple M (origin + (slot : ℤ) * pitch - residue) := by abel
  rw [he]
  exact dvd_neg.mpr hd





end ContinuousRectangleTilings



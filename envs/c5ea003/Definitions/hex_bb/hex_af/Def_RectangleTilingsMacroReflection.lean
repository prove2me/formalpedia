-- Prove2me | Definitions.hex_bb.hex_af.Def_RectangleTilingsMacroReflection
-- name    : RectangleTilingsMacroReflection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:58:34.660326+00:00
-- url     : https://prove2.me/theorems/bbaf2b86-490f-54f1-aa7a-4beb7fbc1515
-- title:
--   RectangleTilingsMacroReflection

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
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Reflection reverses the exact macro-grid indices on one axis. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.TypedParticle





def reflectedMacroAnchor (p : Site 2) (a : ℕ) (sizes : Box 2) (axis : Fin 2) (c : ℤ) : Site 2 :=
  Function.update p axis (c - p axis - ((a * (sizes axis : ℕ) : ℕ) : ℤ))

def reflectedMacroOffset {sizes : Box 2} (axis : Fin 2) (o : Offset sizes) : Offset sizes :=
  Function.update o axis (Fin.rev (o axis))

theorem reflectedMacroOffset_involutive (sizes : Box 2) (axis : Fin 2) :
    Function.Involutive (reflectedMacroOffset (sizes := sizes) axis) := by
  intro x
  funext i
  by_cases h : i = axis
  · subst i
    simp [reflectedMacroOffset]
  · simp [reflectedMacroOffset, Function.update_of_ne h]

theorem macroGridBox_reflect (p : Site 2) (a : ℕ) (sizes : Box 2) (axis : Fin 2) (c : ℤ) :
    (macroGridBox p a sizes).reflect axis c = macroGridBox (reflectedMacroAnchor p a sizes axis c) a sizes := by
  apply HalfOpenLatticeBox.ext <;> funext i <;>
    by_cases hi : i = axis
  · subst i
    simp [macroGridBox, runGeometryBox, HalfOpenLatticeBox.reflect, reflectedMacroAnchor]
    ring
  · simp [macroGridBox, runGeometryBox, HalfOpenLatticeBox.reflect, reflectedMacroAnchor, Function.update_of_ne hi]
  · subst i
    simp [macroGridBox, runGeometryBox, HalfOpenLatticeBox.reflect, reflectedMacroAnchor]
  · simp [macroGridBox, runGeometryBox, HalfOpenLatticeBox.reflect, reflectedMacroAnchor, Function.update_of_ne hi]

private theorem reflected_index_cast {N : ℕ} (i : Fin N) :
    ((Fin.rev i).val : ℤ) = (N : ℤ) - 1 - (i.val : ℤ) := by
  rw [Fin.val_rev, Nat.cast_sub (show i.val + 1 ≤ N from i.isLt), Nat.cast_add, Nat.cast_one]
  ring

theorem macroCellBox_reflect (p : Site 2) (a : ℕ) (sizes : Box 2) (axis : Fin 2) (c : ℤ)
    (o : Offset sizes) :
    (macroCellBox p a o).reflect axis c =
      macroCellBox (reflectedMacroAnchor p a sizes axis c) a (reflectedMacroOffset axis o) := by
  apply HalfOpenLatticeBox.ext <;> funext i <;>
    by_cases hi : i = axis
  · subst i
    simp only [macroCellBox, runGeometryBox, HalfOpenLatticeBox.reflect, macroCellAnchor,
      reflectedMacroAnchor, reflectedMacroOffset, Function.update_self, Nat.cast_mul, reflected_index_cast]
    ring
  · simp [macroCellBox, runGeometryBox, HalfOpenLatticeBox.reflect, macroCellAnchor,
      reflectedMacroAnchor, reflectedMacroOffset, Function.update_of_ne hi]
  · subst i
    simp only [macroCellBox, runGeometryBox, HalfOpenLatticeBox.reflect, macroCellAnchor,
      reflectedMacroAnchor, reflectedMacroOffset, Function.update_self, Nat.cast_mul, reflected_index_cast]
    ring
  · simp [macroCellBox, runGeometryBox, HalfOpenLatticeBox.reflect, macroCellAnchor,
      reflectedMacroAnchor, reflectedMacroOffset, Function.update_of_ne hi]

end ContinuousRectangleTilings.TypedParticle



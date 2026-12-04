-- Prove2me | Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity
-- name    : RectangleTilingsActualPaletteCapacity
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:52:59.538482+00:00
-- url     : https://prove2.me/theorems/6a3cf307-3db0-566b-81ab-69a719a744fd
-- title:
--   RectangleTilingsActualPaletteCapacity

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Protected palette capacity from actual atomic strata

The finite number of private slots is chosen first. A regulated gap larger
than their total width supplies every free-coordinate room inequality.
Fatness of the original compact endpoints supplies the old boundary padding.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem private_slots_fit_interval (lo hi : ℤ) (gap slots pitch clearance : ℕ)
    (hwidth : (gap : ℤ) < hi - lo) (hbudget : 2 * clearance + slots * pitch ≤ gap)
    (slot : Fin slots) :
    lo + (clearance : ℤ) ≤ lo + (clearance : ℤ) + (slot.val : ℤ) * (pitch : ℤ) ∧
      lo + (clearance : ℤ) + ((slot.val : ℤ) + 1) * (pitch : ℤ) + (clearance : ℤ) ≤ hi := by
  have hs : (slot.val : ℤ) + 1 ≤ (slots : ℤ) := by have h := slot.isLt; omega
  have hp : 0 ≤ (pitch : ℤ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right hs hp
  have hl : 0 ≤ (slot.val : ℤ) * (pitch : ℤ) := mul_nonneg (Nat.cast_nonneg _) hp
  have hb : 2 * (clearance : ℤ) + (slots : ℤ) * (pitch : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hbudget
  exact ⟨by omega, by omega⟩





def actualCorePaletteBase {nearFactor gap : ℕ} {F : RegulatedFaceFamily 4 nearFactor gap}
    {x : FreeBinaryShift 4} {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts) (junction : Site 4) : Site 4 :=
  fun i => if i ∈ cuts then junction i else S.box.lower i





end ContinuousRectangleTilings



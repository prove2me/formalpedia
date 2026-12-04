-- Prove2me | Theorems.hex_b6.hex_5c.Thm_ContinuousRectangleTilings_exists_capRoomStretch
-- name    : ContinuousRectangleTilings.exists_capRoomStretch
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:51:44.298818+00:00
-- url     : https://prove2.me/theorems/b65c8e25-1cc2-53dd-b6e4-8eef2c6f19b8
-- title:
--   Redistributing room inside a periodic stretch
-- statement:
--   Modify a strictly increasing integer map inside two chosen cuts, retaining the map outside and its residue at every integer. Prescribed nonnegative period-divisible jumps fit if their sum is at most the excess length between the chosen cuts. Interior interval lengths increase by exactly their included jumps.
-- source:
--   Lean project Theorems/RectangleTilingsCapRoomStretch.lean, lines 50–119. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_53.hex_2f.Def_RectangleTilingsCapRoomStretch

/-! Put the excess width of a room into a finite set of periodic interior jumps. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators

theorem ContinuousRectangleTilings.exists_capRoomStretch {ι : Type} (I : Finset ι) (cut jump : ι → ℤ)
    (M : ℕ+) (f : ℤ → ℤ) (hf : StrictMono f) (hM : ∀ u, f u ≡ u [ZMOD (M : ℤ)])
    (low high : ℤ) (hRoom : low < high)
    (hJump : ∀ p ∈ I, low ≤ cut p ∧ cut p < high ∧ 0 ≤ jump p ∧ (M : ℤ) ∣ jump p)
    (hTotal : ∑ p ∈ I, jump p ≤ f high - f low - (high - low)) :
    ∃ g : ℤ → ℤ, StrictMono g ∧ (∀ u, g u ≡ u [ZMOD (M : ℤ)]) ∧
      (∀ u, u ≤ low ∨ high ≤ u → g u = f u) ∧
      (∀ u v, low ≤ u → u ≤ v → v < high →
        g v - g u = (v - u) + ∑ p ∈ I, if u ≤ cut p ∧ cut p < v then jump p else 0) := by sorry

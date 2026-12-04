-- Prove2me | Theorems.hex_7c.hex_4c.Thm_ContinuousRectangleTilings_exists_phaseTransportWindow
-- name    : ContinuousRectangleTilings.exists_phaseTransportWindow
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:54:32.880669+00:00
-- url     : https://prove2.me/theorems/7c4c49f6-ebed-5a39-93a8-870cf04afa58
-- title:
--   Maximal padded interval for a residue phase
-- statement:
--   Choose a nonempty central interval of whole period blocks at a specified residue. Each endpoint already on that residue is retained. Otherwise the corresponding end cap has width at least the padding and less than that padding plus one period.
-- source:
--   Lean project Theorems/RectangleTilingsPhaseTransportWindow.lean, lines 10–81. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation

/-! Literal normal intervals for terminal processor phases. -/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_phaseTransportWindow (M : ℕ+) (pad : ℕ) (phase a b : ℤ)
    (hSize : 2 * ((pad : ℤ) + (M : ℤ)) < b - a) :
    ∃ lo hi : ℤ, ∃ blocks : ℕ,
      a ≤ lo ∧ hi ≤ b ∧ 0 < blocks ∧ hi = lo + ((blocks * (M : ℕ) : ℕ) : ℤ) ∧
      lo ≡ phase [ZMOD (M : ℤ)] ∧ hi ≡ phase [ZMOD (M : ℤ)] ∧
      (if a ≡ phase [ZMOD (M : ℤ)] then lo = a else (pad : ℤ) ≤ lo - a) ∧
      (if b ≡ phase [ZMOD (M : ℤ)] then hi = b else (pad : ℤ) ≤ b - hi) ∧
      lo - a < (pad : ℤ) + (M : ℤ) ∧ b - hi < (pad : ℤ) + (M : ℤ) ∧
      ∀ start finish : ℤ,
        start ≡ phase [ZMOD (M : ℤ)] → finish ≡ phase [ZMOD (M : ℤ)] →
        (start = a ∨ (pad : ℤ) + (M : ℤ) ≤ start - a) →
        (finish = b ∨ (pad : ℤ) + (M : ℤ) ≤ b - finish) →
        lo ≤ start ∧ finish ≤ hi := by sorry

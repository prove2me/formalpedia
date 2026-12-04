-- Prove2me | Definitions.hex_ca.hex_ef.Def_RectangleTilingsTwoScaleCutCompression
-- name    : RectangleTilingsTwoScaleCutCompression
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:44:58.879393+00:00
-- url     : https://prove2.me/theorems/caef77ad-4472-5480-95b4-ddaf7d28605f
-- title:
--   RectangleTilingsTwoScaleCutCompression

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
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression

/-! Compress fixed cuts in two scales. Large original gaps keep a
separate compact spacer and stretch on both sides of the spacer. -/

set_option autoImplicit false
set_option maxHeartbeats 6900000
noncomputable section

namespace ContinuousRectangleTilings

def AdjacentLatticeCuts (S : Finset ℤ) (a b : ℤ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ z ∈ S, z ≤ a ∨ b ≤ z

structure TwoScaleCutCompression (S : Finset ℤ) (M : ℕ+) (small large threshold shoulder : ℕ) where
  compressed : ℤ → ℤ
  stretch : ℤ → ℤ
  mono : StrictMono stretch
  phase : ∀ u, stretch u ≡ u [ZMOD (M : ℤ)]
  recovers : ∀ u ∈ S, stretch (compressed u) = u
  bounded : ∀ u ∈ S, 0 ≤ compressed u ∧ compressed u ≤ (M : ℤ) + S.card * (large + (M : ℤ))
  distances : ∀ u ∈ S, ∀ v ∈ S, u ≤ v →
    min (small : ℤ) (v - u) ≤ compressed v - compressed u ∧ compressed v - compressed u ≤ v - u
  upperTail : ∀ a ∈ S, (∀ b ∈ S, b ≤ a) → ∀ u ≥ compressed a, stretch u = u + a - compressed a
  small_gap : ∀ a b, AdjacentLatticeCuts S a b → b - a ≤ (threshold : ℤ) →
    compressed b - compressed a ≤ (small : ℤ) + M
  large_gap : ∀ a b, AdjacentLatticeCuts S a b → (threshold : ℤ) < b - a →
    (large : ℤ) ≤ compressed b - compressed a ∧
    (∀ u, compressed a < u → u ≤ compressed b → a + (u - compressed a) + (shoulder : ℤ) ≤ stretch u) ∧
    (∀ u, compressed a ≤ u → u < compressed b → stretch u + (compressed b - u) + (shoulder : ℤ) ≤ b)





end ContinuousRectangleTilings



-- Prove2me | Theorems.hex_71.hex_16.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_positive_run_face_packet
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_positive_run_face_packet
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:52:38.054764+00:00
-- url     : https://prove2.me/theorems/71167a61-f0f3-5a9f-9f61-8702141bbda6
-- title:
--   Realising a projected face charge by positive four-dimensional runs
-- statement:
--   Fix a movie axis in dimension four, a common tile period $M$, a positive scale congruent to one modulo $M$, and a projected face weight $c$. For any prescribed lane gap and run interval of length divisible by $M$, there is a finite family of disjoint tileable boxes crossing the designated face. Their long intervals are exact, and their two face-half charges are the image of $c$ and its negative.
-- source:
--   Lean project Theorems/RectangleTilingsRunFacePackets.lean, lines 35–132.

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_83.hex_fa.Def_RectangleTilingsPositiveFaceCharges
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Positive face packets on literal four-dimensional runs

The projected packet has a fixed count before the normal run length or
its lane positions are chosen. Its original-grid carriers lift through the
literal interval, preserving each face-half charge.
-/

set_option autoImplicit false

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_positive_run_face_packet {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (axes : Fin 3 ≃ Fin 3)
    (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i)) :
    ∃ m : ℕ, ∀ (origin : Site 3) (gap : ℕ) (start : ℤ) (L : ℕ) (hML : M ∣ L),
      ∃ (tile : Fin m → ↥P) (B : Fin m → HalfOpenLatticeBox 4),
        let extent : ℤ := ((a * M : ℕ) : ℤ)
        let pitch : ℤ := extent + (M : ℤ) + (gap : ℤ)
        let U := (Finset.univ : Finset (Fin m)).biUnion (fun k => (B k).finsetCells)
        let Φ := projectedRunChargeMap P i M (fun R hR => hM R hR i) start L hML
        (Pairwise fun k l => Disjoint (B k).cells (B l).cells) ∧
        (∀ k, (B k).lower i = start ∧ (B k).upper i = start + (L : ℤ)) ∧
        (∀ k j, ((tile k).val j : ℤ) ∣ (B k).upper j - (B k).lower j) ∧
        (∀ k j, (a : ℤ) ≤ (B k).upper (i.succAbove j) - (B k).lower (i.succAbove j)) ∧
        (∀ k, -extent ≤ (B k).lower (i.succAbove (axes 0)) ∧
          (B k).lower (i.succAbove (axes 0)) ≤ -(a : ℤ) ∧
          (a : ℤ) ≤ (B k).upper (i.succAbove (axes 0)) ∧
          (B k).upper (i.succAbove (axes 0)) ≤ extent) ∧
        (∀ k j, j ≠ axes 0 →
          origin j + (k.val : ℤ) * pitch ≤ (B k).lower (i.succAbove j) ∧
          (B k).upper (i.succAbove j) + (gap : ℤ) ≤ origin j + ((k.val : ℤ) + 1) * pitch) ∧
        FiniteRegionTiling P U ∧
        faceSideCharge P (i.succAbove (axes 0)) false U = Φ c ∧
        faceSideCharge P (i.succAbove (axes 0)) true U = -(Φ c) := by sorry

-- Prove2me | Theorems.hex_24.hex_e7.Thm_ContinuousRectangleTilings_exists_signedFullCutCompactReduction
-- name    : ContinuousRectangleTilings.exists_signedFullCutCompactReduction
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:26:11.429483+00:00
-- url     : https://prove2.me/theorems/24e70635-9aa3-5eb1-acef-ca02b4988cab
-- title:
--   Representing either sign of a four-cut carrier by positive boxes
-- statement:
--   For a four-dimensional palette satisfying both arithmetic conditions, a sufficiently deep carrier crossing all four coordinate cuts admits a bounded family of positive palette-divisible carriers for either sign of its orthant-charge vector. Each returned carrier misses at least one cut and lies within the specified enlargement bound.
-- source:
--   Lean project Theorems/RectangleTilingsCompactPacketReduction.lean, lines 908–1032. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face fragments and simultaneous placement (lines 169–192).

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
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Exact compact-packet reduction

A compact carrier may be enlarged on a missed cut's own side. The
guard keeps exact orthant charges, including at literal boundary contact.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators











namespace ContinuousRectangleTilings.HalfOpenLatticeBox











end ContinuousRectangleTilings.HalfOpenLatticeBox

theorem ContinuousRectangleTilings.exists_signedFullCutCompactReduction {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), 0 < depth ∧ 0 < collar ∧
      ∀ (C : HalfOpenLatticeBox 4) (R : ↥P) (positive : Bool),
      (∀ i, depth ≤ -C.lower i ∧ depth ≤ C.upper i) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (I : Type) (S : Finset I) (B : I → HalfOpenLatticeBox 4) (tile : I → ↥P),
        S.card ≤ bound ∧
        (∀ D ∈ S, IsFatCompactGrid a (tile D) (B D) ∧ (∃ j, ¬ (B D).CrossesZero j) ∧
          ∀ i, C.lower i - collar < (B D).lower i ∧ (B D).upper i < C.upper i + collar) ∧
        ∀ σ, (∑ D ∈ S, orthantFragmentCharge P (B D).finsetCells σ) =
          if positive then orthantFragmentCharge P C.finsetCells σ
          else -orthantFragmentCharge P C.finsetCells σ := by sorry

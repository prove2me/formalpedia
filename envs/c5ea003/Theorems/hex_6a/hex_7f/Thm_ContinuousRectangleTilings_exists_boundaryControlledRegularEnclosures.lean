-- Prove2me | Theorems.hex_6a.hex_7f.Thm_ContinuousRectangleTilings_exists_boundaryControlledRegularEnclosures
-- name    : ContinuousRectangleTilings.exists_boundaryControlledRegularEnclosures
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T03:54:29.271503+00:00
-- url     : https://prove2.me/theorems/6a7fe88c-a4ba-5e25-98b8-3aa035ec8b46
-- title:
--   Regular-grid enclosures with controlled wall growth
-- statement:
--   Enclose each nested box in a regular-grid box. A face in contact with an ambient wall stays fixed, and any other face moves outward by between one and three grid widths. The enclosure does not require an upper size bound on the inner box.
-- source:
--   Lean project Theorems/RectangleTilingsControlledRegularEnclosures.lean, lines 10–83. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Regular enclosures with explicit expansion, for unbounded rods. -/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_boundaryControlledRegularEnclosures {d C : ℕ} {ι : Type*} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (I : Finset ι) (R : ι → HalfOpenLatticeBox d)
    (hB : ∀ j, (C : ℤ) ≤ B.upper j - B.lower j)
    (hR : ∀ r ∈ I, (R r).IsNestedIn B)
    (hLower : ∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ (C : ℤ) ≤ (R r).lower j - B.lower j)
    (hUpper : ∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ (C : ℤ) ≤ B.upper j - (R r).upper j) :
    ∃ lo hi : ι → Fin d → ℕ,
      (∀ r j, lo r j ≤ regularBoxWidth B j / C) ∧
      (∀ r j, hi r j ≤ regularBoxWidth B j / C) ∧
      let E := fun r => regularBoxEnclosure B C (lo r) (hi r)
      (∀ r ∈ I, (R r).IsNestedIn (E r)) ∧
      (∀ r ∈ I, ∀ j,
        ((R r).lower j - (E r).lower j = 0 ∨ (C : ℤ) ≤ (R r).lower j - (E r).lower j) ∧
          (R r).lower j - (E r).lower j ≤ 3 * (C : ℤ)) ∧
      (∀ r ∈ I, ∀ j,
        ((E r).upper j - (R r).upper j = 0 ∨ (C : ℤ) ≤ (E r).upper j - (R r).upper j) ∧
          (E r).upper j - (R r).upper j ≤ 3 * (C : ℤ)) ∧
      (∀ r ∈ I, ∀ j, (R r).lower j = B.lower j ∨ (C : ℤ) ≤ (R r).lower j - (E r).lower j) ∧
      (∀ r ∈ I, ∀ j, (R r).upper j = B.upper j ∨ (C : ℤ) ≤ (E r).upper j - (R r).upper j) := by sorry

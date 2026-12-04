-- Prove2me | Definitions.hex_c5.hex_06.Def_RectangleTilingsTaggedMacroCurrent
-- name    : RectangleTilingsTaggedMacroCurrent
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:58:03.752519+00:00
-- url     : https://prove2.me/theorems/c506e9fe-c4e4-5951-8518-a74820f94f9a
-- title:
--   RectangleTilingsTaggedMacroCurrent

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
import Definitions.hex_d3.hex_fd.Def_RectangleTilingsActualSelectedCorePadding
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7e.hex_5b.Def_RectangleTilingsMacroWeights

/-!
# Literal all-phase macrocurrent with signed coefficient-copy tags

An integer macro coefficient is represented by finitely many distinct
outer tags, each of sign +1 or -1. These tags remain distinct even when
their physical macrobox and their natural request descriptor coincide.
The exact merged phase intersections, with every literal cell charge,
sum to the original owner charge.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def integerCopySign (z : ℤ) : ℤ := if z < 0 then -1 else 1





/-- Original palette type, independent a/b side variant, and one signed
copy of its fixed integer coefficient. -/
abbrev MacroCoefficientCopy {d : ℕ} (palette : Finset (Box d)) (c : Box d → ℤ) :=
  Σ index : ↥palette × MacroVariant d, Fin (c index.1.val * macroVariantWeight index.2).natAbs

def MacroCoefficientCopy.box {d : ℕ} {palette : Finset (Box d)} {c : Box d → ℤ}
    (tag : MacroCoefficientCopy palette c) (a b : ℕ+) : Box d :=
  expandedBox a b tag.1.1.val tag.1.2

def MacroCoefficientCopy.coefficient {d : ℕ} {palette : Finset (Box d)} {c : Box d → ℤ}
    (tag : MacroCoefficientCopy palette c) : ℤ := c tag.1.1.val * macroVariantWeight tag.1.2

def MacroCoefficientCopy.sign {d : ℕ} {palette : Finset (Box d)} {c : Box d → ℤ}
    (tag : MacroCoefficientCopy palette c) : ℤ := integerCopySign tag.coefficient















end ContinuousRectangleTilings



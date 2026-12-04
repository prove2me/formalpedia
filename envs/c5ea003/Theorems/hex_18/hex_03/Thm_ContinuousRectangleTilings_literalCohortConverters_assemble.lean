-- Prove2me | Theorems.hex_18.hex_03.Thm_ContinuousRectangleTilings_literalCohortConverters_assemble
-- name    : ContinuousRectangleTilings.literalCohortConverters_assemble
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:36:23.858656+00:00
-- url     : https://prove2.me/theorems/180300ff-7b8c-5932-8c53-d7649a4f2b7f
-- title:
--   Assembling cohort converters with distinct cuts
-- statement:
--   Suppose each cohort arena is disjoint in the projected base and has a positive converter on the same transport interval. A tiled projected exterior and the stated period divisibility then yield a finite tiling of the whole slab outside the exact cohort input prefixes, output tails and exports.
-- source:
--   Lean project Theorems/RectangleTilingsDisjointCohortConversion.lean, lines 29–111. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Definitions.hex_57.hex_24.Def_RectangleTilingsCohortCapPattern
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_88.hex_2c.Def_RectangleTilingsLiteralCohortConverter
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Disjoint literal cohorts share one common transport interval. -/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.literalCohortConverters_assemble {P : Finset (Box 4)} {ι : Type*}
    (i : Fin 4) (start : ℤ) (height : ℕ) (S : Finset ι) (base : Finset (Site 3))
    (arena input output : ι → Finset (Site 3)) (cut : ι → ℤ) (exports : ι → Finset (Site 4))
    (hArena : ∀ t ∈ S, arena t ⊆ base)
    (hApart : (S : Set ι).PairwiseDisjoint arena)
    (hInput : ∀ t ∈ S, input t ⊆ arena t) (hOutput : ∀ t ∈ S, output t ⊆ arena t)
    (hCut : ∀ t ∈ S, start ≤ cut t ∧ cut t ≤ start + (height : ℤ))
    (hExports : ∀ t ∈ S, exports t ⊆ extrudedRegion i start height (arena t))
    (hRepeat : ∀ R ∈ P, (R i : ℕ) ∣ height)
    (hExterior : FiniteRegionTiling (deleteAxisPalette P i) (base \ S.biUnion arena)) :
    let omitted (t : ι) := (literalPrefixRegion i start (cut t) (input t) ∪
        literalTailRegion i (cut t) (start + (height : ℤ)) (output t)) ∪ exports t
    (∀ t ∈ S, FiniteRegionTiling P (extrudedRegion i start height (arena t) \ omitted t)) →
      FiniteRegionTiling P (extrudedRegion i start height base \ S.biUnion omitted) := by sorry

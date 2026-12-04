-- Prove2me | Theorems.hex_36.hex_db.Thm_ContinuousRectangleTilings_exists_inwardNativeGuard
-- name    : ContinuousRectangleTilings.exists_inwardNativeGuard
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T08:16:47.351039+00:00
-- url     : https://prove2.me/theorems/36dba373-35a7-5e8f-a8d4-445fe32bb3e7
-- title:
--   Choosing an inward native guard with assigned travel
-- statement:
--   For a physical footprint with prescribed reach and enough room, the theorem chooses an inward orientation and a nested guard. Its far coordinate reaches the requested budget in each axis. The near extent is either the exact ambient contact or the assigned near collar, and growth stays within the stated radius.
-- source:
--   Lean project Theorems/RectangleTilingsInwardNativeGuards.lean, lines 10–82. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face routing and clearance geometry (lines 189–204).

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_cc.hex_d6.Def_RectangleTilingsOpenCornerExitExterior
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose actual bounded guard neighborhoods with literal ambient contact. -/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.exists_inwardNativeGuard (ambient F : HalfOpenLatticeBox 3)
    (f reach : Fin 3 → ℕ) (near radius : ℕ)
    (hNested : F.IsNestedIn ambient) (hSize : ∀ j, F.upper j - F.lower j = (f j : ℤ))
    (hReach : ∀ j, f j < reach j) (hRadius : ∀ j, reach j ≤ radius) (hNearRadius : near ≤ radius)
    (hWidth : ∀ j, 2 * (reach j : ℤ) - (f j : ℤ) ≤ ambient.upper j - ambient.lower j)
    (hGap : ∀ j,
      (F.lower j = ambient.lower j ∨ (near : ℤ) ≤ F.lower j - ambient.lower j) ∧
      (F.upper j = ambient.upper j ∨ (near : ℤ) ≤ ambient.upper j - F.upper j)) :
    ∃ (s : Fin 3 → Bool) (G : HalfOpenLatticeBox 3),
      let a := openCornerAnchor F s
      F.IsNestedIn G ∧ G.IsNestedIn ambient ∧
      (∀ j, openCornerAmbientLo a s G j = 0 ∨ openCornerAmbientLo a s G j = -(near : ℤ)) ∧
      (∀ j, openCornerAmbientHi a s G j = (reach j : ℤ)) ∧
      (∀ j, F.lower j - (radius : ℤ) ≤ G.lower j ∧ G.upper j ≤ F.upper j + (radius : ℤ)) := by sorry

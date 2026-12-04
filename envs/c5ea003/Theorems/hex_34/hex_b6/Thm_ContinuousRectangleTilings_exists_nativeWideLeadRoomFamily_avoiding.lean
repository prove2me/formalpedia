-- Prove2me | Theorems.hex_34.hex_b6.Thm_ContinuousRectangleTilings_exists_nativeWideLeadRoomFamily_avoiding
-- name    : ContinuousRectangleTilings.exists_nativeWideLeadRoomFamily_avoiding
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T09:08:56.837601+00:00
-- url     : https://prove2.me/theorems/34b69d8e-7de5-5df2-b7a9-2530b24bde61
-- title:
--   Choosing distinct normal coordinates for actual native lead rooms
-- statement:
--   Given fixed transverse labels and adequate ray room inside each native guard, the theorem assigns distinct normal labels outside the forbidden set. Each selected grid room and its whole lead stay inside its prescribed guard, and each lead meets the stated minimum length.
-- source:
--   Lean project Theorems/RectangleTilingsNativeLeadRoomFamily.lean, lines 12–95. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face routing and clearance geometry (lines 189–204).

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Definitions.hex_a4.hex_ac.Def_RectangleTilingsReindexNativeLead
import Definitions.hex_85.hex_da.Def_RectangleTilingsWideNativeLeadTube
import Definitions.hex_fb.hex_48.Def_RectangleTilingsNetworkGridPlacement
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Choose actual late normal labels after the native guards are frozen. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open RectilinearNetworkSkeleton

theorem ContinuousRectangleTilings.exists_nativeWideLeadRoomFamily_avoiding {I : Type} [Fintype I]
    (guard R : I → HalfOpenLatticeBox 3) (T minimum : ℕ)
    (old : I → Site 3) (reflected : I → Bool) (used : Finset ℤ)
    (hT : 0 < T) (hNest : ∀ i, (R i).IsNestedIn (guard i))
    (hTangent : ∀ i j, j ≠ (2 : Fin 3) →
      (guard i).lower j ≤ (placedGridRoom T (old i)).lower j ∧
      (placedGridRoom T (old i)).upper j ≤ (guard i).upper j)
    (hDepth : ∀ i, let reach := ((minimum + (used.card + Fintype.card I + 1) * (4 * T) + 3 * T : ℕ) : ℤ)
      if reflected i then reach ≤ (R i).lower 2 - (guard i).lower 2
      else reach ≤ (guard i).upper 2 - (R i).upper 2) :
    ∃ q : I → Site 3, Function.Injective (fun i => q i 2) ∧ ∀ i,
      q i 2 ∉ used ∧
      (∀ j ≠ (2 : Fin 3), q i j = old i j) ∧
      (placedGridRoom T (q i)).IsNestedIn (guard i) ∧
      (nativeWideLeadTube (R i) T (q i) (reflected i) false).IsNestedIn (guard i) ∧
      (minimum : ℤ) ≤ (nativeWideLeadEnds (R i) T (q i) (reflected i)).2 -
        (nativeWideLeadEnds (R i) T (q i) (reflected i)).1 := by sorry

-- Prove2me | Theorems.hex_f6.hex_67.Thm_ContinuousRectangleTilings_StationaryColumnCollar_exists_stationaryCollar_faceBaselines
-- name    : ContinuousRectangleTilings.StationaryColumnCollar.exists_stationaryCollar_faceBaselines
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:57:33.748568+00:00
-- url     : https://prove2.me/theorems/f667c0a4-98a2-57ec-baf6-2d57cd6c4fe4
-- title:
--   Stationary collar baselines clear of the core column
-- statement:
--   At an available periodic face of a stationary column collar, choose a transverse baseline with a period-aligned inset neighborhood. Every outlet within that neighborhood is separated from the inner physical column by the requested space.
-- source:
--   Lean project Theorems/RectangleTilingsCapFaceBaselines.lean, lines 12–109. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Locate each stationary collar outlet in the actual free extension. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

section
namespace ContinuousRectangleTilings.StationaryColumnCollar
end ContinuousRectangleTilings.StationaryColumnCollar
open ContinuousRectangleTilings
open ContinuousRectangleTilings.StationaryColumnCollar

theorem ContinuousRectangleTilings.StationaryColumnCollar.exists_stationaryCollar_faceBaselines (M : ℕ+) (outer inner : HalfOpenLatticeBox 3)
    (selected : Fin 3 → Bool) (f : Fin 3 × Bool) (radius space W : ℤ)
    (hR : 0 ≤ radius) (hSpace : 0 ≤ space)
    (hInner : ∀ j, 2 * radius + (M : ℤ) < inner.upper j - inner.lower j)
    (hGap : ∀ j b, let a := annularGridInterval outer inner j (some b)
      a.2 - a.1 = 0 ∨ a.2 - a.1 = W)
    (hFaces : ∀ j, (j, selected j) ∈ availableFaces outer inner)
    (hFace : f ∈ availableFaces outer inner)
    (hWide : space + 2 * radius + (M : ℤ) < W) (hPer : (M : ℤ) ∣ W) :
    let B := facePatch outer inner selected f
    B.lower f.1 < B.upper f.1 ∧ (M : ℤ) ∣ B.upper f.1 - B.lower f.1 ∧
    ∃ base : Site 3,
      (∀ j ≠ f.1, B.lower j + radius ≤ base j ∧ base j + radius < B.upper j ∧
        (M : ℤ) ∣ base j - B.lower j) ∧
      ∀ (Q : HalfOpenLatticeBox 3),
        (∀ j ≠ f.1, base j ≤ Q.lower j ∧ Q.upper j ≤ base j + radius) →
        Q.SeparatedBy inner space := by sorry

-- Prove2me | Theorems.hex_7b.hex_3f.Thm_ContinuousRectangleTilings_exists_capCornerEscapePlacement
-- name    : ContinuousRectangleTilings.exists_capCornerEscapePlacement
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:41:21.62129+00:00
-- url     : https://prove2.me/theorems/7b3fa8e1-2091-5aec-a20e-af2b7d80fdf3
-- title:
--   A period-aligned escape route from a cap corner
-- statement:
--   Given a narrow corner box, an inset central room and a finite protected family of projected rods, the theorem places a cap escape route in a period-compatible normal band. The wall strip retains the early clearance and the turn strip and terminal square have the late clearance, with the endpoint at a bounded distance from the corner.
-- source:
--   Lean project Theorems/RectangleTilingsCapCornerEscapePlacement.lean, lines 59–210. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face routing and clearance geometry (lines 189–204).

import Mathlib.Tactic.FinCases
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_35.hex_15.Def_RectangleTilingsCapCornerEscapePlacement
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A literal corner escape keeps its narrow first column. Only after
entering a free phased normal band does it use a wall strip and a private
transverse strip to reach an actually wide, guarded receiver. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open TerminalEscapes SparseDetours

theorem ContinuousRectangleTilings.exists_capCornerEscapePlacement {ι : Type} (I : Finset ι)
    (R : ι → HalfOpenLatticeBox 3) (own : ι → Fin 3)
    (A : HalfOpenLatticeBox 3) (B C : HalfOpenLatticeBox 2)
    (M lateralPeriod : ℕ+) (mesh rodBound N wide bandHeight earlyGap lateGap margin coreBound : ℕ)
    (start finish : ℤ)
    (hCount : I.card ≤ N) (hPeriod : (M : ℕ) ∣ bandHeight)
    (hOrder : ∀ r ∈ I, (R r).lower 0 ≤ (R r).upper 0)
    (hRod : ∀ r ∈ I, ∀ j ≠ own r, (R r).upper j - (R r).lower j ≤ (rodBound : ℤ))
    (hCorner : ∀ j : Fin 2,
      (C.lower j = A.lower j.succ ∨ C.upper j = A.upper j.succ) ∧
      C.upper j - C.lower j < ((3 * mesh : ℕ) : ℤ))
    (hGuard : ∀ r ∈ I, ∀ j ≠ own r,
      A.lower j + ((3 * mesh + earlyGap : ℕ) : ℤ) ≤ (R r).lower j ∧
        (R r).upper j + ((3 * mesh + earlyGap : ℕ) : ℤ) ≤ A.upper j)
    (hB : B.IsNestedIn (RodPrivateColumns.transverse A))
    (hC : C.IsNestedIn (RodPrivateColumns.transverse A))
    (hBasePhase : ∀ j, B.upper j ≡ B.lower j [ZMOD (lateralPeriod : ℤ)])
    (hWideDiv : (lateralPeriod : ℕ) ∣ wide) (hMarginDiv : (lateralPeriod : ℕ) ∣ margin)
    (hCoreBound : ∀ j, B.lower j - A.lower j.succ ≤ (coreBound : ℤ) ∧
      A.upper j.succ - B.upper j ≤ (coreBound : ℤ))
    (hBRoom : ∀ j, 2 * reach N lateralPeriod rodBound wide lateGap +
      (wide : ℤ) + 2 * (margin : ℤ) ≤ B.upper j - B.lower j)
    (hBandRoom : ((((I.card + 1) * ((bandHeight + rodBound + 2 * lateGap + 1) * (M : ℕ)) : ℕ)) : ℤ) ≤ finish - start)
    (hEarlyLate : earlyGap ≤ lateGap) :
    ∃ (z : ℤ) (q : Site 2),
      start ≤ z ∧ z + (bandHeight : ℤ) ≤ finish ∧
      z ≡ start [ZMOD (M : ℤ)] ∧ z + (bandHeight : ℤ) ≡ start [ZMOD (M : ℤ)] ∧
      (∀ j, B.lower j + (margin : ℤ) ≤ q j ∧ q j + (wide : ℤ) + margin ≤ B.upper j ∧
        q j ≡ B.lower j + (margin : ℤ) [ZMOD (lateralPeriod : ℤ)] ∧
        |q j - C.lower j| ≤ reach N lateralPeriod rodBound wide lateGap +
          ((coreBound + 3 * mesh + wide + margin : ℕ) : ℤ)) ∧
      (square wide q).IsNestedIn B ∧
      (capEscapeWallStrip C (q 0) wide).IsNestedIn (RodPrivateColumns.transverse A) ∧
      (capEscapeTurnStrip C q wide).IsNestedIn (RodPrivateColumns.transverse A) ∧
      (∀ r ∈ I, ∀ colStart : ℤ, ∀ colHeight : ℕ,
        (tailPrismBox colStart colHeight C).SeparatedBy (R r) (earlyGap : ℤ)) ∧
      (∀ r ∈ I, (tailPrismBox z bandHeight (capEscapeWallStrip C (q 0) wide)).SeparatedBy (R r) (earlyGap : ℤ)) ∧
      (∀ r ∈ I, (tailPrismBox z bandHeight (capEscapeTurnStrip C q wide)).SeparatedBy (R r) (lateGap : ℤ)) ∧
      (∀ r ∈ I, (tailPrismBox z bandHeight (square wide q)).SeparatedBy (R r) (lateGap : ℤ)) := by sorry

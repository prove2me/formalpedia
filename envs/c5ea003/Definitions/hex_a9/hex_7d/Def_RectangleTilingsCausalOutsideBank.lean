-- Prove2me | Definitions.hex_a9.hex_7d.Def_RectangleTilingsCausalOutsideBank
-- name    : RectangleTilingsCausalOutsideBank
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T12:18:53.751585+00:00
-- url     : https://prove2.me/theorems/a97de2e9-2026-52dd-9864-9d13aaf4acad
-- title:
--   RectangleTilingsCausalOutsideBank

import Mathlib.Data.Finset.Sort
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_6a.Def_RectangleTilingsPreselectedBatchParking
import Definitions.hex_37.hex_b1.Def_RectangleTilingsCausalOutsideConstruction
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_cd.hex_84.Def_RectangleTilingsCausalOutsideCellReadback
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Allocate finite lane addresses before the actual source counts.
Every prefix uses the same address and residue correction for a port. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch

open scoped Classical

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
  {C : LiteralMovieChronology start finish M} {base : Finset (Site 3)}
  (D : ∀ k : Fin C.count, OutsideCellBatch C movie base k)

def bankSlot {cells ports : ℕ} (hTime : C.count ≤ cells)
    (hCount : ∀ k : Fin C.count, (D k).count ≤ ports) : Key D ↪ Fin cells × Fin ports where
  toFun p := ⟨p.1.castLE hTime, p.2.castLE (hCount p.1)⟩
  inj' := by
    rintro ⟨i, p⟩ ⟨j, q⟩ h
    have he : i = j := Fin.ext (congrArg (fun k : Fin cells × Fin ports => k.1.val) h)
    subst j
    have hePort : p = q := Fin.ext (congrArg (fun k : Fin cells × Fin ports => k.2.val) h)
    subst q
    rfl

variable {τ : Type}









end ContinuousRectangleTilings.ProjectedArray.OutsideCellBatch



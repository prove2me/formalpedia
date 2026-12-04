-- Prove2me | Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
-- name    : RectangleTilingsCoarseLeadNetworkChart
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:46:23.85674+00:00
-- url     : https://prove2.me/theorems/f018564f-81f9-568d-a28c-571709cbbf4a
-- title:
--   RectangleTilingsCoarseLeadNetworkChart

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Definitions.hex_21.hex_fb.Def_RectangleTilingsPeriodicRodExterior
import Definitions.hex_a4.hex_ac.Def_RectangleTilingsReindexNativeLead
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Build the actual regular endpoint chart around a native lead network. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedRodExterior

/-- Interior cuts have a common coarse phase and keep literal margins
from each exceptional ambient wall. Wall contacts remain at the exact
physical wall even when it belongs to a different phase. -/
def IsCoarseAtlasCut (B : HalfOpenLatticeBox 3) (phase : Site 3) (period fat : ℕ)
    (j : Fin 3) (x : ℤ) : Prop :=
  x = B.lower j ∨ x = B.upper j ∨
    (Int.ModEq (period : ℤ) x (phase j) ∧ B.lower j + (fat : ℤ) ≤ x ∧ x + (fat : ℤ) ≤ B.upper j)

theorem coarseAtlasCut_gap (B : HalfOpenLatticeBox 3) (phase : Site 3) (period fat : ℕ)
    (j : Fin 3) (hFat : fat ≤ period) (hWidth : (fat : ℤ) ≤ B.upper j - B.lower j)
    (x y : ℤ) (hx : IsCoarseAtlasCut B phase period fat j x)
    (hy : IsCoarseAtlasCut B phase period fat j y) (hxy : x < y) :
    (fat : ℤ) ≤ y - x := by
  have hNN := Int.natCast_nonneg fat
  rcases hx with rfl | rfl | ⟨hX, hXL, hXU⟩ <;> rcases hy with rfl | rfl | ⟨hY, hYL, hYU⟩
  all_goals try omega
  have hp := Int.modEq_iff_dvd.mp (hX.trans hY.symm)
  exact (Int.ofNat_le.mpr hFat).trans (Int.le_of_dvd (sub_pos.mpr hxy) hp)



end ContinuousRectangleTilings



-- Prove2me | Definitions.hex_d5.hex_5e.Def_RectangleTilingsAuxiliaryCutAtlasCover
-- name    : RectangleTilingsAuxiliaryCutAtlasCover
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:00:09.174553+00:00
-- url     : https://prove2.me/theorems/d55e5ee9-fea4-5fd1-a7bd-802a26629265
-- title:
--   RectangleTilingsAuxiliaryCutAtlasCover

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
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_b0.hex_6c.Def_RectangleTilingsCompressExteriorCharts
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Bounded auxiliary primitive readback for a common heterogeneous cut atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace ContinuousRectangleTilings

def compressedCutAtlasCube (period : ℕ+) (keep levels : ℕ) : HalfOpenLatticeBox 3 :=
  ⟨0, fun _ => (period : ℤ) + (levels : ℤ) * ((keep : ℤ) + (period : ℤ))⟩

theorem compressCutBox_subset_atlasCube {S : Fin 3 → Finset ℤ} {period : ℕ+} {keep : ℕ}
    (C : ∀ j, FiniteCutCompression (S j) period keep) (B : HalfOpenLatticeBox 3)
    (hCuts : UsesCuts S B) (bound : ℕ) (hN : ∀ j, (S j).card ≤ bound) :
    (compressCutBox C B).finsetCells ⊆ (compressedCutAtlasCube period keep bound).finsetCells := by
  intro x hx
  apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
  intro j
  have hh := ((compressCutBox C B).mem_finsetCells_iff x).mp hx j
  have hL := (C j).bounded _ (hCuts j).1
  have hU := (C j).bounded _ (hCuts j).2
  have hBound := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hN j))
    (by positivity : (0 : ℤ) ≤ (keep : ℤ) + (period : ℤ))
  refine ⟨hL.1.trans hh.1, hh.2.trans_le (hU.2.trans ?_)⟩
  exact add_le_add le_rfl hBound



end ContinuousRectangleTilings



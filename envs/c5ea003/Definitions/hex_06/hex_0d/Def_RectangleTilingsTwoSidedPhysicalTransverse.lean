-- Prove2me | Definitions.hex_06.hex_0d.Def_RectangleTilingsTwoSidedPhysicalTransverse
-- name    : RectangleTilingsTwoSidedPhysicalTransverse
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:54:13.565494+00:00
-- url     : https://prove2.me/theorems/060deadd-c88c-5d9d-9dae-4fb33a2ad846
-- title:
--   RectangleTilingsTwoSidedPhysicalTransverse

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_ee.hex_49.Def_RectangleTilingsPhysicalNetworkAxes
import Definitions.hex_fb.hex_af.Def_RectangleTilingsNativeLeadGuards
import Definitions.hex_2b.hex_94.Def_RectangleTilingsTwoSidedCohortGrid
import Definitions.hex_b3.hex_e2.Def_RectangleTilingsTwoSidedCohortComb
import Definitions.hex_c2.hex_f4.Def_RectangleTilingsPrivateCohortComb
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_b6.hex_b1.Def_RectangleTilingsCohortTerminalMatching

/-! Literal physical terminal arms of the two-sided comb. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
noncomputable section

namespace ContinuousRectangleTilings.TwoSidedCohortComb

open RectilinearNetworkSkeleton PrivateCohortComb

variable {n : ℕ} (W : TwoSidedCohortComb n)

def physicalWithEntrances (T : ℕ) (hT : 0 < T) (axis : Fin (n + 1) → Fin 3)
    (side : Fin (n + 1) → Bool) : ProtectedNetworkLayout (Room n) (Link n) (T : ℤ) :=
  (W.physical T hT).addEntranceArms (terminalEntrances axis side) (by
    rintro (j | j)
    · intro c hc
      have hc' : c = annularArmIndex (axis j) (side j) := Finset.mem_singleton.mp hc
      exact mem_annularRoomArms.mpr ⟨axis j, side j, hc'⟩
    · exact Finset.empty_subset _)

theorem physicalWithEntrances_arena (T : ℕ) (hT : 0 < T)
    (axis : Fin (n + 1) → Fin 3) (side : Fin (n + 1) → Bool) :
    (W.physicalWithEntrances T hT axis side).arena = (W.physical T hT).arena := rfl



/-- Open the actual incoming arms before returning from the routing
coordinate order to the original physical order. -/
def physicalTransverse (T : ℕ) (hT : 0 < T) (e : Fin 3 ≃ Fin 3)
    (side : Fin (n + 1) → Bool) : ProtectedNetworkLayout (Room n) (Link n) (T : ℤ) :=
  (W.physicalWithEntrances T hT (fun _ => e.symm 2) side).reindex e.symm






end ContinuousRectangleTilings.TwoSidedCohortComb



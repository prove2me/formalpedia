-- Prove2me | Definitions.hex_e1.hex_62.Def_RectangleTilingsCompressedNativeInput
-- name    : RectangleTilingsCompressedNativeInput
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:52:05.436517+00:00
-- url     : https://prove2.me/theorems/e162e16c-02fc-5c17-81b3-16d198bf2c4c
-- title:
--   RectangleTilingsCompressedNativeInput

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_58.hex_32.Def_RectangleTilingsCompressProtectedChart
import Definitions.hex_af.hex_dc.Def_RectangleTilingsNativeInputContact
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_aa.hex_77.Def_RectangleTilingsFiniteCutCompression
import Definitions.hex_b0.hex_6c.Def_RectangleTilingsCompressExteriorCharts
import Definitions.hex_ea.hex_e3.Def_RectangleTilingsCohortUpperInputChart
import Definitions.hex_ab.hex_cc.Def_RectangleTilingsCohortCutGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Keep the original F/G input and its literal entrance in the shared cut atlas. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

namespace CohortInputBoxChart

variable {fat : ℤ} {input : Finset (Site 3)} {window : HalfOpenLatticeBox 3}
  (A : CohortInputBoxChart fat input window)

def asExteriorChart : ExteriorFatChart fat input :=
  ⟨A.count, A.box, A.entrance, A.union_eq,
    fun k l h => Set.disjoint_left.mpr fun x hx hy =>
      Finset.disjoint_left.mp (A.disjoint h) (((A.box k).mem_finsetCells_iff x).mpr hx)
        (((A.box l).mem_finsetCells_iff x).mpr hy),
    A.fat, A.connected⟩

/-- Compression retains both genuine G pieces and the exact attached
arm interface, along with each literal F input cell. -/
def compressCuts {levels : Fin 3 → Finset ℤ} {period : ℕ+} {keep : ℕ}
    (C : ∀ j, FiniteCutCompression (levels j) period keep) (hFat : 0 < fat) (hKeep : fat ≤ keep)
    (hCuts : ∀ v, UsesCuts levels (A.box v)) (hWindow : UsesCuts levels window) :
    CohortInputBoxChart fat
      (Finset.univ.biUnion fun v => (compressCutBox C (A.box v)).finsetCells) (compressCutBox C window) := by
  let D := A.asExteriorChart.compressCuts C hFat hKeep hCuts
  refine ⟨D.count, A.count_le, D.cell, D.root, D.width, ?_, D.cover, ?_, D.connected⟩
  · intro a b hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (D.disjoint hne)
      (((D.cell a).mem_finsetCells_iff x).mp hx) (((D.cell b).mem_finsetCells_iff x).mp hy)
  · exact compressCutBox_fatFace C (hCuts A.entrance) hWindow hFat.le hKeep A.attaches



end CohortInputBoxChart

end ContinuousRectangleTilings



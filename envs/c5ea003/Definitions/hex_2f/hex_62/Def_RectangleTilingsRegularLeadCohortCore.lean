-- Prove2me | Definitions.hex_2f.hex_62.Def_RectangleTilingsRegularLeadCohortCore
-- name    : RectangleTilingsRegularLeadCohortCore
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:49:06.093747+00:00
-- url     : https://prove2.me/theorems/2f62ba12-d1eb-5a92-930a-c30c1e23f1e6
-- title:
--   RectangleTilingsRegularLeadCohortCore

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_9f.hex_f9.Def_RectangleTilingsPhysicalCohortConverter
import Definitions.hex_3b.hex_82.Def_RectangleTilingsNetworkTree
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_6d.hex_ab.Def_RectangleTilingsEndpointNetworkExterior
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_37.hex_be.Def_RectangleTilingsNativeArmPartition
import Definitions.hex_f0.hex_18.Def_RectangleTilingsCoarseLeadNetworkChart
import Definitions.hex_7a.hex_a5.Def_RectangleTilingsNativeCoreFamilies
import Definitions.hex_58.hex_4c.Def_RectangleTilingsNetworkCorridorShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_6a.hex_04.Def_RectangleTilingsCohortCoreCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The exact lower-core and upper-charge ledger of a regular lead cohort. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

/-- Assemble the literal early tracks, incoming lead cores and late
room/corridor cores. Every primitive carries its own two periodic
transverse directions, including a lead whose length is not periodic. -/
def ProtectedNetworkLayout.cohortCoreCover_withLeads
    {κ V E : Type} [Fintype κ] [Fintype V] [Fintype E] {g : ℤ}
    (L : ProtectedNetworkLayout V E g) (hg : 0 < g) (M width : ℕ) (hw : (width : ℤ) ≤ g)
    (outer lead : κ → HalfOpenLatticeBox 3) (axis : κ → Fin 3) (path : κ → Finset (Site 3))
    (native : ∀ i, CohortCoreCover M width (path i))
    (hRoom : ∀ v j, (M : ℤ) ∣ (L.roomCore v).upper j - (L.roomCore v).lower j)
    (hLink : ∀ e j, j ≠ L.axis e → (M : ℤ) ∣ (L.corridorCore e).upper j - (L.corridorCore e).lower j)
    (hShell : ∀ i, StraightCorridorShell (outer i) (lead i) (axis i) g)
    (hLead : ∀ i j, j ≠ axis i → (M : ℤ) ∣ (lead i).upper j - (lead i).lower j)
    (hLOut : ∀ i, Disjoint L.innerNetwork (lead i).finsetCells)
    (hLDis : Pairwise fun i j => Disjoint (lead i).finsetCells (lead j).finsetCells)
    (hPDis : Pairwise fun i j => Disjoint (path i) (path j))
    (hPOut : ∀ i, Disjoint (path i) (L.innerNetwork ∪ Finset.univ.biUnion fun j => (lead j).finsetCells)) :
    CohortCoreCover M width (Finset.univ.biUnion path ∪
      (L.innerNetwork ∪ Finset.univ.biUnion fun i => (lead i).finsetCells)) := by
  classical
  let V := (Finset.univ : Finset κ)
  let leads (i : κ) := (lead i).finsetCells
  let nativeCover := CohortCoreCover.biUnion V path (fun i => native i) (fun _ _ _ _ h => hPDis h)
  let leadCover := CohortCoreCover.biUnion V leads (fun i => (hShell i).coreCohortCover hw (hLead i))
    (fun _ _ _ _ h => hLDis h)
  have hLate : Disjoint L.innerNetwork (V.biUnion leads) := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (hLOut i) ha hi
  let lateCover := (L.innerCohortCoreCover hg hw hRoom hLink).union leadCover hLate
  have hOuter : Disjoint (V.biUnion path) (L.innerNetwork ∪ V.biUnion leads) := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    exact Finset.disjoint_left.mp (hPOut i) hi hb
  exact nativeCover.union lateCover hOuter





end ContinuousRectangleTilings



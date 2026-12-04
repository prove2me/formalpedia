-- Prove2me | Theorems.hex_c9.hex_7b.Thm_ContinuousRectangleTilings_ExteriorFatChart_attach_preserving
-- name    : ContinuousRectangleTilings.ExteriorFatChart.attach_preserving
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:59:08.885496+00:00
-- url     : https://prove2.me/theorems/c97b9b68-1596-524c-aa01-d4cc7ef57fc4
-- title:
--   Attaching exterior charts without changing their cells
-- statement:
--   Let disjoint exceptional pieces carry their own exterior charts and each meet a coarse exterior chart by a fat face adjacency. The union has a chart with exactly the sum of the cell counts and every original cell represented unchanged.
-- source:
--   Lean project Theorems/RectangleTilingsAttachExteriorCharts.lean, lines 64–160. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192).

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
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Join exceptional local charts to a connected coarse exterior. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings



section
namespace ContinuousRectangleTilings.ExteriorFatChart
end ContinuousRectangleTilings.ExteriorFatChart
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ExteriorFatChart

variable {fat : ℤ} {region : Finset (Site 3)}

theorem ContinuousRectangleTilings.ExteriorFatChart.attach_preserving {ι : Type*} [Fintype ι] (A : ExteriorFatChart fat region)
    (pieces : ι → Finset (Site 3)) (patch : ∀ p, ExteriorFatChart fat (pieces p))
    (hOuter : ∀ p, Disjoint region (pieces p))
    (hPair : Pairwise fun p q => Disjoint (pieces p) (pieces q))
    (hFace : ∀ p, ∃ v w, FatRectangularFaceAdjacent fat (A.cell v) ((patch p).cell w)) :
    ∃ C : ExteriorFatChart fat (region ∪ Finset.univ.biUnion pieces),
      C.count = A.count + ∑ p : ι, (patch p).count ∧
      (∀ v : Fin A.count, ∃ w, C.cell w = A.cell v) ∧
      ∀ p (v : Fin (patch p).count), ∃ w, C.cell w = (patch p).cell v := by sorry

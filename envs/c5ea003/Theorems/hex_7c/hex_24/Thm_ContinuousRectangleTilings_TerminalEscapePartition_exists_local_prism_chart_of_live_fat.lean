-- Prove2me | Theorems.hex_7c.hex_24.Thm_ContinuousRectangleTilings_TerminalEscapePartition_exists_local_prism_chart_of_live_fat
-- name    : ContinuousRectangleTilings.TerminalEscapePartition.exists_local_prism_chart_of_live_fat
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T10:17:36.245469+00:00
-- url     : https://prove2.me/theorems/7c2499df-b665-5315-bab2-33a9feb29d7a
-- title:
--   Fat chart for the clipped terminal escape prism
-- statement:
--   Build a fat chart of at most seven boxes for a terminal escape prism joining the clipped source rectangle and its target square. Its distinguished source and target cells are literal, all boxes cover the precise escape region, and every retained face edge admits an oriented frame of the stated width.
-- source:
--   Lean project Theorems/RectangleTilingsClippedTerminalChart.lean, lines 163–307. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_bd.hex_60.Def_RectangleTilingsPrivateWrapperPlacement
import Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
import Definitions.hex_d5.hex_51.Def_RectangleTilingsTerminalEscapePartition
import Definitions.hex_4f.hex_c3.Def_RectangleTilingsTerminalEscapeConnectivity
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_ea.hex_91.Def_RectangleTilingsNetworkAnnularShell
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Fat local contacts retain whole clipped source cells. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

section
namespace ContinuousRectangleTilings.TerminalEscapePartition
end ContinuousRectangleTilings.TerminalEscapePartition
open ContinuousRectangleTilings
open ContinuousRectangleTilings.TerminalEscapePartition

open TerminalEscapes SparseDetours

theorem ContinuousRectangleTilings.TerminalEscapePartition.exists_local_prism_chart_of_live_fat (a : ℕ) (ha : 0 < a)
    (T : HalfOpenLatticeBox 2) (q : Site 2) (y start : ℤ) (height : ℕ)
    (hHeight : a ≤ height) (hFat : ∀ j, (a : ℤ) ≤ T.upper j - T.lower j)
    (hX : T.upper 0 + (a : ℤ) ≤ q 0 ∨ q 0 + (a : ℤ) + a ≤ T.lower 0)
    (hLiveFat : ∀ i ∈ live a T q y, ∀ j,
      (a : ℤ) ≤ (primitive a T q y i).upper j - (primitive a T q y i).lower j) :
    ∃ (n : ℕ) (cell : Fin n → HalfOpenLatticeBox 3)
      (adj : Fin n → Fin n → Prop) (source target : Fin n),
      n ≤ 7 ∧ cell source = tailPrismBox start height T ∧
      cell target = tailPrismBox start height (square a q) ∧
      Finset.univ.biUnion (fun v => (cell v).finsetCells) = tailPrismCells start height (cells a T q y) ∧
      (Pairwise fun v w => Disjoint (cell v).cells (cell w).cells) ∧
      (∀ v j, (a : ℤ) ≤ (cell v).upper j - (cell v).lower j) ∧
      Symmetric adj ∧ (∀ v, Relation.ReflTransGen adj source v) ∧
      (∀ u v, adj u v → FatRectangularFaceAdjacent a (cell u) (cell v)) ∧
      ∀ D : ℕ, D ≤ a → ∀ u v, adj u v →
        ∃ F : OrientedFatFaceFrame cell D u v, ∀ j ≠ F.frame.axis,
          (a : ℤ) - 2 * (D : ℤ) ≤ F.frame.box.upper j - F.frame.box.lower j := by sorry

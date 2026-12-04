-- Prove2me | Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
-- name    : RectangleTilingsActualCapLookaheadGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:37:44.278484+00:00
-- url     : https://prove2.me/theorems/fb02d615-82c4-5af5-b99b-fbf72670a54b
-- title:
--   RectangleTilingsActualCapLookaheadGeometry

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
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves

/-! The cap and its adjacent event band share the same transverse
separation of the original physical boxes. -/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Includes both outside caps whenever the actual event band reaches them. -/
def attachedMovieBand (A : HalfOpenLatticeBox 4) (movie : Fin 4) (bottom top : ℕ)
    (band : EventInterval) : EventInterval := by
  refine ⟨runBandLower A movie bottom band, runBandUpper A movie top band, ?_⟩
  have h := band.ordered
  have hb := Int.natCast_nonneg bottom
  have ht := Int.natCast_nonneg top
  unfold runBandLower runBandUpper
  split <;> split <;> omega





/-- The cap lookahead contains only owners absent from the cap itself. -/
noncomputable def capLookaheadInventory {ι : Type} (I : Finset ι) (A : HalfOpenLatticeBox 4)
    (B : ι → HalfOpenLatticeBox 4) (movie : Fin 4) (band : EventInterval) (upper : Bool) : Finset ι := by
  classical
  exact physicalMovieBandInventory I B movie band \ physicalCapInventory I A B movie upper





end ContinuousRectangleTilings



-- Prove2me | Definitions.hex_93.hex_e5.Def_RectangleTilingsRawWholeFingerRooms
-- name    : RectangleTilingsRawWholeFingerRooms
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:26:54.225934+00:00
-- url     : https://prove2.me/theorems/93e5e3a0-597b-5f59-858e-ab1392ce0421
-- title:
--   RectangleTilingsRawWholeFingerRooms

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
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
import Definitions.hex_a7.hex_d2.Def_RectangleTilingsNativeRoomSelection
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_d5.hex_90.Def_RectangleTilingsPhaseAxisRotation
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_08.hex_a7.Def_RectangleTilingsPhaseCapCellOutlet
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_70.hex_6a.Def_RectangleTilingsPrivateColumnPlacement
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_46.hex_9d.Def_RectangleTilingsDirectionalBandFootprints
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_9f.hex_b5.Def_RectangleTilingsRodPrivateColumns
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-! Select actual whole native rooms from raw bounded stationary footprints. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section

namespace ContinuousRectangleTilings

def wholeFingerExpansion (mesh capDepth : ℕ) : ℕ := capDepth + 3 * mesh
def wholeFingerWidth (bound mesh capDepth : ℕ) : ℕ :=
  bound + 2 * wholeFingerExpansion mesh capDepth + 6 * mesh

structure RawWholeFingerGeometry {κ : Type} (mesh bound capDepth : ℕ)
    (ambient : HalfOpenLatticeBox 3) (physical room : κ → HalfOpenLatticeBox 3)
    (lo hi phase : ℤ) (normalPeriod : ℕ := mesh) : Prop where
  contains : ∀ i, (physical i).IsNestedIn (room i)
  inside : ∀ i, (room i).IsNestedIn ambient
  fat : ∀ i j, (mesh : ℤ) ≤ (room i).upper j - (room i).lower j
  width : ∀ i j, (room i).upper j - (room i).lower j ≤ (wholeFingerWidth bound mesh capDepth : ℤ)
  expansion : ∀ i j, (room i).upper j - (physical i).upper j ≤ 3 * (wholeFingerExpansion mesh capDepth : ℤ) ∧
    (physical i).lower j - (room i).lower j ≤ 3 * (wholeFingerExpansion mesh capDepth : ℤ)
  lowerClear : ∀ i j, ((physical i).lower j = (room i).lower j ∧ (room i).lower j = ambient.lower j) ∨
    (mesh : ℤ) ≤ (physical i).lower j - (room i).lower j
  upperClear : ∀ i j, ((physical i).upper j = (room i).upper j ∧ (room i).upper j = ambient.upper j) ∨
    (mesh : ℤ) ≤ (room i).upper j - (physical i).upper j
  innerLower : ∀ i, max lo ((room i).lower 0) ≡ phase [ZMOD (normalPeriod : ℤ)]
  innerUpper : ∀ i, min hi ((room i).upper 0) ≡ phase [ZMOD (normalPeriod : ℤ)]
  innerDepth : ∀ i, (mesh : ℤ) ≤ min hi ((room i).upper 0) - max lo ((room i).lower 0)
  lowerCap : ∀ i, (room i).lower 0 < lo ↔ (physical i).lower 0 = ambient.lower 0 ∧ ambient.lower 0 < lo
  upperCap : ∀ i, hi < (room i).upper 0 ↔ (physical i).upper 0 = ambient.upper 0 ∧ hi < ambient.upper 0
  lateralEndpoints : ∀ i, HasRegularEndpoints (RodPrivateColumns.transverse ambient) mesh
    (RodPrivateColumns.transverse (room i))





end ContinuousRectangleTilings



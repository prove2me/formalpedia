-- Prove2me | Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
-- name    : RectangleTilingsMixedCapCollars
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:43:46.605483+00:00
-- url     : https://prove2.me/theorems/79afea16-7dde-5006-a6f9-b9bafdf1fa3c
-- title:
--   RectangleTilingsMixedCapCollars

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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_58.hex_5a.Def_RectangleTilingsCapDirectShell
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_ba.hex_95.Def_RectangleTilingsDirectionalCapSlices
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_19.hex_89.Def_RectangleTilingsRunAllocation
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! A simultaneous physical cap inventory with bounded columns and
literal long run wrappers. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000

noncomputable section

namespace ContinuousRectangleTilings

open StationaryColumnCollar

structure MixedCapCollars {ι : Type} (P : Finset (Box 4)) (M : ℕ+) (movie : Fin 4)
    (B : HalfOpenLatticeBox 3) (I : Finset ι) (F : ι → HalfOpenLatticeBox 3)
    (start : ℤ) (height pad coarse : ℕ) (radius space : ℤ) where
  outer : ι → HalfOpenLatticeBox 3
  inner : ∀ p ∈ I, (F p).IsNestedIn (outer p)
  nested : ∀ p ∈ I, (outer p).IsNestedIn B
  fat : ∀ p ∈ I, ∀ j, ((max pad coarse : ℕ) : ℤ) ≤ (outer p).upper j - (outer p).lower j
  nonspanning : ∀ p ∈ I, ProjectedRodExterior.NonspanningTwo B (outer p)
  wall_lower : ∀ p ∈ I, ∀ j, (outer p).lower j = B.lower j ∨ 4 * (coarse : ℤ) ≤ (outer p).lower j - B.lower j
  wall_upper : ∀ p ∈ I, ∀ j, (outer p).upper j = B.upper j ∨ 4 * (coarse : ℤ) ≤ B.upper j - (outer p).upper j
  separated : (I : Set ι).Pairwise fun p q => (outer p).SeparatedBy (outer q) (6 * (coarse : ℤ) + 1)
  collars : ∀ p : ↥I, CapCollarPrimitives P M movie start height radius space (outer p.val) (F p.val)
  port_wall : ∀ (q : ↥I) (p : Fin (collars q).count), let j := (collars q).normal p
    ((collars q).box p).lower j ≥ B.lower j + (pad : ℤ) ∧ ((collars q).box p).upper j + (pad : ℤ) ≤ B.upper j
  port_width : ∀ (q : ↥I) (p : Fin (collars q).count), let j := (collars q).normal p
    (pad : ℤ) ≤ ((collars q).box p).upper j - ((collars q).box p).lower j
  outside : ∀ p ∈ I, ∀ Q : HalfOpenLatticeBox 3, Q.IsNestedIn B → (∀ j, Q.lower j < Q.upper j) →
    Q.SeparatedBy (outer p) 0 → Q.SeparatedBy (F p) space

/-- Each enlarged physical enclosure moves its raw faces by at most the given amount. -/
def MixedCapCollars.GrowsWithin {ι : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {B : HalfOpenLatticeBox 3} {I : Finset ι} {F : ι → HalfOpenLatticeBox 3}
    {start : ℤ} {height pad coarse : ℕ} {radius space : ℤ}
    (C : MixedCapCollars P M movie B I F start height pad coarse radius space) (reach : ℤ) : Prop :=
  ∀ p ∈ I, ∀ j, (F p).lower j - (C.outer p).lower j ≤ reach ∧
    (C.outer p).upper j - (F p).upper j ≤ reach



end ContinuousRectangleTilings



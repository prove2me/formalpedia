-- Prove2me | Definitions.hex_0e.hex_28.Def_RectangleTilingsWideCapBudget
-- name    : RectangleTilingsWideCapBudget
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:01:08.80211+00:00
-- url     : https://prove2.me/theorems/0e286ab1-edd8-5d3e-a432-32221714f3f4
-- title:
--   RectangleTilingsWideCapBudget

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_b7.hex_b1.Def_RectangleTilingsSpacedEnclosureCapCore
import Definitions.hex_b9.hex_f9.Def_RectangleTilingsEndpointAvoidance
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_67.hex_81.Def_RectangleTilingsCohortCommonExterior
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_f3.hex_e8.Def_RectangleTilingsAuxiliaryBaseCompiler
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Capacities precede the ordinary mesh. The late spatial budget uses
only fixed counts and widths from the common outside plan. -/
set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray

def capWideLevelBound (capCount arrayCount : ℕ) : ℕ :=
  2 * (capCount + arrayCount) + 2

def capWideChartFat (M : ℕ+) (capCount arrayCount : ℕ) : ℕ :=
  (exists_uniform_wideCapCoreFromEnclosureRoster_with_cut_gaps M (capWideLevelBound capCount arrayCount)).choose

def capWideCoreCount (M : ℕ+) (capCount arrayCount : ℕ) : ℕ :=
  (exists_uniform_wideCapCoreFromEnclosureRoster_with_cut_gaps M (capWideLevelBound capCount arrayCount)).choose_spec.choose

def capWidePortCount (M : ℕ+) (capCount arrayCount : ℕ) : ℕ :=
  2 * capWideCoreCount M capCount arrayCount + 6 * (capCount + arrayCount)

structure CapWideLayout where
  pairGap : ℕ
  coreWidth : ℕ
  stride : ℕ
  spacing : ℕ
  collarMargin : ℕ
  reach : ℕ
  arrayGap : ℕ

def CapWideLayout.choose (M : ℕ+)
    (cutoff guard mesh space far capCount arrayCount portCount baseArrayGap shoulderFloor : ℕ) :
    CapWideLayout :=
  let pairGap := max (max guard (1 + 8 * mesh)) shoulderFloor
  let coreWidth := max far (2 * max cutoff pairGap + 2 * cutoff + (M : ℕ) +
    endpointAvoidanceWidth portCount M (pairGap + cutoff + (M : ℕ)))
  let stride := 1 + (M : ℕ) * coreWidth
  let spacing := stride * (capWideChartFat M capCount arrayCount + (M : ℕ))
  let collarMargin := max shoulderFloor
    (3 * max (max (max pairGap space) cutoff) far + 4 * cutoff + 4 * (M : ℕ))
  let reach := collarMargin + endpointAvoidanceWidth (capWideLevelBound capCount arrayCount) M spacing
  let arrayGap := 2 * reach + max baseArrayGap (pairGap + 1)
  ⟨pairGap, coreWidth, stride, spacing, collarMargin, reach, arrayGap⟩












end ContinuousRectangleTilings



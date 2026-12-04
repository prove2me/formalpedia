-- Prove2me | Definitions.hex_65.hex_71.Def_RectangleTilingsRelativeClassRunTuples
-- name    : RectangleTilingsRelativeClassRunTuples
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:26:37.584712+00:00
-- url     : https://prove2.me/theorems/657190e0-ff51-5f87-a5e1-86fed0970bbb
-- title:
--   RectangleTilingsRelativeClassRunTuples

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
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
import Definitions.hex_9a.hex_00.Def_RectangleTilingsNormalizeRunRouting
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_b6.hex_21.Def_RectangleTilingsActualAlignedFiberTransport
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision

/-!
# Actual phase, joint class, run template and routing in one relative tuple

The realization predicate identifies an actual phase and joint class,
its complete aligned family, the literal template rod and a whole actual
route with complete owner support. Its congruence is derived from the
checked finite chart and family transport theorems.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem AlignedAnchorClass.translate_add {d : ℕ} (C : AlignedAnchorClass d) (g h : Site d) :
    (C.translate g).translate h = C.translate (h+g) := by
  apply AlignedAnchorClass.eq_of_fields
  · change h+(g+C.origin) = (h+g)+C.origin
    abel
  · rfl
  · rfl
  · rfl

theorem AlignedAnchorClass.translate_zero {d : ℕ} (C : AlignedAnchorClass d) : C.translate 0 = C := by
  apply AlignedAnchorClass.eq_of_fields
  · exact zero_add _
  · rfl
  · rfl
  · rfl

structure RelativeClassRunTuple (P : Finset (Box 4)) (R : Box 4) (i : Fin 4) (M base h0 A window N : ℕ) where
  phase : Offset R
  rank : (Fin 4 → ℕ) × (Fin 4 → ℕ)
  family : AlignedAnchorClass 4
  template : VariableRunTemplate family M base h0
  active : template.tails i ≠ 0
  route : RelativeRunRouting P i M A window N
  rod_eq : route.region = template.rod i

def RelativeClassRunTuple.ClassRealized {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {i : Fin 4} {M base h0 A window N : ℕ}
    (data : RelativeClassRunTuple P R i M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (anchor : Site 4) : Prop :=
  ∃ phase : Offset R, ∃ label : ActualOwnerJointLabel F x R phase reach margin anchor,
    relativeRunPhase R phase anchor = data.phase ∧ jointLabelRankCode label.val = data.rank ∧
      (localCatalogueFamily F x R phase reach margin (hexcl x phase) anchor label).family = data.family.translate anchor

def RelativeClassRunTuple.IsRealized {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {i : Fin 4} {M base h0 A window N : ℕ}
    (data : RelativeClassRunTuple P R i M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (anchor : Site 4) : Prop :=
  data.ClassRealized F margin hexcl x anchor ∧ data.route.IsRealized F x anchor













end ContinuousRectangleTilings



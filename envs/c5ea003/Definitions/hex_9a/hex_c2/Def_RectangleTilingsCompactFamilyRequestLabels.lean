-- Prove2me | Definitions.hex_9a.hex_c2.Def_RectangleTilingsCompactFamilyRequestLabels
-- name    : RectangleTilingsCompactFamilyRequestLabels
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:16:32.935774+00:00
-- url     : https://prove2.me/theorems/9ac21b9b-e627-5866-bf4d-0c86a7f5d306
-- title:
--   RectangleTilingsCompactFamilyRequestLabels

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
import Definitions.hex_2c.hex_63.Def_RectangleTilingsProtectedFamilyMerging
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3a.hex_1b.Def_RectangleTilingsActualCompactRequests
import Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_3e.hex_9a.Def_RectangleTilingsActualCompactCorrectionRequests

/-!
# Actual combined compact-component and correction request labels

One genuine compact class code and bounded component indices label every
relocated core and every literal directed correction. The injection is
proved from actual common-owner indices, and is disjoint from the original
run decoration. These are the labels used by the existing joint coloring.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

section

variable {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (C : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i)

abbrev ActualCompactFamilyPacketIndex := ↥S ⊕ (Σ j : ↥S, ActualCompactCorrectionRequest (C j))

def actualCompactFamilyPacketDecoration :
    ActualCompactFamilyPacketIndex S B slot C → JointPaletteDecoration bound (actualCoarseChartBound 4 3) :=
  Sum.elim (fun j => Sum.inl (finiteSupportIndex S bound hcard j))
    (actualCompactFamilyCorrectionDecoration S B slot C bound hcard hpos)



def actualCompactFamilyPacketRequestCode (code : ℕ) : ActualCompactFamilyPacketIndex S B slot C → ℕ :=
  fun r => decoratedPaletteCode code (actualCompactFamilyPacketDecoration S B slot C bound hcard hpos r)



theorem actualCompactFamilyPacketRequestCode_mem {R : Box 4} {reach margin : ℕ}
    (anchor : Site 4) {code : ℕ} (hc : code ∈ actualRunCandidateCodes F R reach margin x anchor)
    (r : ActualCompactFamilyPacketIndex S B slot C) :
    actualCompactFamilyPacketRequestCode S B slot C bound hcard hpos code r ∈
      jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x anchor :=
  mem_jointPalettePotentialRequests F R reach margin x anchor hc
    (actualCompactFamilyPacketDecoration S B slot C bound hcard hpos r)





end

end ContinuousRectangleTilings



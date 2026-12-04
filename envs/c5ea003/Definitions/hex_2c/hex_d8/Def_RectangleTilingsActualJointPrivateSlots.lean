-- Prove2me | Definitions.hex_2c.hex_d8.Def_RectangleTilingsActualJointPrivateSlots
-- name    : RectangleTilingsActualJointPrivateSlots
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:17:23.850678+00:00
-- url     : https://prove2.me/theorems/2cd815e6-7459-55e8-ae88-990f0ac66570
-- title:
--   RectangleTilingsActualJointPrivateSlots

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
import Definitions.hex_9a.hex_c2.Def_RectangleTilingsCompactFamilyRequestLabels
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3a.hex_1b.Def_RectangleTilingsActualCompactRequests
import Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Construct private slots from the actual joint request colors

The middle third-slot convention leaves the required guards. Actual core
and correction labels have proved membership and injectivity, so their
private slots are constructed in `Fin (3*colors)` without an independent
index-injection premise. Slot provenance recovers packet request labels.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

def privateSlotForRequest (requests : Finset ℕ) (color : ℕ → ℕ) (colors : ℕ)
    (hbound : ∀ k ∈ requests, color k < colors) (k : ↥requests) : Fin (3 * colors) :=
  ⟨3 * color k.val + 1, by have h := hbound k.val k.property; omega⟩



section

variable {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (C : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i)
    {R : Box 4} {reach margin : ℕ} (p : Site 4) {code : ℕ}
    (hcode : code ∈ actualRunCandidateCodes F R reach margin x p)
    (color : ℕ → ℕ) (colors : ℕ)
    (hbound : ∀ k ∈ jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p,
      color k < colors)

def actualCompactFamilyPacketPrivateSlot : ActualCompactFamilyPacketIndex S B slot C → Fin (3 * colors) :=
  fun r => privateSlotForRequest _ color colors hbound
    ⟨actualCompactFamilyPacketRequestCode S B slot C bound hcard hpos code r,
      actualCompactFamilyPacketRequestCode_mem S B slot C bound hcard hpos p hcode r⟩



end



end ContinuousRectangleTilings



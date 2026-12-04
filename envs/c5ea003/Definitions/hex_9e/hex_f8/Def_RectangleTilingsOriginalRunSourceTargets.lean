-- Prove2me | Definitions.hex_9e.hex_f8.Def_RectangleTilingsOriginalRunSourceTargets
-- name    : RectangleTilingsOriginalRunSourceTargets
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:19:45.033396+00:00
-- url     : https://prove2.me/theorems/9ef812b1-f87b-5e3f-a5b4-fcd8d3dc8cfc
-- title:
--   RectangleTilingsOriginalRunSourceTargets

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
import Definitions.hex_d1.hex_20.Def_RectangleTilingsWholeClassLocalCodes
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover

/-!
# Literal original-run source targets determined by the complete finite key

The target uses the actual decoded owner pair and the selected relative
whole-class route. Normalization is proved from the physical route,
including source offset and interval start. Equality of retained tuple
lookups and actual candidate charts transports the entire source target.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}

def RunCandidateCoordinates.MatchesSelectedEdge (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N) (e : ChosenDirectedRunEdge data) : Prop :=
  c.kind = e.axis.succ ∧
    ((data.route e.axis e.active).owner e.fromIndex).translate c.source.lower = c.fromOwner ∧
    ((data.route e.axis e.active).owner e.toIndex).translate c.source.lower = c.toOwner ∧
    (data.route e.axis e.active).weight e.fromIndex e.toIndex ≠ 0 ∧
    NegativeOwnerAtZero e.axis c.fromOwner c.toOwner

theorem RunCandidateCoordinates.exists_selected_edge (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N) (h : c.IsChosenActiveEdge (some data)) :
    ∃ e : ChosenDirectedRunEdge data, c.MatchesSelectedEdge data e := by
  obtain ⟨_, _, i, hi, D, E, hk, hf, ht, hw, hn⟩ := h
  exact ⟨⟨i, hi, D, E⟩, hk, hf, ht, hw, hn⟩



def RunCandidateCoordinates.chosenSelectedEdge (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N) (h : c.IsChosenActiveEdge (some data)) :
    ChosenDirectedRunEdge data := (c.exists_selected_edge data h).choose

def relativeOriginalRunTarget (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (negative : Bool) (c : RunCandidateCoordinates R)
    (data : Option (WholeClassRunTuple P R M base h0 A window N)) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  match data with
  | none => 0
  | some data => if h : c.IsChosenActiveEdge (some data) then
      let e := c.chosenSelectedEdge data h
      faceOwnerCharge c.toOwner c.fromOwner H
        (projectedRunChargeMap P e.axis M (fun C hC => hM C hC e.axis)
          (c.source.lower e.axis + (data.route e.axis e.active).region.lower e.axis)
          (M * data.template.tails e.axis) (dvd_mul_right M _)
          (chargeShift (deleteAxisPalette P e.axis) (Fin.removeNth e.axis c.source.lower)
            (signedRunTransfer negative ((data.route e.axis e.active).weight e.fromIndex e.toIndex))))
    else 0





def originalRunCodeTarget (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  match decodeRunCandidateCoordinates R code with
  | none => 0
  | some c => relativeOriginalRunTarget hM negative c (selected c.sourcePhase c.rank x (p + c.source.lower)) H



def originalRunSourceTarget {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) : RectangleChargeRing P :=
  ∑ code ∈ chosenActiveRunRequests (reach := reach) F margin selected x p,
    originalRunCodeTarget selected hM negative x p code H



end

end ContinuousRectangleTilings



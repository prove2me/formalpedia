-- Prove2me | Definitions.hex_b0.hex_35.Def_RectangleTilingsActiveRunRequestIdentity
-- name    : RectangleTilingsActiveRunRequestIdentity
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:49:04.864984+00:00
-- url     : https://prove2.me/theorems/b035b0c8-e854-5766-a694-9db57d9f2c06
-- title:
--   RectangleTilingsActiveRunRequestIdentity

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
import Definitions.hex_08.hex_91.Def_RectangleTilingsChosenActiveRequestCompleteness
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Actual source readback and uniqueness of oriented request anchors

Decoding a genuine candidate recovers its actual canonical macro source.
A transverse face between positive boxes determines one negative-owner
anchor, preventing duplicate requests for the same directed chosen edge.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

def OrderedTransverseFace (i : Fin 4) (D E : HalfOpenLatticeBox 4) : Prop :=
  ∃ j : Fin 4, j ≠ i ∧ D.upper j=E.lower j ∧
    ∀ k ≠ j, max (D.lower k) (E.lower k) < min (D.upper k) (E.upper k)

theorem NegativeOwnerAtZero.anchor_cases {i : Fin 4} {D E : HalfOpenLatticeBox 4} (anchor : Site 4)
    (h : NegativeOwnerAtZero i (D.translate (-anchor)) (E.translate (-anchor))) :
    (anchor=D.lower ∧ OrderedTransverseFace i D E) ∨ (anchor=E.lower ∧ OrderedTransverseFace i E D) := by
  obtain ⟨j, hji, htangent, hface⟩ := h
  have htan (k : Fin 4) (hkj : k ≠ j) : max (D.lower k) (E.lower k) < min (D.upper k) (E.upper k) := by
    have h := htangent k hkj
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply] at h
    omega
  rcases hface with ⟨hface, hlow⟩ | ⟨hface, hlow⟩
  · left
    refine ⟨?_, j, hji, ?_, htan⟩
    · funext k
      have h := congrFun hlow k
      change -anchor k+D.lower k=0 at h
      omega
    · simp only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj] at hface
      exact hface
  · right
    refine ⟨?_, j, hji, ?_, ?_⟩
    · funext k
      have h := congrFun hlow k
      change -anchor k+E.lower k=0 at h
      omega
    · simp only [HalfOpenLatticeBox.translate, Pi.add_apply, add_right_inj] at hface
      exact hface
    · intro k hkj
      simpa only [max_comm, min_comm] using htan k hkj

theorem orderedTransverseFace_not_reverse {i : Fin 4} {D E : HalfOpenLatticeBox 4}
    (hD : ∀ j, D.lower j < D.upper j) (hE : ∀ j, E.lower j < E.upper j)
    (hface : OrderedTransverseFace i D E) : ¬OrderedTransverseFace i E D := by
  obtain ⟨j, _, hj, htangent⟩ := hface
  rintro ⟨k, _, hk, _⟩
  by_cases hkj : k=j
  · subst k
    have hDj := hD j
    have hEj := hE j
    omega
  · have h := htangent k hkj
    omega

theorem negative_owner_anchor_unique {i : Fin 4} {D E : HalfOpenLatticeBox 4}
    (hD : ∀ j, D.lower j < D.upper j) (hE : ∀ j, E.lower j < E.upper j) {p q : Site 4}
    (hp : NegativeOwnerAtZero i (D.translate (-p)) (E.translate (-p)))
    (hq : NegativeOwnerAtZero i (D.translate (-q)) (E.translate (-q))) : p=q := by
  rcases hp.anchor_cases p with ⟨hp, hface⟩ | ⟨hp, hface⟩
  · rcases hq.anchor_cases q with ⟨hq, _⟩ | ⟨hq, hreverse⟩
    · exact hp.trans hq.symm
    · exact (orderedTransverseFace_not_reverse hD hE hface hreverse).elim
  · rcases hq.anchor_cases q with ⟨hq, hreverse⟩ | ⟨hq, _⟩
    · exact (orderedTransverseFace_not_reverse hE hD hface hreverse).elim
    · exact hp.trans hq.symm



theorem actual_candidate_code_readback {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4) (margin : ℕ) (anchor : Site 4)
    {code : ℕ} (hc : code ∈ actualRunCandidateCodes F R reach margin x anchor) :
    ∃ label : AllPhaseIncomingRunLabel F x R reach margin anchor,
      allPhaseIncomingRunCode F x R reach margin anchor label=code ∧
      decodeRunCandidateCoordinates R code=some (actualIncomingRunCoordinates F x R margin anchor label) := by
  let label := actualRunCandidateCodeEmbedding F R margin x anchor ⟨code, hc⟩
  have he := actualRunCandidateCodeEmbedding_code F R margin x anchor ⟨code, hc⟩
  change allPhaseIncomingRunCode F x R reach margin anchor label=code at he
  refine ⟨label, he, ?_⟩
  rw [← he]
  exact decode_actual_incoming_run_code F x R margin anchor label

theorem decoded_candidate_source_is_canonical {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4) (margin : ℕ) (anchor : Site 4)
    {code : ℕ} (hc : code ∈ actualRunCandidateCodes F R reach margin x anchor)
    {c : RunCandidateCoordinates R} (hdecode : decodeRunCandidateCoordinates R code=some c) :
    (F.boxAt x (anchor+c.source.lower)).lower=anchor+c.source.lower ∧
      c.source=(F.boxAt x (anchor+c.source.lower)).translate (-anchor) := by
  obtain ⟨label, _, hlabel⟩ := actual_candidate_code_readback F x R margin anchor hc
  have he : c=actualIncomingRunCoordinates F x R margin anchor label := Option.some.inj (hdecode.symm.trans hlabel)
  cases he
  have href := nearbyAssignedBoxes_lower_reference F x 5 anchor label.2.1.1.property
  have hs : anchor+(-anchor+label.2.1.1.val.lower)=label.2.1.1.val.lower := by abel
  change (F.boxAt x (anchor+(-anchor+label.2.1.1.val.lower))).lower=anchor+(-anchor+label.2.1.1.val.lower) ∧
    label.2.1.1.val.translate (-anchor)=(F.boxAt x (anchor+(-anchor+label.2.1.1.val.lower))).translate (-anchor)
  rw [hs, href]
  exact ⟨rfl, rfl⟩

end ContinuousRectangleTilings



-- Prove2me | Definitions.hex_a8.hex_29.Def_RectangleTilingsRunRequestIdentity
-- name    : RectangleTilingsRunRequestIdentity
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:17:48.505004+00:00
-- url     : https://prove2.me/theorems/a8291386-6779-5e48-a666-18243f901060
-- title:
--   RectangleTilingsRunRequestIdentity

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
import Definitions.hex_2c.hex_d8.Def_RectangleTilingsActualJointPrivateSlots
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_dc.hex_a0.Def_RectangleTilingsCompactRequestIdentity
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_66.hex_35.Def_RectangleTilingsChosenCompactRequests
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_b0.hex_35.Def_RectangleTilingsActiveRunRequestIdentity
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_08.hex_91.Def_RectangleTilingsChosenActiveRequestCompleteness
import Definitions.hex_e3.hex_96.Def_RectangleTilingsActualMarkProfiles

/-!
# Uniqueness of actual selected original run requests

Equal physical source, source phase, class rank, axis and directed owner
pair determine the request anchor and numerical code. Actual candidate
decoding supplies positive owner boxes; the negative-face predicate fixes
their unique anchor. No request-count premise replaces this identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem decoded_candidate_toOwner_is_assigned {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (R : Box 4)
    (margin : ℕ) (anchor : Site 4) {code : ℕ}
    (hc : code ∈ actualRunCandidateCodes F R reach margin x anchor)
    {c : RunCandidateCoordinates R} (hdecode : decodeRunCandidateCoordinates R code = some c) :
    ∃ w, F.boxAt x w = c.toOwner.translate anchor := by
  obtain ⟨label, _, hlabel⟩ := actual_candidate_code_readback F x R margin anchor hc
  have he : c = actualIncomingRunCoordinates F x R margin anchor label := Option.some.inj (hdecode.symm.trans hlabel)
  cases he
  have hr := actualWitnessChart_real (F.boxAt x) R label.1 reach
    (ownerProfileOrigins (actualOwnerIndexDomain F x R label.1 label.2.1.1.val.lower)) label.2.2.property
  change ∃ w, F.boxAt x w = (label.2.2.val.translate (-anchor)).translate anchor
  rw [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero]
  exact hr

theorem chosen_active_coordinates_negative_owner
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (anchor : Site 4) {code : ℕ}
    (hc : code ∈ chosenActiveRunRequests (reach := reach) F margin selected x anchor)
    {c : RunCandidateCoordinates R} (hdecode : decodeRunCandidateCoordinates R code = some c) :
    ∃ run : Fin 4, c.kind = run.succ ∧ NegativeOwnerAtZero run c.fromOwner c.toOwner := by
  obtain ⟨_, c', hc', hedge⟩ := (mem_chosenActiveRunRequests_iff F margin selected x anchor code).mp hc
  have he : c' = c := Option.some.inj (hc'.symm.trans hdecode)
  subst c'
  cases hs : selected c.sourcePhase c.rank x (anchor + c.source.lower) with
  | none => simp only [hs, RunCandidateCoordinates.IsChosenActiveEdge] at hedge
  | some data =>
    rw [hs] at hedge
    obtain ⟨_, _, run, _, _, _, hk, _, _, _, hn⟩ := hedge
    exact ⟨run, hk, hn⟩

theorem chosen_active_request_unique_of_descriptor
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    {p q : Site 4} {a b : ℕ}
    (ha : a ∈ chosenActiveRunRequests (reach := reach) F margin selected x p)
    (hb : b ∈ chosenActiveRunRequests (reach := reach) F margin selected x q)
    {c e : RunCandidateCoordinates R}
    (hca : decodeRunCandidateCoordinates R a = some c) (hcb : decodeRunCandidateCoordinates R b = some e)
    (hsource : p + c.source.lower = q + e.source.lower)
    (hphase : c.sourcePhase = e.sourcePhase) (hrank : c.rank = e.rank) (hkind : c.kind = e.kind)
    (hfrom : c.fromOwner.translate p = e.fromOwner.translate q)
    (hto : c.toOwner.translate p = e.toOwner.translate q) : p = q ∧ a = b := by
  have hacan := (mem_chosenActiveRunRequests_iff F margin selected x p a).mp ha |>.1
  have hbcan := (mem_chosenActiveRunRequests_iff F margin selected x q b).mp hb |>.1
  obtain ⟨run, hrun, hnegative⟩ := chosen_active_coordinates_negative_owner F x margin selected p ha hca
  obtain ⟨run', hrun', hnegative'⟩ := chosen_active_coordinates_negative_owner F x margin selected q hb hcb
  have haxis : run = run' := by
    apply Fin.ext
    have he := congrArg Fin.val (hrun.symm.trans (hkind.trans hrun'))
    change run.val + 1 = run'.val + 1 at he
    omega
  subst run'
  have hD := decoded_candidate_fromOwner_is_assigned F x R margin p hacan hca
  have hE := decoded_candidate_toOwner_is_assigned F x R margin p hacan hca
  have positive {D : HalfOpenLatticeBox 4} (hD : ∃ w, F.boxAt x w = D) : ∀ i, D.lower i < D.upper i := by
    obtain ⟨w, hw⟩ := hD
    intro i
    have h := (F.boxAt_width x w i).1
    rw [hw] at h
    have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
    omega
  have hnp : NegativeOwnerAtZero run ((c.fromOwner.translate p).translate (-p))
      ((c.toOwner.translate p).translate (-p)) := by
    simpa only [HalfOpenLatticeBox.translate_add, neg_add_cancel, HalfOpenLatticeBox.translate_zero] using hnegative
  have hnq : NegativeOwnerAtZero run ((c.fromOwner.translate p).translate (-q))
      ((c.toOwner.translate p).translate (-q)) := by
    simpa only [hfrom, hto, HalfOpenLatticeBox.translate_add, neg_add_cancel, HalfOpenLatticeBox.translate_zero]
      using hnegative'
  have hpq := negative_owner_anchor_unique (positive hD) (positive hE) hnp hnq
  subst q
  refine ⟨rfl, ?_⟩
  have hlower : c.source.lower = e.source.lower := add_left_cancel hsource
  have hsrca := (decoded_candidate_source_is_canonical F x R margin p hacan hca).2
  have hsrcb := (decoded_candidate_source_is_canonical F x R margin p hbcan hcb).2
  have hsrc : c.source = e.source := by rw [hsrca, hsrcb, hlower]
  have hph : c.phase = e.phase := by
    apply relativeRunPhase_injective R c.source.lower
    change c.sourcePhase = relativeRunPhase R e.phase c.source.lower
    rw [hlower]
    exact hphase
  exact actual_candidate_codes_eq_of_coordinates F x R margin p hacan hbcan hca hcb
    (runCandidateCoordinates_eq hph hsrc hrank
      (HalfOpenLatticeBox.translate_injective p hfrom) hkind (HalfOpenLatticeBox.translate_injective p hto))

end ContinuousRectangleTilings



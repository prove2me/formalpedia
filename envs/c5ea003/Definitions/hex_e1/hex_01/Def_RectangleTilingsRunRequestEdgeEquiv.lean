-- Prove2me | Definitions.hex_e1.hex_01.Def_RectangleTilingsRunRequestEdgeEquiv
-- name    : RectangleTilingsRunRequestEdgeEquiv
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:18:11.702743+00:00
-- url     : https://prove2.me/theorems/e101c9f0-c6c4-52ee-93a4-9eb0cda16d28
-- title:
--   RectangleTilingsRunRequestEdgeEquiv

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
import Definitions.hex_a8.hex_29.Def_RectangleTilingsRunRequestIdentity
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_96.hex_ca.Def_RectangleTilingsActualWholeClassSelection
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_08.hex_91.Def_RectangleTilingsChosenActiveRequestCompleteness
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_b0.hex_35.Def_RectangleTilingsActiveRunRequestIdentity

/-!
# Actual active requests correspond exactly to selected nonzero run edges

The edge index stores its whole-class selector output and exact directed
owner indices. Descriptor uniqueness and active-request completeness give
an equivalence, retaining source, phase, joint rank, axis and both owners.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure SelectedNonzeroRunEdgeIndex {nearFactor gap : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4) where
  source : Site 4
  phase : Offset R
  rank : JointRankCode
  data : WholeClassRunTuple P R M base h0 A window N
  canonical : (F.boxAt x source).lower = source
  selected_eq : selected phase rank x source = some data
  edge : ChosenDirectedRunEdge data
  nonzero : (data.route edge.axis edge.active).weight edge.fromIndex edge.toIndex ≠ 0

def SelectedNonzeroRunEdgeIndex.key
    {nearFactor gap : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {selected : WholeClassSelectorFamily P R M base h0 A window N}
    {x : FreeBinaryShift 4} (e : SelectedNonzeroRunEdgeIndex F selected x) :=
  (e.source, e.phase, e.rank, chosenDirectedEdgeDescriptor e.data e.source e.edge)

theorem SelectedNonzeroRunEdgeIndex.key_injective
    {nearFactor gap : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {selected : WholeClassSelectorFamily P R M base h0 A window N}
    {x : FreeBinaryShift 4} : Function.Injective (@SelectedNonzeroRunEdgeIndex.key nearFactor gap P R M base h0 A window N F selected x) := by
  rintro ⟨s, p, r, data, hc, hs, edge, hn⟩ ⟨s', p', r', data', hc', hs', edge', hn'⟩ he
  have hsource : s = s' := congrArg Prod.fst he
  have hphase : p = p' := congrArg (fun k => k.2.1) he
  have hrank : r = r' := congrArg (fun k => k.2.2.1) he
  subst s'
  subst p'
  subst r'
  have hdata : data = data' := Option.some.inj (hs.symm.trans hs')
  subst data'
  have hedge : edge = edge' := chosenDirectedEdgeDescriptor_injective data s (congrArg (fun k => k.2.2.2) he)
  subst edge'
  rfl

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4)

abbrev ChosenOriginalRunRequestIndex := Σ p : Site 4, ↥(chosenActiveRunRequests (reach := reach) F margin selected x p)

def ActiveRunRequestRepresentsEdge (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x)
    (e : SelectedNonzeroRunEdgeIndex F selected x) : Prop :=
  ∃ c : RunCandidateCoordinates R, decodeRunCandidateCoordinates R r.2.val = some c ∧
    e.source = r.1 + c.source.lower ∧ e.phase = c.sourcePhase ∧ e.rank = c.rank ∧
    chosenDirectedEdgeDescriptor e.data e.source e.edge =
      (c.kind, c.fromOwner.translate r.1, c.toOwner.translate r.1)

theorem activeRunRequestRepresentsEdge_right_unique
    {r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x}
    {e f : SelectedNonzeroRunEdgeIndex F selected x}
    (he : ActiveRunRequestRepresentsEdge F margin selected x r e)
    (hf : ActiveRunRequestRepresentsEdge F margin selected x r f) : e = f := by
  obtain ⟨c, hc, hs, hp, hr, hd⟩ := he
  obtain ⟨d, hdc, hds, hdp, hdr, hdd⟩ := hf
  have hcd : c = d := Option.some.inj (hc.symm.trans hdc)
  subst d
  apply SelectedNonzeroRunEdgeIndex.key_injective
  exact Prod.ext (hs.trans hds.symm)
    (Prod.ext (hp.trans hdp.symm) (Prod.ext (hr.trans hdr.symm) (hd.trans hdd.symm)))

theorem activeRunRequestRepresentsEdge_left_unique
    {r s : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x}
    {e : SelectedNonzeroRunEdgeIndex F selected x}
    (hr : ActiveRunRequestRepresentsEdge F margin selected x r e)
    (hs : ActiveRunRequestRepresentsEdge F margin selected x s e) : r = s := by
  obtain ⟨c, hc, hsrc, hp, hk, hd⟩ := hr
  obtain ⟨d, hdc, hds, hdp, hdk, hdd⟩ := hs
  have hdesc := hd.symm.trans hdd
  have huniq := chosen_active_request_unique_of_descriptor F x margin selected r.2.property s.2.property hc hdc
    (hsrc.symm.trans hds) (hp.symm.trans hdp) (hk.symm.trans hdk)
    (congrArg Prod.fst hdesc) (congrArg (fun k => k.2.1) hdesc) (congrArg (fun k => k.2.2) hdesc)
  rcases r with ⟨p, a⟩
  rcases s with ⟨q, b⟩
  have hpq : p = q := huniq.1
  subst q
  have hab : a = b := Subtype.ext huniq.2
  cases hab
  rfl

theorem activeRequest_has_selected_nonzero_edge
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x) :
    ∃ e : SelectedNonzeroRunEdgeIndex F selected x, ActiveRunRequestRepresentsEdge F margin selected x r e := by
  obtain ⟨c, data, hc, hsel, _, hedge⟩ :=
    chosenActiveRunRequests_actual_readback F margin hexcl selected hvalid x r.1 r.2.property
  obtain ⟨_, _, i, hi, D, E, hkind, hfrom, hto, hnonzero, _⟩ := hedge
  have hcandidate := (mem_chosenActiveRunRequests_iff F margin selected x r.1 r.2.val).mp r.2.property |>.1
  have hcanonical := (decoded_candidate_source_is_canonical F x R margin r.1 hcandidate hc).1
  let e : SelectedNonzeroRunEdgeIndex F selected x :=
    ⟨r.1 + c.source.lower, c.sourcePhase, c.rank, data, hcanonical, hsel, ⟨i, hi, D, E⟩, hnonzero⟩
  refine ⟨e, c, hc, rfl, rfl, rfl, ?_⟩
  apply Prod.ext hkind.symm
  apply Prod.ext
  · change ((data.route i hi).owner D).translate (r.1 + c.source.lower) = c.fromOwner.translate r.1
    rw [← hfrom, HalfOpenLatticeBox.translate_add]
  · change ((data.route i hi).owner E).translate (r.1 + c.source.lower) = c.toOwner.translate r.1
    rw [← hto, HalfOpenLatticeBox.translate_add]

theorem selected_nonzero_edge_has_activeRequest
    {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (e : SelectedNonzeroRunEdgeIndex F selected x) :
    ∃ r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x,
      ActiveRunRequestRepresentsEdge F margin selected x r e := by
  have hv := hvalid e.phase e.rank x e.source
  rw [e.selected_eq] at hv
  have hsel : selected e.data.phase e.data.rank x e.source = some e.data := by
    rw [hv.2.1, hv.2.2]
    exact e.selected_eq
  obtain ⟨target, _, code, hcode, c, hdecode, hsource, hphase, hrank, hkind, hfrom, hto⟩ :=
    e.data.nonzero_edge_has_active_request F margin hexcl hmesh hreach hscale selected x e.source
      e.canonical hv.1 hsel e.edge.axis e.edge.active e.edge.fromIndex e.edge.toIndex e.nonzero
  let anchor := (((e.data.route e.edge.axis e.edge.active).owner target).translate e.source).lower
  let r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x := ⟨anchor, ⟨code, hcode⟩⟩
  refine ⟨r, c, hdecode, ?_, (hphase.trans hv.2.1).symm, (hrank.trans hv.2.2).symm, ?_⟩
  · change e.source = anchor + c.source.lower
    rw [hsource]
    dsimp only [anchor]
    abel
  · change (e.edge.axis.succ,
      ((e.data.route e.edge.axis e.edge.active).owner e.edge.fromIndex).translate e.source,
      ((e.data.route e.edge.axis e.edge.active).owner e.edge.toIndex).translate e.source) =
        (c.kind, c.fromOwner.translate anchor, c.toOwner.translate anchor)
    rw [hkind, hfrom, hto]
    dsimp only [anchor]
    simp only [HalfOpenLatticeBox.translate_add, add_neg_cancel_left]

def runRequestEquivSelectedNonzeroEdge {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p)) :
    ChosenOriginalRunRequestIndex (reach := reach) F margin selected x ≃ SelectedNonzeroRunEdgeIndex F selected x := by
  let f := fun r => (activeRequest_has_selected_nonzero_edge F margin selected x hexcl hvalid r).choose
  have hrep (r) : ActiveRunRequestRepresentsEdge F margin selected x r (f r) :=
    (activeRequest_has_selected_nonzero_edge F margin selected x hexcl hvalid r).choose_spec
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro r s he
    exact activeRunRequestRepresentsEdge_left_unique F margin selected x (hrep r) (he.symm ▸ hrep s)
  · intro e
    obtain ⟨r, hr⟩ := selected_nonzero_edge_has_activeRequest F margin selected x hexcl hmesh hreach hscale hvalid e
    exact ⟨r, activeRunRequestRepresentsEdge_right_unique F margin selected x (hrep r) hr⟩

end

end ContinuousRectangleTilings



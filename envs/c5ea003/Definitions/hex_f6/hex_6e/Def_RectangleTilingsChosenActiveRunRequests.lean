-- Prove2me | Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
-- name    : RectangleTilingsChosenActiveRunRequests
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:32:31.072486+00:00
-- url     : https://prove2.me/theorems/f66eca2c-5d26-5418-83fb-4258be901fb3
-- title:
--   RectangleTilingsChosenActiveRunRequests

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
import Definitions.hex_1f.hex_7e.Def_RectangleTilingsChosenRunCandidateLabels
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_96.hex_ca.Def_RectangleTilingsActualWholeClassSelection
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests

/-!
# Actual active requests read back from the full candidate descriptor

A numerical candidate code fixes its relative macro source, relative
phase, joint class rank, axis and both directed owner slots. It tests the
coherent whole-class selector at that source. Activity is a literal
nonzero chosen edge with the target at the oriented negative owner.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

abbrev JointRankCode := (Fin 4 → ℕ) × (Fin 4 → ℕ)

structure RunCandidateCoordinates (R : Box 4) where
  phase : Offset R
  source : HalfOpenLatticeBox 4
  rank : JointRankCode
  fromOwner : HalfOpenLatticeBox 4
  kind : Fin 5
  toOwner : HalfOpenLatticeBox 4

def boxOfEndpointPair (p : Site 4 × Site 4) : HalfOpenLatticeBox 4 := ⟨p.1, p.2⟩

def runCandidateCoordinatesOfDescriptor (R : Box 4) (d : Offset R × ActualRunRelativeDescriptor 4) : RunCandidateCoordinates R :=
  ⟨d.1, boxOfEndpointPair d.2.1, d.2.2.1, boxOfEndpointPair d.2.2.2.1, d.2.2.2.2.1,
    boxOfEndpointPair d.2.2.2.2.2⟩

def decodeRunCandidateCoordinates (R : Box 4) (code : ℕ) : Option (RunCandidateCoordinates R) :=
  ((Encodable.decode code) : Option (Offset R × ActualRunRelativeDescriptor 4)).map (runCandidateCoordinatesOfDescriptor R)

def RunCandidateCoordinates.sourcePhase {R : Box 4} (c : RunCandidateCoordinates R) : Offset R :=
  relativeRunPhase R c.phase c.source.lower

def NegativeOwnerAtZero (i : Fin 4) (D E : HalfOpenLatticeBox 4) : Prop :=
  ∃ j : Fin 4, j ≠ i ∧
    (∀ k ≠ j, max (D.lower k) (E.lower k) < min (D.upper k) (E.upper k)) ∧
    ((D.upper j=E.lower j ∧ D.lower=0) ∨ (E.upper j=D.lower j ∧ E.lower=0))

def RunCandidateCoordinates.IsChosenActiveEdge {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (c : RunCandidateCoordinates R) : Option (WholeClassRunTuple P R M base h0 A window N) → Prop
  | none => False
  | some data => data.phase=c.sourcePhase ∧ data.rank=c.rank ∧
      ∃ i : Fin 4, ∃ hi : data.template.tails i ≠ 0,
      ∃ D E : Fin (data.route i hi).count,
        c.kind=i.succ ∧ ((data.route i hi).owner D).translate c.source.lower=c.fromOwner ∧
        ((data.route i hi).owner E).translate c.source.lower=c.toOwner ∧
        (data.route i hi).weight D E ≠ 0 ∧ NegativeOwnerAtZero i c.fromOwner c.toOwner

abbrev WholeClassSelectorFamily (P : Finset (Box 4)) (R : Box 4) (M base h0 A window N : ℕ) :=
  Offset R → JointRankCode → FreeBinaryShift 4 → Site 4 → Option (WholeClassRunTuple P R M base h0 A window N)

def chosenActiveRunTest {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4) (anchor : Site 4) (code : ℕ) : Bool :=
  match decodeRunCandidateCoordinates R code with
  | none => false
  | some c => decide (c.IsChosenActiveEdge (selected c.sourcePhase c.rank x (anchor+c.source.lower)))







def chosenActiveRunRequests {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4) (anchor : Site 4) : Finset ℕ :=
  (actualRunCandidateCodes F R reach margin x anchor).filter (fun code => chosenActiveRunTest selected x anchor code=true)











theorem mem_chosenActiveRunRequests_iff {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ) (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (anchor : Site 4) (code : ℕ) :
    code ∈ chosenActiveRunRequests (reach:=reach) F margin selected x anchor ↔
      code ∈ actualRunCandidateCodes F R reach margin x anchor ∧ ∃ c,
        decodeRunCandidateCoordinates R code=some c ∧
        c.IsChosenActiveEdge (selected c.sourcePhase c.rank x (anchor+c.source.lower)) := by
  rw [chosenActiveRunRequests, Finset.mem_filter]
  apply and_congr Iff.rfl
  cases hc : decodeRunCandidateCoordinates R code <;> simp only [chosenActiveRunTest, hc]
  · simp
  · simp

def actualWholeClassSelectorFamily {nearFactor gap meshBound reach M base h0 A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (P : Finset (Box 4)) (R : Box 4) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (h0pos : 0 < h0) (hMpos : 0 < M) (hminmesh : ∀ j, h0 ≤ (R j : ℕ))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hmeshBase : 2*meshBound ≤ base) (hreach : 2*meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A*F.scale)
    (hP : TwoAxisCondition P) (original : ↥P)
    (hAR : ∀ j, (original.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) :
    WholeClassSelectorFamily P R M base h0 A (reach+5*F.scale) (actualCoarseChartBound 4 (4+A)) :=
  fun phase rank => (exists_actual_coherent_whole_class_selection F P R margin hexcl h0pos hMpos hminmesh
    hmesh hmeshBase hreach hscale hreachScale hP original hAR hM phase rank).choose



theorem chosenActiveRunRequests_actual_readback {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (anchor : Site 4) {code : ℕ}
    (hcode : code ∈ chosenActiveRunRequests (reach:=reach) F margin selected x anchor) :
    ∃ c : RunCandidateCoordinates R, ∃ data : WholeClassRunTuple P R M base h0 A window N,
      decodeRunCandidateCoordinates R code=some c ∧ selected c.sourcePhase c.rank x (anchor+c.source.lower)=some data ∧
      data.IsRealized F margin hexcl x (anchor+c.source.lower) ∧ c.IsChosenActiveEdge (some data) := by
  obtain ⟨_, c, hc, hedge⟩ := (mem_chosenActiveRunRequests_iff F margin selected x anchor code).mp hcode
  cases hs : selected c.sourcePhase c.rank x (anchor+c.source.lower) with
  | none => simp only [hs, RunCandidateCoordinates.IsChosenActiveEdge] at hedge
  | some data =>
    have hv := hvalid c.sourcePhase c.rank x (anchor+c.source.lower)
    rw [hs] at hv
    exact ⟨c, data, hc, hs, hv.1, by simpa only [hs] using hedge⟩

structure ChosenDirectedRunEdge {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) where
  axis : Fin 4
  active : data.template.tails axis ≠ 0
  fromIndex : Fin (data.route axis active).count
  toIndex : Fin (data.route axis active).count

def chosenDirectedEdgeDescriptor {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (source : Site 4) (e : ChosenDirectedRunEdge data) :
    Fin 5 × (HalfOpenLatticeBox 4 × HalfOpenLatticeBox 4) :=
  (e.axis.succ, ((data.route e.axis e.active).owner e.fromIndex).translate source,
    ((data.route e.axis e.active).owner e.toIndex).translate source)

theorem chosenDirectedEdgeDescriptor_injective {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (source : Site 4) :
    Function.Injective (chosenDirectedEdgeDescriptor data source) := by
  rintro ⟨i, hi, D, E⟩ ⟨j, hj, D', E'⟩ he
  have hij : i=j := by
    apply Fin.ext
    have h := congrArg (fun z : Fin 5 × (HalfOpenLatticeBox 4 × HalfOpenLatticeBox 4) => z.1.val) he
    change i.val+1=j.val+1 at h
    omega
  cases hij
  have hproof : hi=hj := Subsingleton.elim _ _
  cases hproof
  have hD : D=D' := (data.route i hi).owner_injective
    (HalfOpenLatticeBox.translate_injective source (congrArg (fun z => z.2.1) he))
  have hE : E=E' := (data.route i hi).owner_injective
    (HalfOpenLatticeBox.translate_injective source (congrArg (fun z => z.2.2) he))
  cases hD
  cases hE
  rfl

end ContinuousRectangleTilings



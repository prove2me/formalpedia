-- Prove2me | Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
-- name    : RectangleTilingsActualRunRequests
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:22:27.472488+00:00
-- url     : https://prove2.me/theorems/5ed4a5dc-ee86-5384-a128-1edfd5c4a301
-- title:
--   RectangleTilingsActualRunRequests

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
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition

/-!
# Relative actual coarse charts and coherent local request selection

The actual coarse boxes in a fixed physical window have a finite relative
code. The code is locally constant and invariant under joint translation
of the input and its anchor. Choices made once per realized code therefore
inherit both properties, provided their validity depends on that code.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

abbrev RelativeBoxCode (d H : ℕ) := (Fin d → Fin (2 * H + 1)) × (Fin d → Fin (2 * H + 1))

def decodeRelativeBox {d H : ℕ} (c : RelativeBoxCode d H) : HalfOpenLatticeBox d :=
  ⟨fun i => ((c.1 i).val : ℤ) - (H : ℤ), fun i => ((c.2 i).val : ℤ) - (H : ℤ)⟩

theorem decodeRelativeBox_injective {d H : ℕ} : Function.Injective (@decodeRelativeBox d H) := by
  intro c e h
  apply Prod.ext
  · funext i
    apply Fin.ext
    have he := congrArg (fun B : HalfOpenLatticeBox d => B.lower i) h
    change ((c.1 i).val : ℤ) - (H : ℤ) = ((e.1 i).val : ℤ) - (H : ℤ) at he
    omega
  · funext i
    apply Fin.ext
    have he := congrArg (fun B : HalfOpenLatticeBox d => B.upper i) h
    change ((c.2 i).val : ℤ) - (H : ℤ) = ((e.2 i).val : ℤ) - (H : ℤ) at he
    omega

def encodeRelativeBox {d : ℕ} (H : ℕ) (B : HalfOpenLatticeBox d)
    (hlower : ∀ i, -(H : ℤ) ≤ B.lower i ∧ B.lower i ≤ (H : ℤ))
    (hupper : ∀ i, -(H : ℤ) ≤ B.upper i ∧ B.upper i ≤ (H : ℤ)) : RelativeBoxCode d H :=
  (fun i => ⟨(B.lower i + (H : ℤ)).toNat, by have hi := hlower i; omega⟩,
    fun i => ⟨(B.upper i + (H : ℤ)).toNat, by have hi := hupper i; omega⟩)

theorem decode_encodeRelativeBox {d : ℕ} (H : ℕ) (B : HalfOpenLatticeBox d)
    (hlower : ∀ i, -(H : ℤ) ≤ B.lower i ∧ B.lower i ≤ (H : ℤ))
    (hupper : ∀ i, -(H : ℤ) ≤ B.upper i ∧ B.upper i ≤ (H : ℤ)) :
    decodeRelativeBox (encodeRelativeBox H B hlower hupper) = B := by
  apply HalfOpenLatticeBox.ext
  · funext i
    have hi := hlower i
    change (((B.lower i + (H : ℤ)).toNat : ℕ) : ℤ) - (H : ℤ) = B.lower i
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  · funext i
    have hi := hupper i
    change (((B.upper i + (H : ℤ)).toNat : ℕ) : ℤ) - (H : ℤ) = B.upper i
    rw [Int.toNat_of_nonneg (by omega)]
    omega

def normalizedCoarseBox {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (anchor delta : Site d) : HalfOpenLatticeBox d :=
  (F.boxAt x (anchor + delta)).translate (-anchor)

theorem normalizedCoarseBox_bounds {d nearFactor gap R : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (anchor : Site d)
    (delta : ↥(latticeCube d R)) :
    (∀ i, -((R + 3 * F.scale : ℕ) : ℤ) ≤ (normalizedCoarseBox F x anchor delta.val).lower i ∧
      (normalizedCoarseBox F x anchor delta.val).lower i ≤ ((R + 3 * F.scale : ℕ) : ℤ)) ∧
    (∀ i, -((R + 3 * F.scale : ℕ) : ℤ) ≤ (normalizedCoarseBox F x anchor delta.val).upper i ∧
      (normalizedCoarseBox F x anchor delta.val).upper i ≤ ((R + 3 * F.scale : ℕ) : ℤ)) := by
  have hd (i : Fin d) := abs_le.mp ((mem_latticeCube delta.val).mp delta.property i)
  have hc (i : Fin d) := F.boxAt_contains x (anchor + delta.val) i
  have hw (i : Fin d) := (F.boxAt_width x (anchor + delta.val) i).2
  constructor <;> intro i <;> have hdi := hd i <;> have hci := hc i <;> have hwi := hw i
  all_goals
    simp only [normalizedCoarseBox, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
    simp only [Pi.add_apply] at hci
    push_cast at hwi ⊢
    constructor <;> omega

abbrev NormalizedCoarseChartCode (d R H : ℕ) := ↥(latticeCube d R) → RelativeBoxCode d H

def normalizedCoarseChartCode {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (R : ℕ) (x : FreeBinaryShift d) (anchor : Site d) :
    NormalizedCoarseChartCode d R (R + 3 * F.scale) :=
  fun delta => encodeRelativeBox (R + 3 * F.scale) (normalizedCoarseBox F x anchor delta.val)
    (normalizedCoarseBox_bounds F x anchor delta).1 (normalizedCoarseBox_bounds F x anchor delta).2

theorem normalizedCoarseChartCode_decodes {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : ℕ) (x : FreeBinaryShift d) (anchor : Site d)
    (delta : ↥(latticeCube d R)) :
    decodeRelativeBox (normalizedCoarseChartCode F R x anchor delta) = normalizedCoarseBox F x anchor delta.val :=
  decode_encodeRelativeBox _ _ _ _

theorem normalizedCoarseChartCode_isLocallyConstant {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : ℕ) (anchor : Site d) :
    IsLocallyConstant (fun x => normalizedCoarseChartCode F R x anchor) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h (delta : ↥(latticeCube d R)) : ∀ᶠ y in 𝓝 x,
      F.boxAt y (anchor + delta.val) = F.boxAt x (anchor + delta.val) :=
    ((IsLocallyConstant.iff_continuous _).mpr (F.continuous_boxAt _)).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr h] with y hy
  funext delta
  apply decodeRelativeBox_injective
  rw [normalizedCoarseChartCode_decodes, normalizedCoarseChartCode_decodes]
  unfold normalizedCoarseBox
  rw [hy delta]

theorem normalizedCoarseChartCode_translate {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : ℕ) (g : Site d) (x : FreeBinaryShift d) (anchor : Site d) :
    normalizedCoarseChartCode F R (shiftFree g x) (g + anchor) = normalizedCoarseChartCode F R x anchor := by
  funext delta
  apply decodeRelativeBox_injective
  rw [normalizedCoarseChartCode_decodes, normalizedCoarseChartCode_decodes]
  unfold normalizedCoarseBox
  rw [show g + anchor + delta.val = g + (anchor + delta.val) by abel, F.boxAt_translate]
  apply HalfOpenLatticeBox.ext <;> funext i
  all_goals simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]; omega

/-- Choose a relative output once for each realized actual chart code.
The congruence hypothesis states precisely the remaining locality
obligation for a proposed request/metadata construction. -/
theorem exists_coherent_relative_chart_selection {d nearFactor gap : ℕ} {Y : Type*}
    (F : RegulatedFaceFamily d nearFactor gap) (R : ℕ)
    (Valid : FreeBinaryShift d → Site d → Y → Prop)
    (hexists : ∀ x p, ∃ y, Valid x p y)
    (hcongr : ∀ x p x' p', normalizedCoarseChartCode F R x p = normalizedCoarseChartCode F R x' p' →
      ∀ y, Valid x p y ↔ Valid x' p' y) :
    ∃ selected : FreeBinaryShift d → Site d → Y,
      (∀ x p, Valid x p (selected x p)) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g + p) = selected x p) ∧
      ∃ catalogue : Finset Y, ∀ x p, selected x p ∈ catalogue := by
  classical
  let realized := {c : NormalizedCoarseChartCode d R (R + 3 * F.scale) //
    ∃ x p, normalizedCoarseChartCode F R x p = c}
  have hvalid (c : realized) : ∃ y, ∀ x p, normalizedCoarseChartCode F R x p = c.val → Valid x p y := by
    obtain ⟨x, p, hxp⟩ := c.property
    obtain ⟨y, hy⟩ := hexists x p
    exact ⟨y, fun x' p' he => (hcongr x p x' p' (hxp.trans he.symm) y).mp hy⟩
  choose choice hchoice using hvalid
  let code (x : FreeBinaryShift d) (p : Site d) : realized :=
    ⟨normalizedCoarseChartCode F R x p, x, p, rfl⟩
  have hlocal (p : Site d) : IsLocallyConstant (fun x => code x p) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [(normalizedCoarseChartCode_isLocallyConstant F R p).eventually_eq x] with y hy
    exact Subtype.ext hy
  refine ⟨fun x p => choice (code x p), ?_, ?_, ?_, ?_⟩
  · intro x p
    exact hchoice (code x p) x p rfl
  · intro p
    exact (hlocal p).comp choice
  · intro g x p
    exact congrArg choice (Subtype.ext (normalizedCoarseChartCode_translate F R g x p))
  · refine ⟨Finset.univ.image choice, fun x p => Finset.mem_image.mpr ⟨code x p, Finset.mem_univ _, rfl⟩⟩

def relativeBoxEndpoints {d : ℕ} (anchor : Site d) (B : HalfOpenLatticeBox d) : Site d × Site d :=
  (B.lower - anchor, B.upper - anchor)



abbrev ActualRunRelativeDescriptor (d : ℕ) :=
  (Site d × Site d) × ((Fin d → ℕ) × (Fin d → ℕ)) × (Site d × Site d) × Fin (d + 1) × (Site d × Site d)

/-- Source owner, joint class ranks, the two literal owner slots and the
core/run kind, all in coordinates relative to the target anchor. -/
def incomingRunRelativeDescriptor {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d)
    (label : IncomingRunTransferLabel F x R phase reach margin target) : ActualRunRelativeDescriptor d :=
  (relativeBoxEndpoints target label.1.1.val,
    ((fun i => (label.1.2.1.val.1 i).val), fun i => (label.1.2.1.val.2 i).val),
    relativeBoxEndpoints target label.1.2.2.1.val, label.1.2.2.2,
    relativeBoxEndpoints target label.2.val)





































/-- A phase is recorded modulo the mesh relative to the request anchor.
Absolute phase labels would fail to transport with the physical input. -/
def relativeRunPhase {d : ℕ} (R : Box d) (phase : Offset R) (anchor : Site d) : Offset R :=
  fun i => ⟨((offsetVector phase i - anchor i) % (R i : ℤ)).toNat, by
    have hp : (0 : ℤ) < (R i : ℤ) := by exact_mod_cast (R i).property
    have hnonneg := Int.emod_nonneg (offsetVector phase i - anchor i) hp.ne'
    have hlt := Int.emod_lt_of_pos (offsetVector phase i - anchor i) hp
    omega⟩

theorem relativeRunPhase_coord {d : ℕ} (R : Box d) (phase : Offset R) (anchor : Site d) (i : Fin d) :
    (relativeRunPhase R phase anchor i).val = ((offsetVector phase i - anchor i) % (R i : ℤ)).toNat := rfl

theorem relativeRunPhase_cast {d : ℕ} (R : Box d) (phase : Offset R) (anchor : Site d) (i : Fin d) :
    ((relativeRunPhase R phase anchor i).val : ℤ) = (offsetVector phase i - anchor i) % (R i : ℤ) := by
  rw [relativeRunPhase_coord, Int.toNat_of_nonneg]
  exact Int.emod_nonneg _ (by exact_mod_cast (R i).property.ne')

theorem relativeRunPhase_injective {d : ℕ} (R : Box d) (anchor : Site d) :
    Function.Injective (fun phase => relativeRunPhase R phase anchor) := by
  intro phase phase' he
  funext i
  apply Fin.ext
  have hi := congrArg (fun f : Offset R => ((f i).val : ℤ)) he
  change ((relativeRunPhase R phase anchor i).val : ℤ) = ((relativeRunPhase R phase' anchor i).val : ℤ) at hi
  rw [relativeRunPhase_cast, relativeRunPhase_cast] at hi
  have hm : offsetVector phase i - anchor i ≡ offsetVector phase' i - anchor i [ZMOD (R i : ℤ)] := hi
  have hm' : offsetVector phase i ≡ offsetVector phase' i [ZMOD (R i : ℤ)] := by
    simpa only [sub_add_cancel] using hm.add_right (anchor i)
  change offsetVector phase i % (R i : ℤ) = offsetVector phase' i % (R i : ℤ) at hm'
  have hlt : offsetVector phase i < (R i : ℤ) := by
    change ((phase i).val : ℤ) < (R i : ℤ)
    exact_mod_cast (phase i).isLt
  have hlt' : offsetVector phase' i < (R i : ℤ) := by
    change ((phase' i).val : ℤ) < (R i : ℤ)
    exact_mod_cast (phase' i).isLt
  have hnonneg : (0 : ℤ) ≤ offsetVector phase i := Int.natCast_nonneg _
  have hnonneg' : (0 : ℤ) ≤ offsetVector phase' i := Int.natCast_nonneg _
  rw [Int.emod_eq_of_lt hnonneg hlt, Int.emod_eq_of_lt hnonneg' hlt'] at hm'
  change ((phase i).val : ℤ) = ((phase' i).val : ℤ) at hm'
  exact_mod_cast hm'

def translateRunPhase {d : ℕ} (R : Box d) (g : Site d) (phase : Offset R) : Offset R :=
  relativeRunPhase R phase (-g)

theorem translateRunPhase_cast {d : ℕ} (R : Box d) (g : Site d) (phase : Offset R) (i : Fin d) :
    offsetVector (translateRunPhase R g phase) i = (offsetVector phase i + g i) % (R i : ℤ) := by
  change ((relativeRunPhase R phase (-g) i).val : ℤ) = _
  rw [relativeRunPhase_cast]
  simp only [Pi.neg_apply, sub_neg_eq_add]

/-- Translating a phase also reindexes its cells by the Euclidean carry.
The equality is about the actual physical anchors, not just residues. -/
def translateRunIndexCarry {d : ℕ} (R : Box d) (g : Site d) (phase : Offset R) : Site d :=
  fun i => (offsetVector phase i + g i) / (R i : ℤ)

theorem periodicGridAnchor_translateRunPhase {d : ℕ} (R : Box d) (g k : Site d) (phase : Offset R) :
    periodicGridAnchor R (translateRunPhase R g phase) (k + translateRunIndexCarry R g phase) =
      g + periodicGridAnchor R phase k := by
  funext i
  change offsetVector (translateRunPhase R g phase) i +
      (k i + (offsetVector phase i + g i) / (R i : ℤ)) * (R i : ℤ) =
    g i + (offsetVector phase i + k i * (R i : ℤ))
  rw [translateRunPhase_cast]
  have h := Int.emod_add_mul_ediv (offsetVector phase i + g i) (R i : ℤ)
  nlinarith

theorem relativeRunPhase_translate {d : ℕ} (R : Box d) (g anchor : Site d) (phase : Offset R) :
    relativeRunPhase R (translateRunPhase R g phase) (g + anchor) = relativeRunPhase R phase anchor := by
  funext i
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [relativeRunPhase_cast, relativeRunPhase_cast]
  have ht : offsetVector (translateRunPhase R g phase) i ≡ offsetVector phase i + g i [ZMOD (R i : ℤ)] := by
    change (offsetVector (relativeRunPhase R phase (-g)) i) % (R i : ℤ) = _
    change ((relativeRunPhase R phase (-g) i).val : ℤ) % (R i : ℤ) = _
    rw [relativeRunPhase_cast]
    simp only [Pi.neg_apply, sub_neg_eq_add, Int.emod_emod]
  have hm := ht.sub (Int.ModEq.refl (g i + anchor i))
  rw [show offsetVector phase i + g i - (g i + anchor i) = offsetVector phase i - anchor i by omega] at hm
  exact hm.eq





abbrev AllPhaseIncomingRunLabel {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (reach margin : ℕ) (target : Site d) :=
  Σ phase : Offset R, IncomingRunTransferLabel F x R phase reach margin target

def allPhaseIncomingRunDescriptor {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (reach margin : ℕ) (target : Site d)
    (label : AllPhaseIncomingRunLabel F x R reach margin target) : Offset R × ActualRunRelativeDescriptor d :=
  (relativeRunPhase R label.1 target, incomingRunRelativeDescriptor F x R label.1 reach margin target label.2)



def allPhaseIncomingRunCode {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (reach margin : ℕ) (target : Site d)
    (label : AllPhaseIncomingRunLabel F x R reach margin target) : ℕ :=
  Encodable.encode (allPhaseIncomingRunDescriptor F x R reach margin target label)





def selectedAllPhaseRunCodes {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin : ℕ) (target : Site d)
    (active : AllPhaseIncomingRunLabel F x R reach margin target → Prop) : Finset ℕ :=
  (Finset.univ.filter active).image (allPhaseIncomingRunCode F x R reach margin target)

def selectedAllPhaseRunCodeEmbedding {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin : ℕ) (target : Site d)
    (active : AllPhaseIncomingRunLabel F x R reach margin target → Prop) :
    ↥(selectedAllPhaseRunCodes F x R reach margin target active) ↪ AllPhaseIncomingRunLabel F x R reach margin target where
  toFun c := (Finset.mem_image.mp c.property).choose
  inj' := by
    intro a b he
    apply Subtype.ext
    exact (Finset.mem_image.mp a.property).choose_spec.2.symm.trans
      ((congrArg (allPhaseIncomingRunCode F x R reach margin target) he).trans
        (Finset.mem_image.mp b.property).choose_spec.2)





end ContinuousRectangleTilings



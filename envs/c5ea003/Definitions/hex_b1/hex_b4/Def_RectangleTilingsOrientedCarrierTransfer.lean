-- Prove2me | Definitions.hex_b1.hex_b4.Def_RectangleTilingsOrientedCarrierTransfer
-- name    : RectangleTilingsOrientedCarrierTransfer
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:44:40.838026+00:00
-- url     : https://prove2.me/theorems/b1b45e83-760c-5919-93ce-6bd5cb5cf149
-- title:
--   RectangleTilingsOrientedCarrierTransfer

import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_22.hex_a3.Def_RectangleTilingsTransferReflection
import Definitions.hex_1c.hex_db.Def_RectangleTilingsContactCarrierTransfer
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_59.hex_79.Def_RectangleTilingsBottomCarrierTransfer
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_e4.hex_14.Def_RectangleTilingsDenseDispersalStages
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_d3.hex_2b.Def_RectangleTilingsMultiDenseContactGeometry
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_6e.hex_3a.Def_RectangleTilingsDenseDispersalPlan
import Definitions.hex_86.hex_ba.Def_RectangleTilingsCornerEscape
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_bb.hex_af.Def_RectangleTilingsMacroReflection

/-! Complete local carrier transfers in every reflected corner orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings.OrientedCarrierTransfer
open TypedParticle ParticleBoundaryStages ParticleRestGaps SparseDetours SparseDetourStages
open DenseDispersalPlan RealizedParticleReplacement MultiDenseTransferChain ParticleParking
open scoped Classical

structure Packet (sizes : Box 2) where
  origin : Site 2
  occupied : Finset (Offset sizes)
  height : Offset sizes → ℕ

def Packet.boundary {sizes : Box 2} (packet : Packet sizes) (a : ℕ) (ha : 0 < a) : Boundary a :=
  Boundary.macroSubset packet.origin a ha sizes packet.occupied packet.height

def Packet.carrier {sizes : Box 2} (packet : Packet sizes) (a : ℕ) : HalfOpenLatticeBox 2 :=
  macroGridBox packet.origin a sizes

def Packet.reflect {sizes : Box 2} (packet : Packet sizes) (a : ℕ) (axis : Fin 2) : Packet sizes where
  origin := reflectedMacroAnchor packet.origin a sizes axis 0
  occupied := packet.occupied.image (reflectedMacroOffset axis)
  height o := packet.height (reflectedMacroOffset axis o)

theorem Packet.reflect_card {sizes : Box 2} (packet : Packet sizes) (a : ℕ) (axis : Fin 2) :
    (packet.reflect a axis).occupied.card = packet.occupied.card :=
  Finset.card_image_of_injective _ (reflectedMacroOffset_involutive sizes axis).injective

theorem Packet.reflect_heights {sizes : Box 2} (packet : Packet sizes) (a lo hi : ℕ)
    (hh : ∀ o ∈ packet.occupied, lo ≤ packet.height o ∧ packet.height o < hi) (axis : Fin 2) :
    ∀ o ∈ (packet.reflect a axis).occupied,
      lo ≤ (packet.reflect a axis).height o ∧ (packet.reflect a axis).height o < hi := by
  intro o ho
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
  change lo ≤ packet.height (reflectedMacroOffset axis (reflectedMacroOffset axis p)) ∧
    packet.height (reflectedMacroOffset axis (reflectedMacroOffset axis p)) < hi
  rw [reflectedMacroOffset_involutive sizes axis p]
  exact hh p hp

theorem Packet.reflect_boundary {sizes : Box 2} (packet : Packet sizes) (a : ℕ) (ha : 0 < a) (axis : Fin 2) :
    ((packet.boundary a ha).reflect axis 0).Agrees ((packet.reflect a axis).boundary a ha) :=
  Boundary.macroSubset_reflect_agrees packet.origin a ha sizes packet.occupied packet.height axis 0

theorem Packet.reflect_carrier {sizes : Box 2} (packet : Packet sizes) (a : ℕ) (axis : Fin 2) :
    (packet.carrier a).reflect axis 0 = (packet.reflect a axis).carrier a :=
  macroGridBox_reflect packet.origin a sizes axis 0

structure ParkingProperties {a : ℕ} (M : ℕ+) (g S B : ℕ)
    (base : HalfOpenLatticeBox 2) (parked : Boundary a) : Prop where
  count : parked.anchors.card ≤ B
  heights : ∀ p ∈ parked.anchors, (M : ℕ) ≤ parked.height p ∧ parked.height p < 2 * (M : ℕ)
  margin : ∀ p ∈ parked.anchors, BoundaryMargin a g base p
  separated : ∀ p ∈ parked.anchors, ∀ q ∈ parked.anchors, p ≠ q →
    (square a p).SeparatedBy (square a q) (S : ℤ)

theorem ParkingProperties.of_agrees {a : ℕ} {M : ℕ+} {g S B : ℕ} {base : HalfOpenLatticeBox 2}
    {U V : Boundary a} (h : U.Agrees V) (hv : ParkingProperties M g S B base V) : ParkingProperties M g S B base U := by
  refine ⟨by rw [h.1]; exact hv.count, ?_, ?_, ?_⟩
  · intro p hp
    rw [h.2 p hp]
    exact hv.heights p (h.1 ▸ hp)
  · intro p hp; exact hv.margin p (h.1 ▸ hp)
  · intro p hp q hq hne; exact hv.separated p (h.1 ▸ hp) q (h.1 ▸ hq) hne

theorem ParkingProperties.reflect {a : ℕ} {M : ℕ+} {g S B : ℕ} {base : HalfOpenLatticeBox 2}
    {U : Boundary a} (h : ParkingProperties M g S B base U) (axis : Fin 2) :
    ParkingProperties M g S B (base.reflect axis 0) (U.reflect axis 0) :=
  ⟨by rw [Boundary.reflect_card]; exact h.count,
    U.reflect_height_bounds h.heights axis 0, U.reflect_margin h.margin axis 0,
    U.reflect_separated (S : ℤ) h.separated axis 0⟩

def escapeWidth (a M g S : ℕ) (sizes : Box 2) (j : Fin 2) : ℕ :=
  a * (sizes j : ℕ) + if j = 0 then max a S + a + M else g + a + M

theorem cornerWorkspace_width (p : Site 2) (a M g S : ℕ) (sizes : Box 2) (j : Fin 2) :
    (cornerEscapeWorkspace (macroGridBox p a sizes) a M g S).upper j -
      (cornerEscapeWorkspace (macroGridBox p a sizes) a M g S).lower j = (escapeWidth a M g S sizes j : ℤ) := by
  fin_cases j <;> simp [cornerEscapeWorkspace, macroGridBox, runGeometryBox, escapeWidth] <;> ring

theorem parking_properties {sizes : Box 2} {occupied : Finset (Offset sizes)} {p : Site 2}
    {a S C g N B₀ B : ℕ} {M : ℕ+} {E : PeelingOrder occupied (0 : Fin 2)}
    {K : ParkedTargets E p a (M : ℕ) S} {base : HalfOpenLatticeBox 2}
    (G : ContactCarrierTransfer.Geometry C E K base g N B₀) (ha : 0 < a) (height : Offset sizes → ℕ)
    (hh : ∀ o ∈ occupied, (M : ℕ) ≤ height o ∧ height o < 2 * (M : ℕ))
    (hcard : occupied.card ≤ B) : ParkingProperties M g S B base (parkedBoundary E K ha height occupied.card) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((parkedIndices occupied occupied.card).map _).card ≤ B
    rw [Finset.card_map, parkedIndices_card _ le_rfl]
    exact hcard
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    unfold parkedBoundary
    rw [Boundary.ofIndexed_height]
    exact hh (E.offset i) (E.enumeration i).property
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    exact G.parkedMargin i
  · intro p hp q hq hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    exact K.separated i j (fun he => hne (congrArg (parkingEmbedding E K ha) he))

/-- The work rectangle may be enlarged or clipped to actual outer
faces, provided its lower corner is the original carrier corner and
its two widths exceed the explicit allocation threshold. -/
theorem exists_corner_base_transfer_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} (packet : Packet sizes) (base : HalfOpenLatticeBox 2)
      (a g S B T₀ B₀ : ℕ) (ha : 0 < a), C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S →
      isolation (B + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) → packet.occupied.card ≤ B → a ≤ T₀ → a ≤ B₀ →
      (∀ j, escapeWidth a (M : ℕ) g S sizes j ≤ T₀) → (∀ j, a * (sizes j : ℕ) ≤ B₀) →
      (∀ o ∈ packet.occupied, (M : ℕ) ≤ packet.height o ∧ packet.height o < 2 * (M : ℕ)) → 0 < packet.occupied.card →
      (∀ j, base.lower j = packet.origin j) →
      (∀ j, ((max (BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a) (T₀ + g) : ℕ) : ℤ) ≤
        base.upper j - base.lower j) →
      ∃ T : BoundaryTransfer P M (a := a) base.finsetCells,
        T.dense.Agrees (packet.boundary a ha) ∧ (packet.carrier a).IsNestedIn base ∧
        ParkingProperties M g S B base T.sparse ∧ T.duration = packet.occupied.card * (28 * (M : ℕ)) ∧
        0 < T.duration ∧ T.duration ≤ B * (28 * (M : ℕ)) := by
  obtain ⟨C, hC, htransfer⟩ := ContactCarrierTransfer.exists_transfer_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM sizes packet base a g S B T₀ B₀ ha hCM hCa hg hgS hIso hCount haT haB hEscape hSize hh hn hLower hWork
  let W := max (BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a) (T₀ + g)
  let Q := cornerEscapeWorkspace (packet.carrier a) a (M : ℕ) g S
  have hWSN : T₀ + g ≤ W := Nat.le_max_right _ _
  have hWS : ((T₀ + g : ℕ) : ℤ) ≤ W := by exact_mod_cast hWSN
  have hQWidth (j : Fin 2) : Q.upper j - Q.lower j ≤ (T₀ : ℤ) := by
    change (cornerEscapeWorkspace (macroGridBox packet.origin a sizes) a (M : ℕ) g S).upper j -
      (cornerEscapeWorkspace (macroGridBox packet.origin a sizes) a (M : ℕ) g S).lower j ≤ (T₀ : ℤ)
    rw [cornerWorkspace_width]
    exact_mod_cast hEscape j
  have hOut (j : Fin 2) : Q.upper j + (g : ℤ) ≤ base.upper j := by
    have hq := hQWidth j
    change Q.upper j - packet.origin j ≤ (T₀ : ℤ) at hq
    have hw := hWork j
    rw [hLower j] at hw
    push_cast at hWS
    omega
  have hNest : (packet.carrier a).IsNestedIn Q :=
    ContactCarrierTransfer.carrier_nested_cornerWorkspace packet.origin a (M : ℕ) g S sizes
  have hCg : (C : ℤ) ≤ g := by exact_mod_cast (show C ≤ g by omega)
  have hContact : AmbientContact C base (packet.carrier a) := by
    refine ⟨?_, fun j => Or.inl (hLower j).symm, ?_⟩
    · intro j
      have h := hNest j
      have ho := hOut j
      have hg0 := Int.natCast_nonneg g
      refine ⟨by simpa only [Packet.carrier, macroGridBox, runGeometryBox] using (hLower j).le, h.2.1, ?_⟩
      omega
    · intro j
      right
      have h := (hNest j).2.2
      have ho := hOut j
      omega
  have hbase (j : Fin 2) : (BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a : ℤ) ≤
      base.upper j - base.lower j := by
    have hwN : BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a ≤ W := Nat.le_max_left _ _
    have hw : (BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a : ℤ) ≤ W := by exact_mod_cast hwN
    exact hw.trans (hWork j)
  obtain ⟨E⟩ := exists_peelingOrder packet.occupied (0 : Fin 2)
  obtain ⟨K, G⟩ := ContactCarrierTransfer.exists_geometry E base g B T₀ B₀ ha M.pos hCM hCa hg hgS hIso
    hCount haT haB hQWidth hSize hContact hOut hbase
  obtain ⟨T, hd, hs, ht⟩ := htransfer M hM E K ha packet.height base g (B + 1) B₀ G hh hn
  refine ⟨T, hd, G.carrierContact.nested, ParkingProperties.of_agrees hs (parking_properties G ha packet.height hh hCount), ht, ?_, ?_⟩
  · rw [ht]
    exact Nat.mul_pos hn (Nat.mul_pos (by decide) M.pos)
  · rw [ht]
    exact Nat.mul_le_mul_right _ hCount

def Packet.reflectList {sizes : Box 2} (a : ℕ) (packet : Packet sizes) (axes : List (Fin 2)) : Packet sizes :=
  match axes with
  | [] => packet
  | axis :: rest => Packet.reflectList a (packet.reflect a axis) rest

def reflectedBoxList (base : HalfOpenLatticeBox 2) (axes : List (Fin 2)) : HalfOpenLatticeBox 2 :=
  match axes with
  | [] => base
  | axis :: rest => reflectedBoxList (base.reflect axis 0) rest

theorem Packet.reflectList_card {sizes : Box 2} (a : ℕ) (packet : Packet sizes) (axes : List (Fin 2)) :
    (packet.reflectList a axes).occupied.card = packet.occupied.card := by
  induction axes generalizing packet with
  | nil => rfl
  | cons axis rest ih => exact (ih (packet.reflect a axis)).trans (packet.reflect_card a axis)

theorem Packet.reflectList_heights {sizes : Box 2} (a : ℕ) (packet : Packet sizes) (axes : List (Fin 2)) (lo hi : ℕ)
    (hh : ∀ o ∈ packet.occupied, lo ≤ packet.height o ∧ packet.height o < hi) :
    ∀ o ∈ (packet.reflectList a axes).occupied,
      lo ≤ (packet.reflectList a axes).height o ∧ (packet.reflectList a axes).height o < hi := by
  induction axes generalizing packet with
  | nil => exact hh
  | cons axis rest ih => exact ih (packet.reflect a axis) (packet.reflect_heights a lo hi hh axis)

theorem reflectedBoxList_width (base : HalfOpenLatticeBox 2) (axes : List (Fin 2)) (j : Fin 2) :
    (reflectedBoxList base axes).upper j - (reflectedBoxList base axes).lower j = base.upper j - base.lower j := by
  induction axes generalizing base with
  | nil => rfl
  | cons axis rest ih => exact (ih (base.reflect axis 0)).trans (base.reflect_width axis 0 j)

theorem pullback_transfer {P : Finset (Box 3)} {M : ℕ+} {sizes : Box 2} {a g S B : ℕ}
    (packet : Packet sizes) (ha : 0 < a) (base : HalfOpenLatticeBox 2) (axes : List (Fin 2))
    (T : BoundaryTransfer P M (a := a) (reflectedBoxList base axes).finsetCells)
    (hd : T.dense.Agrees ((packet.reflectList a axes).boundary a ha))
    (hn : ((packet.reflectList a axes).carrier a).IsNestedIn (reflectedBoxList base axes))
    (hp : ParkingProperties M g S B (reflectedBoxList base axes) T.sparse) :
    ∃ U : BoundaryTransfer P M (a := a) base.finsetCells,
      U.dense.Agrees (packet.boundary a ha) ∧ (packet.carrier a).IsNestedIn base ∧
      ParkingProperties M g S B base U.sparse ∧ U.duration = T.duration := by
  induction axes generalizing packet base with
  | nil => exact ⟨T, hd, hn, hp, rfl⟩
  | cons axis rest ih =>
    obtain ⟨V, hVd, hVn, hVp, hVt⟩ := ih (packet.reflect a axis) (base.reflect axis 0) T hd hn hp
    let R := V.reflect axis 0
    have hbase : reflectRegion axis 0 (base.reflect axis 0).finsetCells = base.finsetCells := by
      rw [reflectRegion_box, HalfOpenLatticeBox.reflect_reflect]
    let U := R.changeBase hbase
    have hfirst : U.dense.Agrees (((packet.reflect a axis).boundary a ha).reflect axis 0) := Boundary.Agrees.reflect hVd axis 0
    have hsecond := Boundary.Agrees.reflect (packet.reflect_boundary a ha axis) axis 0
    have hDense : U.dense.Agrees (packet.boundary a ha) :=
      DenseDispersalStages.agrees_trans hfirst (DenseDispersalStages.agrees_trans
        (DenseDispersalStages.agrees_symm hsecond) ((packet.boundary a ha).reflect_reflect_agrees axis 0))
    have hNesting : (packet.carrier a).IsNestedIn base := by
      have hnr : ((packet.carrier a).reflect axis 0).IsNestedIn (base.reflect axis 0) := by
        rw [Packet.reflect_carrier]
        exact hVn
      have hnr' := hnr.reflect axis 0
      simpa only [HalfOpenLatticeBox.reflect_reflect] using hnr'
    refine ⟨U, hDense, hNesting, ?_, hVt⟩
    have hpr := hVp.reflect axis
    simpa only [HalfOpenLatticeBox.reflect_reflect] using hpr

/-- Reflection lists `[]`, `[0]`, `[1]`, and `[0,1]` give the four corner
orientations. Every case constructs an actual local transfer with the
original literal input packet and the same uniform time bound. -/
theorem exists_oriented_transfer_uniform_threshold {P : Finset (Box 3)} (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ (M : ℕ+), (∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) →
      ∀ {sizes : Box 2} (packet : Packet sizes) (base : HalfOpenLatticeBox 2) (axes : List (Fin 2))
      (a g S B T₀ B₀ : ℕ) (ha : 0 < a), C ≤ (M : ℕ) → C ≤ a → 6 * C ≤ g → g ≤ S →
      isolation (B + 1) (M : ℕ) B₀ a g ≤ (S : ℤ) → packet.occupied.card ≤ B → a ≤ T₀ → a ≤ B₀ →
      (∀ j, escapeWidth a (M : ℕ) g S sizes j ≤ T₀) → (∀ j, a * (sizes j : ℕ) ≤ B₀) →
      (∀ o ∈ packet.occupied, (M : ℕ) ≤ packet.height o ∧ packet.height o < 2 * (M : ℕ)) → 0 < packet.occupied.card →
      (∀ j, (reflectedBoxList base axes).lower j = (packet.reflectList a axes).origin j) →
      (∀ j, ((max (BottomCarrierTransfer.workWidth B T₀ (M : ℕ) S g B₀ a) (T₀ + g) : ℕ) : ℤ) ≤
        base.upper j - base.lower j) →
      ∃ T : BoundaryTransfer P M (a := a) base.finsetCells,
        T.dense.Agrees (packet.boundary a ha) ∧ (packet.carrier a).IsNestedIn base ∧
        ParkingProperties M g S B base T.sparse ∧ T.duration = packet.occupied.card * (28 * (M : ℕ)) ∧
        0 < T.duration ∧ T.duration ≤ B * (28 * (M : ℕ)) := by
  obtain ⟨C, hC, hcorner⟩ := exists_corner_base_transfer_uniform_threshold hP
  refine ⟨C, hC, ?_⟩
  intro M hM sizes packet base axes a g S B T₀ B₀ ha hCM hCa hg hgS hIso hCount haT haB hEscape hSize hh hn hCorner hWork
  have hCount' : (packet.reflectList a axes).occupied.card ≤ B := by rw [Packet.reflectList_card]; exact hCount
  have hn' : 0 < (packet.reflectList a axes).occupied.card := by rw [Packet.reflectList_card]; exact hn
  obtain ⟨T, hd, hnest, hp, ht, hpos, hbound⟩ := hcorner M hM (packet.reflectList a axes) (reflectedBoxList base axes)
    a g S B T₀ B₀ ha hCM hCa hg hgS hIso hCount' haT haB hEscape hSize
    (packet.reflectList_heights a axes (M : ℕ) (2 * (M : ℕ)) hh) hn' hCorner
    (fun j => by rw [reflectedBoxList_width]; exact hWork j)
  obtain ⟨U, hUd, hUn, hUp, hUt⟩ := pullback_transfer packet ha base axes T hd hnest hp
  refine ⟨U, hUd, hUn, hUp, ?_, ?_, ?_⟩
  · rw [hUt, ht, Packet.reflectList_card]
  · rw [hUt]; exact hpos
  · rw [hUt]; exact hbound

end ContinuousRectangleTilings.OrientedCarrierTransfer



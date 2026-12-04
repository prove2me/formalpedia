-- Prove2me | Definitions.hex_22.hex_a3.Def_RectangleTilingsTransferReflection
-- name    : RectangleTilingsTransferReflection
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:39:18.648024+00:00
-- url     : https://prove2.me/theorems/22a3e386-5afa-51f8-8ee3-f384cc3889b8
-- title:
--   RectangleTilingsTransferReflection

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
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_df.hex_99.Def_RectangleTilingsBoundaryReflection
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_bb.hex_af.Def_RectangleTilingsMacroReflection
import Definitions.hex_35.hex_98.Def_RectangleTilingsDenseMacroBoundaries
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! Reflection transport for genuine carrier gather/disperse certificates. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace ContinuousRectangleTilings
open TypedParticle ParticleBoundaryStages SparseDetours RealizedParticleReplacement
open scoped Classical

def reflectedParticleType (M : ℕ+) (a : ℕ) (axis : Fin 2) (c : ℤ) (θ : TypeAtPeriod M) : TypeAtPeriod M :=
  fun j => if j = axis.succ then phase M (c - (a : ℤ) - (θ j).val) else θ j

theorem placedParticle_kind_reflect (M : ℕ+) (a : ℕ) (axis : Fin 2) (c : ℤ) (p : Site 2) (h : ℕ) :
    (PlacedParticle.mk (reflectAnchorEquiv a axis c p) h).kind M =
      reflectedParticleType M a axis c ((PlacedParticle.mk p h).kind M) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · have hn : (0 : Fin 3) ≠ axis.succ := by intro he; have := congrArg Fin.val he; simp only [Fin.val_zero, Fin.val_succ] at this; omega
    simp [reflectedParticleType, PlacedParticle.kind, atom, anchorAtHeight, hn]
  · by_cases hk : k = axis
    · subst k
      change phase M ((reflectAnchorEquiv a axis c p) axis) =
        (if axis.succ = axis.succ then phase M (c - (a : ℤ) - (phase M (p axis)).val) else phase M (p axis))
      rw [if_pos rfl]
      have hm := (Int.ModEq.refl (c - (a : ℤ))).sub (modEq_phase M (p axis))
      have he : (reflectAnchorEquiv a axis c p) axis = c - (a : ℤ) - p axis := by
        simp [reflectAnchorEquiv, reflectSiteEquiv, reflectSite]
        ring
      rw [he]
      exact phase_congr M hm
    · have hs : k.succ ≠ axis.succ := fun he => hk (Fin.succ_injective _ he)
      simp [reflectedParticleType, PlacedParticle.kind, atom, anchorAtHeight, hs, reflectAnchorEquiv,
        reflectSiteEquiv, reflectSite, Function.update_of_ne hk]

theorem ParticleBoundaryStages.Boundary.inventory_reflect {a : ℕ} (S : Boundary a) (M : ℕ+) (axis : Fin 2) (c : ℤ) :
    (S.reflect axis c).inventory M = (S.inventory M).map (reflectedParticleType M a axis c) := by
  rw [Boundary.reflect, Boundary.ofIndexed_inventory]
  simp only [Boundary.inventory, placedInventory_eq_sum]
  change (∑ p ∈ S.anchors, ({(PlacedParticle.mk (reflectAnchorEquiv a axis c p) (S.height p)).kind M} : Inventory M)) =
    (Multiset.mapAddMonoidHom (reflectedParticleType M a axis c))
      (∑ p ∈ S.anchors, ({(PlacedParticle.mk p (S.height p)).kind M} : Inventory M))
  rw [map_sum (Multiset.mapAddMonoidHom (reflectedParticleType M a axis c))]
  simp only [Multiset.mapAddMonoidHom_apply, Multiset.map_singleton]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun θ : TypeAtPeriod M => ({θ} : Inventory M)) (placedParticle_kind_reflect M a axis c p (S.height p))

theorem ParticleBoundaryStages.PhaseMatched.reflect {a M : ℕ} {S T : Boundary a} (h : PhaseMatched M S T)
    (axis : Fin 2) (c : ℤ) : PhaseMatched M (S.reflect axis c) (T.reflect axis c) := by
  refine ⟨?_, ?_⟩
  · change S.anchors.map _ = T.anchors.map _
    rw [h.1]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    change (S.reflect axis c).height (reflectAnchorEquiv a axis c p) ≡
      (T.reflect axis c).height (reflectAnchorEquiv a axis c p) [MOD M]
    rw [Boundary.reflect_height, Boundary.reflect_height]
    exact h.2 p hp

theorem ParticleBoundaryStages.Boundary.reflect_reflect_agrees {a : ℕ} (S : Boundary a) (axis : Fin 2) (c : ℤ) :
    ((S.reflect axis c).reflect axis c).Agrees S := by
  have hinv : Function.Involutive (reflectAnchorEquiv a axis c) :=
    reflectSite_involutive axis (c + 1 - (a : ℤ))
  refine ⟨?_, ?_⟩
  · change (S.anchors.map _).map _ = S.anchors
    ext u
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨v, ⟨p, hp, rfl⟩, he⟩
      change reflectAnchorEquiv a axis c (reflectAnchorEquiv a axis c p) = u at he
      rw [hinv p] at he
      exact he ▸ hp
    · intro hu
      exact ⟨_, ⟨u, hu, rfl⟩, hinv u⟩
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hv
    change ((S.reflect axis c).reflect axis c).height (reflectAnchorEquiv a axis c (reflectAnchorEquiv a axis c p)) =
      S.height (reflectAnchorEquiv a axis c (reflectAnchorEquiv a axis c p))
    rw [Boundary.reflect_height, Boundary.reflect_height, hinv p]

namespace RealizedParticleReplacement

def BoundaryTransfer.changeBase {P : Finset (Box 3)} {M : ℕ+} {a : ℕ} {base other : Finset (Site 2)}
    (T : BoundaryTransfer P M (a := a) base) (h : base = other) : BoundaryTransfer P M (a := a) other where
  dense := T.dense
  sparse := T.sparse
  duration := T.duration
  period := T.period
  gather := by intro start; obtain ⟨U, hU, hp⟩ := T.gather start; exact ⟨U, h ▸ hU, hp⟩
  disperse := by intro start; obtain ⟨U, hU, hp⟩ := T.disperse start; exact ⟨U, h ▸ hU, hp⟩
  inventory := T.inventory

def BoundaryTransfer.reflect {P : Finset (Box 3)} {M : ℕ+} {a : ℕ} {base : Finset (Site 2)}
    (T : BoundaryTransfer P M (a := a) base) (axis : Fin 2) (c : ℤ) :
    BoundaryTransfer P M (a := a) (reflectRegion axis c base) where
  dense := T.dense.reflect axis c
  sparse := T.sparse.reflect axis c
  duration := T.duration
  period := T.period
  gather := by
    intro start
    obtain ⟨U, hU, hp⟩ := T.gather start
    exact ⟨U.reflect axis c, by simpa [reflectRegion] using hU.reflect axis c, PhaseMatched.reflect hp axis c⟩
  disperse := by
    intro start
    obtain ⟨U, hU, hp⟩ := T.disperse start
    exact ⟨U.reflect axis c, by simpa [reflectRegion] using hU.reflect axis c, PhaseMatched.reflect hp axis c⟩
  inventory := by rw [Boundary.inventory_reflect, Boundary.inventory_reflect, T.inventory]

end RealizedParticleReplacement

theorem HalfOpenLatticeBox.reflect_reflect (B : HalfOpenLatticeBox 2) (axis : Fin 2) (c : ℤ) :
    (B.reflect axis c).reflect axis c = B := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases he : j = axis
  · subst j; simp [HalfOpenLatticeBox.reflect]
  · simp [HalfOpenLatticeBox.reflect, Function.update_of_ne he]
  · subst j; simp [HalfOpenLatticeBox.reflect]
  · simp [HalfOpenLatticeBox.reflect, Function.update_of_ne he]

theorem HalfOpenLatticeBox.IsNestedIn.reflect {A B : HalfOpenLatticeBox 2} (h : A.IsNestedIn B)
    (axis : Fin 2) (c : ℤ) : (A.reflect axis c).IsNestedIn (B.reflect axis c) := by
  intro j
  have hj := h j
  by_cases he : j = axis
  · subst j
    simp only [HalfOpenLatticeBox.reflect, Function.update_self]
    constructor
    · omega
    · constructor <;> omega
  · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hj

theorem HalfOpenLatticeBox.reflect_width (B : HalfOpenLatticeBox 2) (axis : Fin 2) (c : ℤ) (j : Fin 2) :
    (B.reflect axis c).upper j - (B.reflect axis c).lower j = B.upper j - B.lower j := by
  by_cases he : j = axis
  · subst j; simp only [HalfOpenLatticeBox.reflect, Function.update_self]; ring
  · simp only [HalfOpenLatticeBox.reflect, Function.update_of_ne he]

theorem ParticleParking.BoxMargin.reflect {g : ℕ} {base B : HalfOpenLatticeBox 2}
    (h : ParticleParking.BoxMargin g base B) (axis : Fin 2) (c : ℤ) :
    ParticleParking.BoxMargin g (base.reflect axis c) (B.reflect axis c) := by
  intro j
  have hj := h j
  by_cases he : j = axis
  · subst j
    simp only [HalfOpenLatticeBox.reflect, Function.update_self]
    constructor <;> omega
  · simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hj

theorem ParticleBoundaryStages.Boundary.reflect_card {a : ℕ} (S : Boundary a) (axis : Fin 2) (c : ℤ) :
    (S.reflect axis c).anchors.card = S.anchors.card := by
  change (S.anchors.map _).card = _
  exact Finset.card_map _

theorem ParticleBoundaryStages.Boundary.reflect_height_bounds {a lo hi : ℕ} (S : Boundary a)
    (h : ∀ p ∈ S.anchors, lo ≤ S.height p ∧ S.height p < hi) (axis : Fin 2) (c : ℤ) :
    ∀ p ∈ (S.reflect axis c).anchors, lo ≤ (S.reflect axis c).height p ∧ (S.reflect axis c).height p < hi := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
  change lo ≤ (S.reflect axis c).height (reflectAnchorEquiv a axis c p) ∧
    (S.reflect axis c).height (reflectAnchorEquiv a axis c p) < hi
  rw [Boundary.reflect_height]
  exact h p hp

theorem ParticleBoundaryStages.Boundary.reflect_margin {a g : ℕ} {base : HalfOpenLatticeBox 2} (S : Boundary a)
    (h : ∀ p ∈ S.anchors, BoundaryMargin a g base p) (axis : Fin 2) (c : ℤ) :
    ∀ p ∈ (S.reflect axis c).anchors, BoundaryMargin a g (base.reflect axis c) p := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
  have hm : ParticleParking.BoxMargin g base (square a p) := h p hp
  have hr := hm.reflect axis c
  rw [square_reflect_eq] at hr
  exact hr

theorem ParticleBoundaryStages.Boundary.Agrees.reflect {a : ℕ} {S T : Boundary a} (h : S.Agrees T) (axis : Fin 2) (c : ℤ) :
    (S.reflect axis c).Agrees (T.reflect axis c) := by
  refine ⟨?_, ?_⟩
  · change S.anchors.map _ = T.anchors.map _
    rw [h.1]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    change (S.reflect axis c).height (reflectAnchorEquiv a axis c p) =
      (T.reflect axis c).height (reflectAnchorEquiv a axis c p)
    rw [Boundary.reflect_height, Boundary.reflect_height]
    exact h.2 p hp



theorem HalfOpenLatticeBox.SeparatedBy.reflect {A B : HalfOpenLatticeBox 2} {g : ℤ}
    (h : A.SeparatedBy B g) (axis : Fin 2) (c : ℤ) : (A.reflect axis c).SeparatedBy (B.reflect axis c) g := by
  obtain ⟨j, hj | hj⟩ := h
  · by_cases he : j = axis
    · subst j
      refine ⟨axis, Or.inr ?_⟩
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      omega
    · refine ⟨j, Or.inl ?_⟩
      simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hj
  · by_cases he : j = axis
    · subst j
      refine ⟨axis, Or.inl ?_⟩
      simp only [HalfOpenLatticeBox.reflect, Function.update_self]
      omega
    · refine ⟨j, Or.inr ?_⟩
      simpa only [HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hj

theorem ParticleBoundaryStages.Boundary.reflect_separated {a : ℕ} (S : Boundary a) (gap : ℤ)
    (hs : ∀ p ∈ S.anchors, ∀ q ∈ S.anchors, p ≠ q → (square a p).SeparatedBy (square a q) gap)
    (axis : Fin 2) (c : ℤ) : ∀ p ∈ (S.reflect axis c).anchors, ∀ q ∈ (S.reflect axis c).anchors,
      p ≠ q → (square a p).SeparatedBy (square a q) gap := by
  intro p hp q hq hne
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hq
  change (square a (reflectAnchorEquiv a axis c u)).SeparatedBy (square a (reflectAnchorEquiv a axis c v)) gap
  rw [← square_reflect_eq, ← square_reflect_eq]
  exact (hs u hu v hv (fun he => hne (congrArg (reflectAnchorEquiv a axis c).toEmbedding he))).reflect axis c

namespace TypedParticle

theorem reflected_macroCellAnchor (p : Site 2) (a : ℕ) (sizes : Box 2) (axis : Fin 2) (c : ℤ) (o : Offset sizes) :
    reflectAnchorEquiv a axis c (macroCellAnchor p a o) =
      macroCellAnchor (reflectedMacroAnchor p a sizes axis c) a (reflectedMacroOffset axis o) := by
  have he := macroCellBox_reflect p a sizes axis c o
  change (square a (macroCellAnchor p a o)).reflect axis c =
    square a (macroCellAnchor (reflectedMacroAnchor p a sizes axis c) a (reflectedMacroOffset axis o)) at he
  rw [square_reflect_eq] at he
  exact congrArg HalfOpenLatticeBox.lower he

end TypedParticle

theorem ParticleBoundaryStages.Boundary.macroSubset_reflect_agrees (p : Site 2) (a : ℕ) (ha : 0 < a) (sizes : Box 2)
    (I : Finset (Offset sizes)) (height : Offset sizes → ℕ) (axis : Fin 2) (c : ℤ) :
    ((Boundary.macroSubset p a ha sizes I height).reflect axis c).Agrees
      (Boundary.macroSubset (reflectedMacroAnchor p a sizes axis c) a ha sizes
        (I.image (reflectedMacroOffset axis)) (fun o => height (reflectedMacroOffset axis o))) := by
  let A := Boundary.macroSubset p a ha sizes I height
  let B := Boundary.macroSubset (reflectedMacroAnchor p a sizes axis c) a ha sizes
    (I.image (reflectedMacroOffset axis)) (fun o => height (reflectedMacroOffset axis o))
  refine ⟨?_, ?_⟩
  · change (I.map (macroAnchorEmbedding p a ha sizes)).map (reflectAnchorEquiv a axis c).toEmbedding =
      (I.image (reflectedMacroOffset axis)).map (macroAnchorEmbedding (reflectedMacroAnchor p a sizes axis c) a ha sizes)
    ext u
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨v, ⟨o, ho, rfl⟩, rfl⟩
      exact ⟨reflectedMacroOffset axis o, Finset.mem_image_of_mem _ ho, (reflected_macroCellAnchor p a sizes axis c o).symm⟩
    · rintro ⟨o', ho', rfl⟩
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp ho'
      exact ⟨_, ⟨o, ho, rfl⟩, reflected_macroCellAnchor p a sizes axis c o⟩
  · intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨o, ho, rfl⟩ := Finset.mem_map.mp hv
    change (A.reflect axis c).height (reflectAnchorEquiv a axis c (macroCellAnchor p a o)) =
      B.height (reflectAnchorEquiv a axis c (macroCellAnchor p a o))
    rw [Boundary.reflect_height, reflected_macroCellAnchor]
    have hA : A.height (macroCellAnchor p a o) = height o := Boundary.ofIndexed_height _ _ _ _ _ _
    have hB : B.height (macroCellAnchor (reflectedMacroAnchor p a sizes axis c) a (reflectedMacroOffset axis o)) =
        height (reflectedMacroOffset axis (reflectedMacroOffset axis o)) := Boundary.ofIndexed_height _ _ _ _ _ _
    rw [hA, hB, reflectedMacroOffset_involutive sizes axis o]

end ContinuousRectangleTilings



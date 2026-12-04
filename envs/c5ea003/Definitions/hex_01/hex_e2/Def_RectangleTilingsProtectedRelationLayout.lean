-- Prove2me | Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedRelationLayout
-- name    : RectangleTilingsProtectedRelationLayout
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:39:21.374824+00:00
-- url     : https://prove2.me/theorems/01e2569e-5665-519f-8131-e9f2778f7a71
-- title:
--   RectangleTilingsProtectedRelationLayout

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
import Definitions.hex_51.hex_37.Def_RectangleTilingsSubdivision
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_e2.hex_ad.Def_RectangleTilingsParticleStageChain
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_02.hex_e7.Def_RectangleTilingsParticleTransportPlan
import Definitions.hex_6b.hex_a8.Def_RectangleTilingsParticleParking
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
import Definitions.hex_e4.hex_14.Def_RectangleTilingsDenseDispersalStages
import Definitions.hex_6e.hex_3a.Def_RectangleTilingsDenseDispersalPlan
import Definitions.hex_79.hex_b2.Def_RectangleTilingsDenseContextMovies
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_27.hex_35.Def_RectangleTilingsPlacedParticleCharge
import Definitions.hex_29.hex_8c.Def_RectangleTilingsParticlePresentation
import Definitions.hex_5c.hex_2a.Def_RectangleTilingsParticleIndexedBoundary
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! # Actual context selection and protected relation layouts -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings.ProtectedRelationLayout

open TypedParticle ParticleBoundaryStages SparseDetours DenseDispersalPlan
open scoped Classical

theorem exists_finset_map_split {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (f : α → β) (c x : Multiset β)
    (h : s.val.map f = c + x) :
    ∃ A : Finset α, A ⊆ s ∧ A.val.map f = x ∧ (s \ A).val.map f = c := by
  induction x using Multiset.induction_on generalizing s with
  | empty =>
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    simpa using h
  | cons b x ih =>
    have hcons : s.val.map f = b ::ₘ (c + x) := by simpa only [Multiset.add_cons] using h
    obtain ⟨a, ha, hfa, hrem⟩ := (Multiset.map_eq_cons f s.val (c + x) b).mpr hcons
    have ha' : a ∈ s := ha
    have hmap : (s.erase a).val.map f = c + x := hrem
    obtain ⟨A, hAs, hAx, hAc⟩ := ih (s.erase a) hmap
    have hna : a ∉ A := fun hA => (Finset.mem_erase.mp (hAs hA)).1 rfl
    refine ⟨insert a A, Finset.insert_subset_iff.mpr ⟨ha', hAs.trans (Finset.erase_subset _ _)⟩, ?_, ?_⟩
    · rw [Finset.insert_val_of_notMem hna, Multiset.map_cons, hfa, hAx]
    · have heq : s \ insert a A = (s.erase a) \ A := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rwa [heq]

def restrictBoundary {a : ℕ} (S : Boundary a) (I : Finset (Site 2)) (hI : I ⊆ S.anchors) : Boundary a where
  anchors := I
  height := S.height
  disjoint := fun {_} hu {_} hv hne => S.disjoint (hI hu) (hI hv) hne

theorem restrict_inventory {a : ℕ} (M : ℕ+) (S : Boundary a) (I : Finset (Site 2)) (hI : I ⊆ S.anchors) :
    (restrictBoundary S I hI).inventory M = I.val.map (fun p => (PlacedParticle.mk p (S.height p)).kind M) := rfl

theorem inventory_card {a : ℕ} (M : ℕ+) (S : Boundary a) : (S.inventory M).card = S.anchors.card :=
  Multiset.card_map _ _

theorem exists_boundary_inventory_split {a : ℕ} (M : ℕ+) (S : Boundary a) (c x : Inventory M)
    (h : S.inventory M = c + x) :
    ∃ (A : Finset (Site 2)) (hA : A ⊆ S.anchors),
      let active := restrictBoundary S A hA
      let fixed := restrictBoundary S (S.anchors \ A) Finset.sdiff_subset
      fixed.inventory M = c ∧ active.inventory M = x ∧
      fixed.anchors.card = c.card ∧ active.anchors.card = x.card ∧
      ∃ hc : Disjoint fixed.footprints active.footprints, (fixed.append active hc).Agrees S := by
  obtain ⟨A, hA, hAx, hAc⟩ := exists_finset_map_split S.anchors
    (fun p => (PlacedParticle.mk p (S.height p)).kind M) c x h
  let active := restrictBoundary S A hA
  let fixed := restrictBoundary S (S.anchors \ A) Finset.sdiff_subset
  have hi : active.inventory M = x := hAx
  have hc : fixed.inventory M = c := by
    dsimp only [fixed]
    rw [restrict_inventory]
    exact hAc
  have hd : Disjoint fixed.footprints active.footprints := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨q, hq, huq⟩ := Finset.mem_biUnion.mp hv
    have hp' : p ∈ S.anchors ∧ p ∉ A := Finset.mem_sdiff.mp hp
    have hne : p ≠ q := fun he => hp'.2 (he ▸ hq)
    exact Finset.disjoint_left.mp (S.disjoint hp'.1 (hA hq) hne) hup huq
  refine ⟨A, hA, hc, hi, ?_, ?_, hd, ?_⟩
  · rw [← inventory_card M fixed, hc]
  · rw [← inventory_card M active, hi]
  · refine ⟨?_, ?_⟩
    · change (S.anchors \ A) ∪ A = S.anchors
      exact Finset.sdiff_union_of_subset hA
    · intro p _
      change (if p ∈ S.anchors \ A then S.height p else S.height p) = S.height p
      split_ifs <;> rfl



def workspaceSides (a S M : ℕ) (sizes : Box 2) (axis j : Fin 2) : ℕ :=
  a * (sizes j : ℕ) + if j = axis then max a S + a + M else 0

theorem workspace_eq (p : Site 2) (a S M : ℕ) (sizes : Box 2) (axis : Fin 2) :
    runGeometryBox p (workspaceSides a S M sizes axis) =
      denseOutwardWorkspace (macroGridBox p a sizes) axis a S M := by
  apply HalfOpenLatticeBox.ext <;> funext j
  · simp [runGeometryBox, denseOutwardWorkspace, HalfOpenLatticeBox.axisSlab, macroGridBox]
  · by_cases hj : j = axis
    · subst j
      simp [workspaceSides, runGeometryBox, denseOutwardWorkspace, HalfOpenLatticeBox.axisSlab, macroGridBox]
      ring
    · simp [workspaceSides, runGeometryBox, denseOutwardWorkspace, HalfOpenLatticeBox.axisSlab, macroGridBox, hj]

def layoutWidth (Q P T M S g B₀ a : ℕ) : ℕ :=
  max (max (ParticleParking.threshold Q 1 T M S) (ParticleParking.threshold (Q + 1) P T M S))
    ((2 * reach (Q + P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ)).toNat)

/-- Reserve a literal protected workspace and then fresh packet slots.
The width bound is independent of the actual supplied sparse anchors. -/
theorem exists_protected_relation_layout {sizes : Box 2} {occupied : Finset (Offset sizes)} {axis : Fin 2}
    (E : PeelingOrder occupied axis) (base : HalfOpenLatticeBox 2)
    (C a M g S Q P T B₀ : ℕ) (fixed : Boundary a) (hM : 0 < M) (_ha : 0 < a) (residue : Site 2)
    (hCM : C ≤ M) (hCa : C ≤ a) (hg : 6 * C ≤ g) (hgS : g ≤ S)
    (hIso : isolation (Q + P + 1) M B₀ a g ≤ (S : ℤ))
    (hQ : fixed.anchors.card ≤ Q) (hP : occupied.card ≤ P) (haT : a ≤ T) (haB : a ≤ B₀)
    (hW : ∀ j, workspaceSides a S M sizes axis j ≤ T)
    (hB : ∀ j, a * (sizes j : ℕ) ≤ B₀)
    (hmargin : ∀ u ∈ fixed.anchors, BoundaryMargin a g base u)
    (hsep : ∀ u ∈ fixed.anchors, ∀ v ∈ fixed.anchors, u ≠ v →
      (square a u).SeparatedBy (square a v) (S : ℤ))
    (hbase : ∀ j, (layoutWidth Q P T M S g B₀ a : ℤ) ≤ base.upper j - base.lower j) :
    ∃ (p : Site 2) (K : ParkedTargets E p a M S),
      (∀ j, Int.ModEq (M : ℤ) (p j) (residue j)) ∧
      DenseContextMovies.Geometry C E K fixed base g (Q + P + 1) B₀ := by
  have hcut₁ : ParticleParking.threshold Q 1 T M S ≤ layoutWidth Q P T M S g B₀ a :=
    (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
  have hcut₂ : ParticleParking.threshold (Q + 1) P T M S ≤ layoutWidth Q P T M S g B₀ a :=
    (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)
  have hcutr : (2 * reach (Q + P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ)).toNat ≤
      layoutWidth Q P T M S g B₀ a := Nat.le_max_right _ _
  have hcut₁' : (ParticleParking.threshold Q 1 T M S : ℤ) ≤ layoutWidth Q P T M S g B₀ a := by exact_mod_cast hcut₁
  have hcut₂' : (ParticleParking.threshold (Q + 1) P T M S : ℤ) ≤ layoutWidth Q P T M S g B₀ a := by exact_mod_cast hcut₂
  have hroom (j : Fin 2) : 2 * reach (Q + P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ) ≤
      base.upper j - base.lower j := by
    have hc : ((2 * reach (Q + P + 1) M B₀ a g + (a : ℤ) + 2 * (g : ℤ)).toNat : ℤ) ≤
        layoutWidth Q P T M S g B₀ a := by exact_mod_cast hcutr
    exact (Int.self_le_toNat _).trans (hc.trans (hbase j))
  have haT' : (a : ℤ) ≤ T := by exact_mod_cast haT
  have hwidthFixed (u : Site 2) (_hu : u ∈ fixed.anchors) (j : Fin 2) :
      (square a u).upper j - (square a u).lower j ≤ (T : ℤ) := by
    change u j + (a : ℤ) - u j ≤ (T : ℤ)
    omega
  obtain ⟨arena, hresA, hmarginA, _, hclearA, _⟩ := ParticleParking.exists_simultaneous_residue_parking
    base fixed.anchors (square a) (Finset.univ : Finset (Fin 1))
    (fun _ => workspaceSides a S M sizes axis) (fun _ => residue) Q 1 T M S hM hQ (by simp)
    hwidthFixed (fun _ _ j => hW j) (fun j => hcut₁'.trans (hbase j))
  let p := arena 0
  let W := denseOutwardWorkspace (macroGridBox p a sizes) axis a S M
  have hWM : ParticleParking.BoxMargin S base W := by
    dsimp only [W]
    rw [← workspace_eq]
    exact hmarginA 0 (Finset.mem_univ _)
  have hWC : ∀ u ∈ fixed.anchors, W.SeparatedBy (square a u) (S : ℤ) := by
    intro u hu
    dsimp only [W]
    rw [← workspace_eq]
    exact hclearA 0 (Finset.mem_univ _) u hu
  have htagcount : (SparseDetourStages.holeTags fixed.anchors).card ≤ Q + 1 := by
    simpa only [SparseDetourStages.holeTags, Finset.card_cons, Finset.card_map] using Nat.add_le_add_right hQ 1
  have htagwidth : ∀ tag ∈ SparseDetourStages.holeTags fixed.anchors, ∀ j,
      (SparseDetourStages.taggedHole W (square a) tag).upper j -
        (SparseDetourStages.taggedHole W (square a) tag).lower j ≤ (T : ℤ) := by
    intro tag htag j
    cases tag with
    | none =>
      change W.upper j - W.lower j ≤ (T : ℤ)
      dsimp only [W]
      rw [← workspace_eq]
      change p j + (workspaceSides a S M sizes axis j : ℤ) - p j ≤ (T : ℤ)
      have hh : (workspaceSides a S M sizes axis j : ℤ) ≤ T := by exact_mod_cast hW j
      omega
    | some u =>
      exact hwidthFixed u (by simpa [SparseDetourStages.holeTags] using htag) j
  obtain ⟨park, hres, hmp, _, hclear, hparksep⟩ := ParticleParking.exists_simultaneous_residue_parking
    base (SparseDetourStages.holeTags fixed.anchors) (SparseDetourStages.taggedHole W (square a))
    (Finset.univ : Finset (Fin occupied.card)) (fun _ _ => a) (denseAnchor E p a)
    (Q + 1) P T M S hM htagcount (by simpa using hP) htagwidth (fun _ _ _ => haT)
    (fun j => hcut₂'.trans (hbase j))
  let K : ParkedTargets E p a M S := ParkedTargets.of_protected E p a M S W
    (DenseContextMovies.carrier_nested_workspace p a S M sizes axis) park
    (fun i j hij => hparksep i (Finset.mem_univ _) j (Finset.mem_univ _) hij)
    (fun i => hclear i (Finset.mem_univ _) none (by simp [SparseDetourStages.holeTags]))
    (fun i j => hres i (Finset.mem_univ _) j)
  have hbM : ParticleParking.BoxMargin S base (macroGridBox p a sizes) :=
    ParticleParking.BoxMargin.of_nested (DenseContextMovies.carrier_nested_workspace p a S M sizes axis) hWM
  have hgS' : (g : ℤ) ≤ S := by exact_mod_cast hgS
  refine ⟨p, K, fun j => hresA 0 (Finset.mem_univ _) j, ?_⟩
  refine ⟨?_, hmargin, hsep, ?_, hWC, by omega⟩
  · refine ⟨hCM, hCa, hg, hgS, hIso, ?_, ?_, ?_, ?_, by omega, haB, ?_, hroom⟩
    · intro j
      have hh := hbM j
      constructor <;> omega
    · have hh := (hWM axis).2
      change W.upper axis + (g : ℤ) ≤ base.upper axis
      omega
    · intro i
      exact ParticleTransportPlan.separated_symm (hclear i (Finset.mem_univ _) none (by simp [SparseDetourStages.holeTags]))
    · intro i j
      have hh := hmp i (Finset.mem_univ _) j
      change base.lower j + (S : ℤ) ≤ park i j ∧ park i j + (a : ℤ) + S ≤ base.upper j at hh
      change base.lower j + (g : ℤ) ≤ park i j ∧ park i j + (a : ℤ) + g ≤ base.upper j
      constructor <;> omega
    · intro j
      change p j + ((a * (sizes j : ℕ) : ℕ) : ℤ) - p j ≤ (B₀ : ℤ)
      have hh : ((a * (sizes j : ℕ) : ℕ) : ℤ) ≤ B₀ := by exact_mod_cast hB j
      omega
  · intro i u hu
    exact hclear i (Finset.mem_univ _) (some u) (by simpa [SparseDetourStages.holeTags] using hu)



/-- Variable-duration actual stages compose positively. A common bound
on their literal heights gives a uniform bound for the whole trace. -/
theorem exists_bounded_positive_trace_uniform_threshold {palette : Finset (Box 3)} (hpalette : TwoAxisCondition palette) :
    ∃ C : ℕ, ∀ (M : ℕ), (∀ R ∈ palette, ∀ j, (R j : ℕ) ∣ M) →
      ∀ (a : ℕ) (base : Finset (Site 2)) (start : ℤ) (height : ℕ → ℕ)
        (inputs outputs : ℕ → Boundary a) (n D : ℕ), C ≤ a → 0 < n →
      (∀ j < n, height j ≤ D) → (∀ j < n, M ∣ height j) →
      (∀ j < n, PositiveBoundaryStage palette base (inputs j) (outputs j) ∅
        (start + (stageOffset height j : ℤ)) (height j)) →
      (∀ j < n, PhaseMatched M (outputs j) (inputs (j + 1))) →
      ∃ U : Boundary a, PositiveBoundaryStage palette base (inputs 0) U ∅ start (stageOffset height n) ∧
        PhaseMatched M U (inputs n) ∧ stageOffset height n ≤ n * D := by
  obtain ⟨C, hchain⟩ := exists_positive_boundary_chain_uniform_threshold hpalette
  refine ⟨C, ?_⟩
  intro M hM a base start height inputs outputs n D hCa hn hbound hperiod hstages hmatch
  have hresult := hchain M hM a base start height inputs outputs (fun _ => ∅) hCa n hn hperiod hstages
    (fun j hj => hmatch j (by omega))
  have hempty : (Finset.range n).biUnion (fun _ => (∅ : Finset (Site 3))) = ∅ := by ext u; simp
  rw [hempty] at hresult
  refine ⟨_, hresult, ?_, ?_⟩
  · have hm := hmatch (n - 1) (by omega)
    have hl : n - 1 + 1 = n := by omega
    rw [hl] at hm
    apply hm.shiftHeight_left
    unfold stageOffset
    exact Finset.dvd_sum (fun j hj => hperiod j (by have := Finset.mem_range.mp hj; omega))
  · calc
      stageOffset height n = ∑ j ∈ Finset.range n, height j := rfl
      _ ≤ ∑ _j ∈ Finset.range n, D := Finset.sum_le_sum (fun j hj => hbound j (Finset.mem_range.mp hj))
      _ = n * D := by simp





theorem workspace_uniform_bound (a S M : ℕ) (hM : 0 < M) (sizes : Box 2) (axis : Fin 2)
    (hsize : ∀ j, (sizes j : ℕ) ≤ M) :
    a ≤ a * M ∧ (∀ j, a * (sizes j : ℕ) ≤ a * M) ∧
      ∀ j, workspaceSides a S M sizes axis j ≤ a * M + max a S + a + M := by
  refine ⟨?_, fun j => Nat.mul_le_mul_left a (hsize j), ?_⟩
  · calc
      a = a * 1 := (Nat.mul_one _).symm
      _ ≤ a * M := Nat.mul_le_mul_left a hM
  · intro j
    have hh := Nat.mul_le_mul_left a (hsize j)
    unfold workspaceSides
    split_ifs <;> omega

theorem offset_card_le_period_square (M : ℕ) (sizes : Box 2) (hsize : ∀ j, (sizes j : ℕ) ≤ M) :
    (Finset.univ : Finset (Offset sizes)).card ≤ M ^ 2 := by
  simp only [Finset.card_univ, Offset, Fintype.card_pi, Fintype.card_fin, Fin.prod_univ_two, pow_two]
  exact Nat.mul_le_mul (hsize 0) (hsize 1)

theorem occupied_card_le_period_square (M : ℕ) (sizes : Box 2) (occupied : Finset (Offset sizes))
    (hsize : ∀ j, (sizes j : ℕ) ≤ M) : occupied.card ≤ M ^ 2 :=
  (Finset.card_le_card (Finset.subset_univ occupied)).trans (offset_card_le_period_square M sizes hsize)

theorem tailBox_side_le_period {palette : Finset (Box 3)} (M : ℕ+) (R : ↥palette)
    (hM : ∀ T ∈ palette, ∀ j, (T j : ℕ) ∣ (M : ℕ)) (j : Fin 2) :
    (tailBox R.val j : ℕ) ≤ (M : ℕ) := Nat.le_of_dvd M.pos (hM R.val R.property j.succ)

theorem axisBar_side_le_period (M : ℕ+) (axis j : Fin 2) : (axisBar axis M j : ℕ) ≤ (M : ℕ) := by
  by_cases hj : j = axis
  · subst j
    simp
  · simpa only [axisBar_other hj, PNat.val_ofNat] using M.pos

theorem movie_duration_le_period_cube (M n : ℕ) (hn : n ≤ M ^ 2) : n * (6 * (4 * M)) ≤ 24 * M ^ 3 := by
  calc
    n * (6 * (4 * M)) ≤ M ^ 2 * (6 * (4 * M)) := Nat.mul_le_mul_right _ hn
    _ = 24 * M ^ 3 := by ring

theorem replacement_duration_le_period_cube (M left right : ℕ)
    (hl : left ≤ 24 * M ^ 3) (hr : right ≤ 24 * M ^ 3) :
    left + 4 * M + right ≤ 48 * M ^ 3 + 4 * M := by omega

end ContinuousRectangleTilings.ProtectedRelationLayout



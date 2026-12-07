-- Prove2me | solution 1 for BorelGraphMission.borelPartiteDominatingSetSharp
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-07T10:04:02.942607+00:00
-- url     : https://prove2.me/submissions/34350822-e090-4bd7-a840-e2901457329b

import Mathlib.Tactic.Attr.Register
import Aesop
import Definitions.hex_df.hex_1e.Def_BorelGraphMissionDomination
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.CasesM
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.ConcreteCategory.Elementwise
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Subset
import Mathlib.Data.Stream.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Order.Category.PartOrd
import Mathlib.Order.CompleteSublattice
import Mathlib.Order.Filter.Pi
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Descriptive.Tree
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Topology.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

set_option linter.all false
section

/- From BorelGraphMission.KernelGeometry. -/

/-! Short directed paths and operations on induced digraphs. -/

set_option autoImplicit false

namespace BorelGraphMission.Digraph

universe u

open Set

variable {X : Type u} (D : Digraph X)

/-- Predecessors of a vertex set. -/
def kernelPred (S : Set X) : Set X := {x | ∃ y ∈ S, D.Arc x y}

/-- The measurability property of predecessor sets used in the induction. -/
def MeasurablePredecessors [MeasurableSpace X] : Prop :=
  ∀ S : Set X, MeasurableSet S → MeasurableSet (D.kernelPred S)

theorem reachesWithin_mono {S T : Set X} {n m : ℕ} {x : X}
    (hST : S ⊆ T) (hnm : n ≤ m) (h : D.ReachesWithin x S n) :
    D.ReachesWithin x T m := by
  obtain ⟨l, hl, w, hw, hx, hs, ha⟩ := h
  exact ⟨l, hl.trans hnm, w, hw, hx, hST hs, ha⟩

theorem reachesWithin_self {S : Set X} {x : X} (h : x ∈ S) (n : ℕ) :
    D.ReachesWithin x S n := by
  refine ⟨0, Nat.zero_le n, fun _ => x, fun i j _ => ?_, rfl, h, ?_⟩
  · exact Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
  · exact Fin.elim0

theorem reachesWithin_next {S : Set X} {x y : X} (hxy : D.Arc x y) (hy : y ∈ S) :
    D.ReachesWithin x S 1 := by
  have hne : x ≠ y := fun h => D.loopless y (h ▸ hxy)
  refine ⟨1, le_rfl, ![x, y], ?_, rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · exact hy
  · intro i
    fin_cases i
    exact hxy

theorem reachesWithin_next_next {S : Set X} {x y z : X}
    (hxy : D.Arc x y) (hyz : D.Arc y z) (hz : z ∈ S) : D.ReachesWithin x S 2 := by
  by_cases hxz : x = z
  · exact D.reachesWithin_self (hxz.symm ▸ hz) 2
  have hne₁ : x ≠ y := fun h => D.loopless y (h ▸ hxy)
  have hne₂ : y ≠ z := fun h => D.loopless z (h ▸ hyz)
  refine ⟨2, le_rfl, ![x, y, z], ?_, rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · exact hz
  · intro i
    fin_cases i
    · exact hxy
    · exact hyz

theorem reachesWithin_one_iff {S : Set X} {x : X} :
    D.ReachesWithin x S 1 ↔ x ∈ S ∨ x ∈ D.kernelPred S := by
  constructor
  · rintro ⟨l, hl, w, _, hx, hw, ha⟩
    interval_cases l
    · exact Or.inl (hx ▸ hw)
    · right
      exact ⟨w 1, hw, hx ▸ ha 0⟩
  · rintro (hx | ⟨y, hy, hxy⟩)
    · exact D.reachesWithin_self hx 1
    · exact D.reachesWithin_next hxy hy

theorem reachesWithin_two_iff {S : Set X} {x : X} :
    D.ReachesWithin x S 2 ↔
      x ∈ S ∨ x ∈ D.kernelPred S ∨ x ∈ D.kernelPred (D.kernelPred S) := by
  constructor
  · rintro ⟨l, hl, w, _, hx, hw, ha⟩
    interval_cases l
    · exact Or.inl (hx ▸ hw)
    · exact Or.inr (Or.inl ⟨w 1, hw, hx ▸ ha 0⟩)
    · exact Or.inr (Or.inr ⟨w 1, ⟨w 2, hw, ha 1⟩, hx ▸ ha 0⟩)
  · rintro (hx | ⟨y, hy, hxy⟩ | ⟨y, ⟨z, hz, hyz⟩, hxy⟩)
    · exact D.reachesWithin_self hx 2
    · exact D.reachesWithin_mono Subset.rfl (by decide) (D.reachesWithin_next hxy hy)
    · exact D.reachesWithin_next_next hxy hyz hz

theorem reachesWithin_induce_image {S : Set X} {T : Set S} {x : S} {k : ℕ}
    (h : (D.induce S).ReachesWithin x T k) :
    D.ReachesWithin x.val (Subtype.val '' T) k := by
  obtain ⟨l, hl, w, hinj, hx, ht, ha⟩ := h
  exact ⟨l, hl, fun i => (w i).val, Subtype.val_injective.comp hinj,
    congrArg Subtype.val hx, mem_image_of_mem _ ht, ha⟩

theorem independent_induce_image {S : Set X} {T : Set S}
    (h : (D.induce S).IsIndependent T) :
    D.IsIndependent (Subtype.val '' T) := by
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact h hx hy

theorem independent_induce {S T : Set X} (h : D.IsIndependent T) :
    (D.induce S).IsIndependent (Subtype.val ⁻¹' T) := by
  intro x y hx hy
  exact h hx hy

theorem isBorel_induce [MeasurableSpace X] (h : D.IsBorel) (S : Set X) :
    (D.induce S).IsBorel := by
  have hm : Measurable (fun z : S × S => (z.1.val, z.2.val)) :=
    (measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)
  exact hm h

theorem isLocallyCountable_induce (h : D.IsLocallyCountable) (S : Set X) :
    (D.induce S).IsLocallyCountable := by
  intro x
  exact (h x.val).preimage Subtype.val_injective

theorem measurablePredecessors_induce [MeasurableSpace X] (h : D.MeasurablePredecessors)
    {S : Set X} (hS : MeasurableSet S) : (D.induce S).MeasurablePredecessors := by
  intro T hT
  have hh : (D.induce S).kernelPred T = Subtype.val ⁻¹' D.kernelPred (Subtype.val '' T) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y, mem_image_of_mem _ hy, hxy⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      exact ⟨y, hy, hxy⟩
  rw [hh]
  exact measurable_subtype_coe (h _ (hS.subtype_image hT))

theorem hasColoring_induce [MeasurableSpace X] {k : ℕ}
    (h : D.HasColoring k) (S : Set X) : (D.induce S).HasColoring k := by
  obtain ⟨c, hm, hp⟩ := h
  exact ⟨c ∘ Subtype.val, fun i => measurable_subtype_coe (hm i), fun x y => hp x y⟩

theorem finitelyColorable_induce [MeasurableSpace X] (h : D.FinitelyColorable)
    (S : Set X) : (D.induce S).FinitelyColorable := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, D.hasColoring_induce hk S⟩

theorem hasColoring_of_independent [MeasurableSpace X] (h : D.IsIndependent univ) :
    D.HasColoring 1 := by
  refine ⟨fun _ => 0, ?_, fun x y hxy => (h (mem_univ x) (mem_univ y) hxy).elim⟩
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  simp

theorem arc_not_of_outdegreeLE_zero (h : D.OutdegreeLE 0) {x y : X} : ¬ D.Arc x y := by
  intro hxy
  have he : ({ z | D.Arc x z } : Set X) = ∅ := encard_eq_zero.mp (by simpa using h x)
  exact (Set.eq_empty_iff_forall_notMem.mp he y) hxy

/-- An outgoing arc that leaves the induced set uses one place in the degree bound. -/
theorem outdegreeLE_induce_of_missing (n : ℕ) (h : D.OutdegreeLE (n + 1)) (S : Set X)
    (hmiss : ∀ x : S, ∃ y : X, y ∉ S ∧ D.Arc x.val y) :
    (D.induce S).OutdegreeLE n := by
  intro x
  obtain ⟨y, hy, hxy⟩ := hmiss x
  let F : Set X := {z | D.Arc x.val z}
  have hinder : ({z : S | (D.induce S).Arc x z} : Set S).encard ≤ (F \ {y}).encard := by
    apply encard_le_encard_of_injOn (f := Subtype.val)
    · intro z hz
      exact ⟨hz, fun he => hy (Set.mem_singleton_iff.mp he ▸ z.property)⟩
    · exact Subtype.val_injective.injOn
  have hl : (F \ {y}).encard + 1 ≤ (n : ℕ∞) + 1 := by
    rw [encard_diff_singleton_add_one (show y ∈ F from hxy)]
    simpa only [Nat.cast_add, Nat.cast_one] using h x.val
  have he : (F \ {y}).encard ≤ (n : ℕ∞) := by
    exact WithTop.le_of_add_le_add_right (by simp : (1 : ℕ∞) ≠ ⊤) hl
  exact hinder.trans he

end BorelGraphMission.Digraph

end

section

/- From BorelGraphMission.KernelColoring. -/

/-! Combining colorings on induced digraphs and restricting their palettes. -/

set_option autoImplicit false

namespace BorelGraphMission.Digraph

universe u v

open Set

variable {X : Type u} [MeasurableSpace X] (D : Digraph X)

theorem measurable_map_of_fibers {Y : Type v} [MeasurableSpace Y] [Countable Y]
    {f : X → Y} (h : ∀ y, MeasurableSet (f ⁻¹' {y})) : Measurable f := by
  intro s _
  have hs : f ⁻¹' s = ⋃ y : s, f ⁻¹' ({y.val} : Set Y) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff, Subtype.exists]
    exact ⟨fun hx => ⟨f x, hx, rfl⟩, fun ⟨y, hy, hx⟩ => hx.symm ▸ hy⟩
  rw [hs]
  exact MeasurableSet.iUnion fun y => h y

theorem hasColoring_induce_succ_avoids_zero {k : ℕ} {S : Set X}
    (c : X → Fin (k + 1)) (hc : ∀ i, MeasurableSet (c ⁻¹' {i}))
    (hp : ∀ x y, D.Arc x y → c x ≠ c y)
    (hS : ∀ x ∈ S, c x ≠ 0) : (D.induce S).HasColoring k := by
  let g (x : S) : Fin k := (c x.val).pred (hS x x.property)
  have hg (x : S) : (g x).succ = c x.val := Fin.succ_pred _ _
  refine ⟨g, ?_, ?_⟩
  · intro i
    have he : g ⁻¹' {i} = Subtype.val ⁻¹' (c ⁻¹' {i.succ}) := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, ← hg x]
      exact ⟨congrArg Fin.succ, fun h => Fin.succ_injective _ h⟩
    rw [he]
    exact measurable_subtype_coe (hc i.succ)
  · intro x y hxy he
    exact hp x y hxy ((hg x).symm.trans ((congrArg Fin.succ he).trans (hg y)))

theorem hasColoring_induce_union_disjoint {S T : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T)
    {m n : ℕ} (hs : (D.induce S).HasColoring m) (ht : (D.induce T).HasColoring n) :
    (D.induce (S ∪ T)).HasColoring (m + n) := by
  classical
  obtain ⟨cS, hcS, hpS⟩ := hs
  obtain ⟨cT, hcT, hpT⟩ := ht
  let fS (x : S) : Fin (m + n) := Fin.castAdd n (cS x)
  let fT (x : T) : Fin (m + n) := Fin.natAdd m (cT x)
  let c (x : ↥(S ∪ T)) : Fin (m + n) :=
    if hx : x.val ∈ S then fS ⟨x.val, hx⟩
    else fT ⟨x.val, x.property.resolve_left hx⟩
  have hmS : Measurable fS :=
    (measurable_of_countable (Fin.castAdd n)).comp (measurable_map_of_fibers hcS)
  have hmT : Measurable fT :=
    (measurable_of_countable (Fin.natAdd m)).comp (measurable_map_of_fibers hcT)
  have hS_eq (x : ↥(S ∪ T)) (hx : x.val ∈ S) : c x = fS ⟨x.val, hx⟩ := dif_pos hx
  have hT_eq (x : ↥(S ∪ T)) (hx : x.val ∈ T) : c x = fT ⟨x.val, hx⟩ :=
    dif_neg (fun hx' => Set.disjoint_left.mp hd hx' hx)
  have hcSlt (x : S) : (fS x).val < m := (cS x).isLt
  have hcTge (x : T) : m ≤ (fT x).val := by simp [fT]
  refine ⟨c, ?_, ?_⟩
  · intro i
    have he : c ⁻¹' {i} = Subtype.val ⁻¹'
        ((Subtype.val '' (fS ⁻¹' {i})) ∪ (Subtype.val '' (fT ⁻¹' {i}))) := by
      ext x
      constructor
      · intro hx
        rcases x.property with hh | hh
        · exact Or.inl ⟨⟨x.val, hh⟩, (hS_eq x hh).symm.trans hx, rfl⟩
        · exact Or.inr ⟨⟨x.val, hh⟩, (hT_eq x hh).symm.trans hx, rfl⟩
      · rintro (⟨y, hy, ey⟩ | ⟨y, hy, ey⟩)
        · have hx : x.val ∈ S := ey ▸ y.property
          rw [mem_preimage, mem_singleton_iff, hS_eq x hx,
            show (⟨x.val, hx⟩ : S) = y from Subtype.ext ey.symm]
          exact hy
        · have hx : x.val ∈ T := ey ▸ y.property
          rw [mem_preimage, mem_singleton_iff, hT_eq x hx,
            show (⟨x.val, hx⟩ : T) = y from Subtype.ext ey.symm]
          exact hy
    rw [he]
    exact measurable_subtype_coe
      ((hS.subtype_image (hmS (measurableSet_singleton i))).union
        (hT.subtype_image (hmT (measurableSet_singleton i))))
  · intro x y hxy he
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · rw [hS_eq x hx, hS_eq y hy] at he
      exact hpS ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy (Fin.castAdd_injective _ _ he)
    · have hl := hcSlt ⟨x.val, hx⟩
      have hr := hcTge ⟨y.val, hy⟩
      rw [hS_eq x hx, hT_eq y hy] at he
      rw [he] at hl
      omega
    · have hl := hcSlt ⟨y.val, hy⟩
      have hr := hcTge ⟨x.val, hx⟩
      rw [hT_eq x hx, hS_eq y hy] at he
      rw [← he] at hl
      omega
    · rw [hT_eq x hx, hT_eq y hy] at he
      apply hpT ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy
      apply Fin.ext
      have hval := congrArg Fin.val he
      simp only [fT, Fin.val_natAdd] at hval
      omega

theorem hasColoring_of_induce_univ {k : ℕ} (h : (D.induce univ).HasColoring k) :
    D.HasColoring k := by
  obtain ⟨c, hm, hp⟩ := h
  have he : Measurable (fun x : X => (⟨x, mem_univ x⟩ : ↥(univ : Set X))) :=
    measurable_id.subtype_mk
  exact ⟨fun x => c ⟨x, mem_univ x⟩, fun i => he (hm i),
    fun x y => hp ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩⟩

theorem hasColoring_induce_image {S : Set X} {T : Set S} {k : ℕ}
    (h : ((D.induce S).induce T).HasColoring k) :
    (D.induce (Subtype.val '' T)).HasColoring k := by
  obtain ⟨c, hm, hp⟩ := h
  have hS (x : ↥(Subtype.val '' T)) : x.val ∈ S := by
    obtain ⟨y, _, hy⟩ := x.property
    exact hy ▸ y.property
  have hT (x : ↥(Subtype.val '' T)) : (⟨x.val, hS x⟩ : S) ∈ T := by
    obtain ⟨y, hy, he⟩ := x.property
    exact (Subtype.ext he : y = ⟨x.val, hS x⟩) ▸ hy
  let e (x : ↥(Subtype.val '' T)) : T := ⟨⟨x.val, hS x⟩, hT x⟩
  have he : Measurable e := measurable_subtype_coe.subtype_mk.subtype_mk
  exact ⟨c ∘ e, fun i => he (hm i), fun x y => hp (e x) (e y)⟩

end BorelGraphMission.Digraph

end

section

/- From BorelGraphMission.KernelInduction. -/

/-! Quasi-kernels, partite domination, and the triangular coloring bound. -/

set_option autoImplicit false

namespace BorelGraphMission

universe u

open Set

namespace Digraph

theorem existsQuasiKernel_of_measurablePredecessors_color (k : ℕ) :
    ∀ {X : Type u} [MeasurableSpace X] (D : Digraph X),
      D.MeasurablePredecessors → D.HasColoring k →
        ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A := by
  induction k with
  | zero =>
    intro X _ D _ hcolor
    obtain ⟨c, _, _⟩ := hcolor
    refine ⟨∅, MeasurableSet.empty, ?_, ?_⟩
    · intro x
      exact Fin.elim0 (c x)
    · intro x
      exact Fin.elim0 (c x)
  | succ k ih =>
    intro X _ D hpred hcolor
    obtain ⟨c, hcm, hcp⟩ := hcolor
    let A : Set X := c ⁻¹' {0}
    have hAm : MeasurableSet A := hcm 0
    have hAi : D.IsIndependent A := by
      intro x y hx hy hxy
      exact hcp x y hxy ((show c x = 0 from hx).trans (show c y = 0 from hy).symm)
    let T : Set X := Aᶜ ∩ (D.kernelPred A)ᶜ
    have hTm : MeasurableSet T := hAm.compl.inter (hpred A hAm).compl
    have hTc : (D.induce T).HasColoring k :=
      D.hasColoring_induce_succ_avoids_zero c hcm hcp fun _ hx => hx.1
    obtain ⟨B', hB'm, hBi, hBr⟩ := ih (D.induce T) (D.measurablePredecessors_induce hpred hTm) hTc
    let B : Set X := Subtype.val '' B'
    have hBm : MeasurableSet B := hTm.subtype_image hB'm
    have hBT : B ⊆ T := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hBi' : D.IsIndependent B := D.independent_induce_image hBi
    let M : Set X := (A \ D.kernelPred B) ∪ B
    refine ⟨M, (hAm.diff (hpred B hBm)).union hBm, ?_, ?_⟩
    · intro x y hx hy hxy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hAi hx.1 hy.1 hxy
      · exact hx.2 ⟨y, hy, hxy⟩
      · exact (hBT hx).2 ⟨y, hy.1, hxy⟩
      · exact hBi' hx hy hxy
    · intro x
      by_cases hxt : x ∈ T
      · exact D.reachesWithin_mono (fun _ hb => Or.inr hb) le_rfl
          (D.reachesWithin_induce_image (hBr ⟨x, hxt⟩))
      by_cases hxa : x ∈ A
      · by_cases hxb : x ∈ D.kernelPred B
        · obtain ⟨y, hy, hxy⟩ := hxb
          exact D.reachesWithin_mono Subset.rfl (by decide) (D.reachesWithin_next hxy (Or.inr hy : y ∈ M))
        · exact D.reachesWithin_self (Or.inl ⟨hxa, hxb⟩ : x ∈ M) 2
      · have hxp : x ∈ D.kernelPred A := by
          by_contra hx
          exact hxt ⟨hxa, hx⟩
        obtain ⟨y, hya, hxy⟩ := hxp
        by_cases hyb : y ∈ D.kernelPred B
        · obtain ⟨z, hz, hyz⟩ := hyb
          exact D.reachesWithin_next_next hxy hyz (Or.inr hz : z ∈ M)
        · exact D.reachesWithin_mono Subset.rfl (by decide)
            (D.reachesWithin_next hxy (Or.inl ⟨hya, hyb⟩ : y ∈ M))

theorem existsQuasiKernel_of_measurablePredecessors {X : Type u} [MeasurableSpace X]
    (D : Digraph X) (hpred : D.MeasurablePredecessors) (hcolor : D.FinitelyColorable) :
    ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A := by
  obtain ⟨k, hk⟩ := hcolor
  exact existsQuasiKernel_of_measurablePredecessors_color k D hpred hk

theorem existsPartiteDominatingSet_of_measurablePredecessors (n : ℕ) :
    ∀ {X : Type u} [MeasurableSpace X] (D : Digraph X),
      D.MeasurablePredecessors → D.OutdegreeLE n → D.FinitelyColorable →
      D.HasBorelPartiteDominatingSet (n + 1) := by
  induction n with
  | zero =>
    intro X _ D _ hdegree _
    refine ⟨univ, MeasurableSet.univ, ?_, fun x => D.reachesWithin_self (mem_univ x) 1⟩
    apply (D.induce univ).hasColoring_of_independent
    intro x y _ _
    exact D.arc_not_of_outdegreeLE_zero hdegree
  | succ n ih =>
    intro X _ D hpred hdegree hcolor
    obtain ⟨A, hAm, hAi, hAr⟩ := D.existsQuasiKernel_of_measurablePredecessors hpred hcolor
    let T : Set X := Aᶜ ∩ (D.kernelPred A)ᶜ
    have hTm : MeasurableSet T := hAm.compl.inter (hpred A hAm).compl
    have hTn : (D.induce T).OutdegreeLE n := by
      apply D.outdegreeLE_induce_of_missing n hdegree T
      intro x
      rcases D.reachesWithin_two_iff.mp (hAr x) with ha | hp | ⟨y, hy, hxy⟩
      · exact (x.property.1 ha).elim
      · exact (x.property.2 hp).elim
      · exact ⟨y, fun h => h.2 hy, hxy⟩
    obtain ⟨B', hB'm, hBc, hBr⟩ := ih (D.induce T) (D.measurablePredecessors_induce hpred hTm)
      hTn (D.finitelyColorable_induce hcolor T)
    let B : Set X := Subtype.val '' B'
    have hBm : MeasurableSet B := hTm.subtype_image hB'm
    have hBT : B ⊆ T := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hAB : Disjoint B A := Set.disjoint_left.mpr fun _ hb ha => (hBT hb).1 ha
    have hAc : (D.induce A).HasColoring 1 := by
      apply (D.induce A).hasColoring_of_independent
      intro x y _ _
      exact hAi x.property y.property
    let M : Set X := B ∪ A
    refine ⟨M, hBm.union hAm, D.hasColoring_induce_union_disjoint hBm hAm hAB
      (D.hasColoring_induce_image hBc) hAc, ?_⟩
    intro x
    by_cases hxt : x ∈ T
    · exact D.reachesWithin_mono (fun _ hb => Or.inl hb) le_rfl
        (D.reachesWithin_induce_image (hBr ⟨x, hxt⟩))
    by_cases hxa : x ∈ A
    · exact D.reachesWithin_self (Or.inr hxa : x ∈ M) 1
    · have hxp : x ∈ D.kernelPred A := by
        by_contra hx
        exact hxt ⟨hxa, hx⟩
      obtain ⟨y, hy, hxy⟩ := hxp
      exact D.reachesWithin_next hxy (Or.inr hy : y ∈ M)

theorem hasColoring_triangular_of_measurablePredecessors (n : ℕ) :
    ∀ {X : Type u} [MeasurableSpace X] (D : Digraph X),
      D.MeasurablePredecessors → D.OutdegreeLE n → D.FinitelyColorable →
      D.HasColoring ((n + 1) * (n + 2) / 2) := by
  induction n with
  | zero =>
    intro X _ D _ hdegree _
    apply D.hasColoring_of_independent
    intro x y _ _
    exact D.arc_not_of_outdegreeLE_zero hdegree
  | succ n ih =>
    intro X _ D hpred hdegree hcolor
    obtain ⟨M, hMm, hMc, hMr⟩ :=
      existsPartiteDominatingSet_of_measurablePredecessors (n + 1) D hpred hdegree hcolor
    have hCn : (D.induce Mᶜ).OutdegreeLE n := by
      apply D.outdegreeLE_induce_of_missing n hdegree Mᶜ
      intro x
      rcases D.reachesWithin_one_iff.mp (hMr x) with hm | ⟨y, hy, hxy⟩
      · exact (x.property hm).elim
      · exact ⟨y, fun hc => hc hy, hxy⟩
    have hCc := ih (D.induce Mᶜ) (D.measurablePredecessors_induce hpred hMm.compl)
      hCn (D.finitelyColorable_induce hcolor _)
    have hd : Disjoint M Mᶜ := disjoint_compl_right
    have h := D.hasColoring_induce_union_disjoint hMm hMm.compl hd hMc hCc
    rw [union_compl_self] at h
    have ht : (n + 1 + 1) + (n + 1) * (n + 2) / 2 =
        (n + 1 + 1) * (n + 1 + 2) / 2 := by
      have he : (n + 1 + 1) * (n + 1 + 2) =
          2 * (n + 1 + 1) + (n + 1) * (n + 2) := by
        simp only [Nat.mul_add, Nat.add_mul]
        omega
      rw [he]
      omega
    rw [← ht]
    exact D.hasColoring_of_induce_univ h

end Digraph
end BorelGraphMission

end

section

/- From BorelGraphMission.KernelSharpness. -/

/-! The triangle obstruction for an equivariant Borel partition. -/

set_option autoImplicit false

namespace BorelGraphMission

open Set

universe u

/-- The obstruction transfers from the Borel partition property of the action
to failure of a Borel partite dominating set. -/
theorem no_partiteDominatingSet_of_triangle_partition {X : Type u} [MeasurableSpace X]
    {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (hfixed : ∀ i x, f i x ≠ x)
    (hcycle : ∀ i x, f i (f i (f i x)) = x)
    (hpartition : ∀ c : X → Fin n, (∀ i, MeasurableSet (c ⁻¹' {i})) →
      ∃ x i, c x = i ∧ c (f i x) = i ∧ c (f i (f i x)) = i) :
    ¬ (mapDigraph f).HasBorelPartiteDominatingSet n := by
  classical
  let D := mapDigraph f
  rintro ⟨A, hA, ⟨c, hc, hproper⟩, hdom⟩
  let P (k : ℕ) (x : X) : Prop :=
    (∃ hx : x ∈ A, (c ⟨x, hx⟩).val = k) ∨
      (x ∉ A ∧ ∃ i : Fin n, i.val = k ∧ f i x ∈ A)
  have hP (k : ℕ) : MeasurableSet {x : X | P k x} := by
    have h₁ : MeasurableSet {x : X | ∃ hx : x ∈ A, (c ⟨x, hx⟩).val = k} := by
      by_cases hk : k < n
      · convert hA.subtype_image (hc ⟨k, hk⟩) using 1
        ext x
        constructor
        · rintro ⟨hx, h⟩
          exact ⟨⟨x, hx⟩, Fin.ext h, rfl⟩
        · rintro ⟨⟨x, hx⟩, h, rfl⟩
          exact ⟨hx, congrArg Fin.val h⟩
      · have he : {x : X | ∃ hx : x ∈ A, (c ⟨x, hx⟩).val = k} = ∅ := by
          ext x
          refine ⟨?_, fun h => h.elim⟩
          rintro ⟨hx, he⟩
          exact (hk (he ▸ (c ⟨x, hx⟩).isLt)).elim
        rw [he]
        exact MeasurableSet.empty
    have h₂ : MeasurableSet {x : X | ∃ i : Fin n, i.val = k ∧ f i x ∈ A} := by
      by_cases hk : k < n
      · convert hf ⟨k, hk⟩ hA using 1
        ext x
        constructor
        · rintro ⟨i, hi, hx⟩
          exact (Fin.ext hi : i = ⟨k, hk⟩) ▸ hx
        · exact fun hx => ⟨⟨k, hk⟩, rfl, hx⟩
      · have he : {x : X | ∃ i : Fin n, i.val = k ∧ f i x ∈ A} = ∅ := by
          ext x
          refine ⟨?_, fun h => h.elim⟩
          rintro ⟨i, he, _⟩
          exact (hk (he ▸ i.isLt)).elim
        rw [he]
        exact MeasurableSet.empty
    exact h₁.union (hA.compl.inter h₂)
  have hex (x : X) : ∃ k, P k x := by
    rcases D.reachesWithin_one_iff.mp (hdom x) with hx | ⟨y, hy, _, i, rfl⟩
    · exact ⟨_, Or.inl ⟨hx, rfl⟩⟩
    · by_cases hx : x ∈ A
      · exact ⟨_, Or.inl ⟨hx, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨hx, i, rfl, hy⟩⟩
  have hPlt {k : ℕ} {x : X} (h : P k x) : k < n := by
    rcases h with ⟨hx, rfl⟩ | ⟨_, i, rfl, _⟩
    · exact (c ⟨x, hx⟩).isLt
    · exact i.isLt
  let L (x : X) : Fin n :=
    ⟨Nat.find (hex x), hPlt (Nat.find_spec (hex x))⟩
  have hLspec (x : X) : P (L x).val x := Nat.find_spec (hex x)
  have hLm (i : Fin n) : MeasurableSet (L ⁻¹' {i}) := by
    have hfind : Measurable (fun x => Nat.find (hex x)) := measurable_find hex hP
    convert hfind (measurableSet_singleton i.val) using 1
    ext x
    exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have hmem {x : X} {i : Fin n} (hl : L x = i) (hx : x ∈ A) : c ⟨x, hx⟩ = i := by
    rw [← hl]
    rcases hLspec x with ⟨hx', hc'⟩ | ⟨hna, _⟩
    · exact Fin.ext hc'
    · exact (hna hx).elim
  have hstep {x : X} {i : Fin n} (hl : L x = i) (hl' : L (f i x) = i) :
      f i x ∈ A ↔ x ∉ A := by
    constructor
    · intro hy hx
      have harc : D.Arc x (f i x) := ⟨(hfixed i x).symm, i, rfl⟩
      exact (hproper ⟨x, hx⟩ ⟨f i x, hy⟩ harc)
        ((hmem hl hx).trans (hmem hl' hy).symm)
    · intro hx
      rcases hLspec x with ⟨hxa, _⟩ | ⟨_, j, hj, hja⟩
      · exact (hx hxa).elim
      · have he : j = i := Fin.ext (hj.trans (congrArg Fin.val hl))
        exact he ▸ hja
  obtain ⟨x, i, h₀, h₁, h₂⟩ := hpartition L hLm
  have h₃ : L (f i (f i (f i x))) = i := by simpa only [hcycle] using h₀
  have s₁ := hstep h₀ h₁
  have s₂ := hstep h₁ h₂
  have s₃ := hstep h₂ h₃
  rw [hcycle] at s₃
  tauto

/-- The directed 3-cycle is the sharpness witness at out-degree one. -/
theorem borelPartiteDominatingSetSharp_one :
    ∃ (X : Type) (m : MeasurableSpace X),
      letI : MeasurableSpace X := m
      StandardBorelSpace X ∧
      ∃ D : Digraph X, D.IsBorel ∧ D.IsLocallyCountable ∧ D.OutdegreeLE 1 ∧
        (∀ x : X, Nat.card {y : X // D.Arc x y} = 1) ∧ D.FinitelyColorable ∧
        ¬ D.HasBorelPartiteDominatingSet 1 := by
  let f : Fin 1 → Fin 3 → Fin 3 := fun _ x => x + 1
  let D := mapDigraph f
  have hfx (i : Fin 1) (x : Fin 3) : f i x ≠ x := by
    fin_cases x <;> decide
  have harc (x y : Fin 3) : D.Arc x y ↔ f 0 x = y := by
    constructor
    · rintro ⟨_, i, hi⟩
      rw [Subsingleton.elim i (0 : Fin 1)] at hi
      exact hi
    · rintro rfl
      exact ⟨(hfx 0 x).symm, 0, rfl⟩
  have hs (x : Fin 3) : {y | D.Arc x y} = {f 0 x} := by
    ext y
    exact (harc x y).trans eq_comm
  refine ⟨Fin 3, inferInstance, inferInstance, D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.to_countable _).measurableSet
  · exact fun x => Set.to_countable _
  · intro x
    rw [hs x, Set.encard_singleton]
    norm_num
  · intro x
    change Nat.card ↑{y | D.Arc x y} = 1
    rw [Nat.card_coe_set_eq, hs x, Set.ncard_singleton]
  · exact ⟨3, id, fun i => measurableSet_singleton i, fun x y h =>
      fun he => D.loopless y ((show x = y from he) ▸ h)⟩
  · apply no_partiteDominatingSet_of_triangle_partition f
      (fun i => measurable_of_countable (f i)) hfx
    · intro i x
      fin_cases x <;> decide
    · intro c _
      exact ⟨0, 0, Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim ..⟩

end BorelGraphMission

end

section

/- From BorelGraphMission.KernelSingleFunction. -/

/-! For one map, first hitting times of a recurrent independent set give three colors. -/

set_option autoImplicit false

namespace BorelGraphMission

universe u

open Set
open scoped Function

variable {X : Type u}

/-- The digraph generated by a single self-map. -/
abbrev singleMapDigraph (f : X → X) : Digraph X :=
  mapDigraph (fun _ : Fin 1 => f)

theorem singleMapDigraph_arc_iff (f : X → X) (x y : X) :
    (singleMapDigraph f).Arc x y ↔ x ≠ y ∧ f x = y := by
  constructor
  · rintro ⟨hne, _, he⟩
    exact ⟨hne, he⟩
  · rintro ⟨hne, he⟩
    exact ⟨hne, 0, he⟩

theorem singleMapDigraph_measurablePredecessors [MeasurableSpace X] [MeasurableEq X]
    (f : X → X) (hf : Measurable f) : (singleMapDigraph f).MeasurablePredecessors := by
  intro S hS
  have he : (singleMapDigraph f).kernelPred S = (f ⁻¹' S) \ {x | x = f x} := by
    ext x
    constructor
    · rintro ⟨_, hy, hxy⟩
      obtain ⟨hne, rfl⟩ := (singleMapDigraph_arc_iff f _ _).mp hxy
      exact ⟨hy, hne⟩
    · rintro ⟨hx, hne⟩
      exact ⟨f x, hx, (singleMapDigraph_arc_iff f _ _).mpr ⟨hne, rfl⟩⟩
  rw [he]
  exact (hf hS).diff (measurableSet_eq_fun measurable_id hf)

theorem singleMapDigraph_reaches_iff_iterate_mem_imp (f : X → X) {A : Set X} {x : X}
    (h : (singleMapDigraph f).Reaches x A) : ∃ n : ℕ, f^[n] x ∈ A := by
  obtain ⟨_, n, _, w, _, hx, hw, hs⟩ := h
  have hi (i : Fin (n + 1)) : w i = f^[i.val] x := by
    induction i using Fin.induction with
    | zero => simpa using hx
    | succ i ih =>
      rw [Fin.val_succ, Function.iterate_succ_apply']
      exact ((singleMapDigraph_arc_iff f _ _).mp (hs i)).2.symm.trans (congrArg f ih)
  exact ⟨n, (hi (Fin.last n)) ▸ hw⟩

theorem singleMapDigraph_hasColoring_three_of_recurrent [MeasurableSpace X] (f : X → X)
    (hf : Measurable f) (A : Set X) (hA : MeasurableSet A)
    (hi : (singleMapDigraph f).IsIndependent A)
    (hr : ∀ x : X, (singleMapDigraph f).Reaches x A) :
    (singleMapDigraph f).HasColoring 3 := by
  classical
  have hhit (x : X) : ∃ n : ℕ, f^[n] x ∈ A :=
    singleMapDigraph_reaches_iff_iterate_mem_imp f (hr x)
  let d (x : X) := Nat.find (hhit x)
  have hd (x : X) : f^[d x] x ∈ A := Nat.find_spec (hhit x)
  have hmin (x : X) (m : ℕ) (h : f^[m] x ∈ A) : d x ≤ m := Nat.find_min' (hhit x) h
  have hzero (x : X) : d x = 0 ↔ x ∈ A := by
    constructor
    · intro h
      simpa [h] using hd x
    · intro h
      exact Nat.eq_zero_of_le_zero (hmin x 0 (by simpa using h))
  have hnext (x : X) (hx : x ∉ A) : d x = d (f x) + 1 := by
    have h₁ : d x ≤ d (f x) + 1 := hmin x _ (by
      rw [Function.iterate_succ_apply]
      exact hd (f x))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun h => hx ((hzero x).mp h))
    have h₂ : d (f x) ≤ k := hmin _ _ (by
      have hh := hd x
      rw [hk, Function.iterate_succ_apply] at hh
      exact hh)
    omega
  have hm : Measurable d := measurable_find hhit (fun n => (hf.iterate n) hA)
  let color (r : ℕ) : Fin 3 :=
    if r = 0 then 0 else ⟨r % 2 + 1, by omega⟩
  have hg : Measurable (color ∘ d) := (measurable_of_countable color).comp hm
  refine ⟨color ∘ d, fun i => hg (measurableSet_singleton i), ?_⟩
  intro x y hxy
  obtain ⟨hne, hef⟩ := (singleMapDigraph_arc_iff f x y).mp hxy
  by_cases hx : x ∈ A
  · have hy : d y ≠ 0 := fun h => hi hx ((hzero y).mp h) hxy
    intro he
    have hv := congrArg Fin.val he
    simp [color, (hzero x).mpr hx, hy] at hv
  · have heq : d x = d y + 1 := hef ▸ hnext x hx
    intro he
    have hv := congrArg Fin.val he
    by_cases hy : d y = 0
    · simp [heq, hy, color] at hv
    · have hx' : d x ≠ 0 := by omega
      simp [color, hy, hx'] at hv
      omega

/-- Wang, Proposition 3.2. Finite Borel colorability is equivalent to a Borel
three-coloring and to each of the three independent recurrence conditions. -/
theorem singleFunctionColoringRecurrent {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] (f : X → X) (hf : Measurable f)
    (_hCountable : ∀ y : X, (f ⁻¹' {y}).Countable) :
    let D := mapDigraph (fun _ : Fin 1 => f)
    (D.FinitelyColorable ↔ D.HasColoring 3) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∃ d : ℕ, ∀ x, D.ReachesWithin x A d) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∀ x, D.Reaches x A) := by
  let D := singleMapDigraph f
  change
    (D.FinitelyColorable ↔ D.HasColoring 3) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∃ d : ℕ, ∀ x, D.ReachesWithin x A d) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∀ x, D.Reaches x A)
  have h₁₄ : D.FinitelyColorable → ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A :=
    D.existsQuasiKernel_of_measurablePredecessors (singleMapDigraph_measurablePredecessors f hf)
  have h₄₃ : (∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A) →
      ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
        ∃ d : ℕ, ∀ x, D.ReachesWithin x A d := by
    rintro ⟨A, hm, hi, hr⟩
    exact ⟨A, hm, hi, 2, hr⟩
  have h₃₅ : (∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∃ d : ℕ, ∀ x, D.ReachesWithin x A d) →
      ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧ ∀ x, D.Reaches x A := by
    rintro ⟨A, hm, hi, d, hr⟩
    exact ⟨A, hm, hi, fun x => ⟨d, hr x⟩⟩
  have h₅₂ : (∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧ ∀ x, D.Reaches x A) →
      D.HasColoring 3 := by
    rintro ⟨A, hm, hi, hr⟩
    exact singleMapDigraph_hasColoring_three_of_recurrent f hf A hm hi hr
  have h₂₁ : D.HasColoring 3 → D.FinitelyColorable := fun h => ⟨3, h⟩
  exact ⟨⟨h₅₂ ∘ h₃₅ ∘ h₄₃ ∘ h₁₄, h₂₁⟩, ⟨h₄₃ ∘ h₁₄, h₂₁ ∘ h₅₂ ∘ h₃₅⟩,
    ⟨h₁₄, h₂₁ ∘ h₅₂ ∘ h₃₅ ∘ h₄₃⟩, ⟨h₃₅ ∘ h₄₃ ∘ h₁₄, h₂₁ ∘ h₅₂⟩⟩

end BorelGraphMission

end

section

/- From BorelGraphMission.KernelSharpnessMaps. -/

/-! The sharpness witness from a Borel action by a family of three-cycles. -/
set_option autoImplicit false

namespace BorelGraphMission

open Set

private theorem triangle_map_borel {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i)) :
    (mapDigraph f).IsBorel := by
  have h : {z : X × X | (mapDigraph f).Arc z.1 z.2} =
      {z : X × X | z.1 ≠ z.2} ∩ ⋃ i : Fin n, {z : X × X | f i z.1 = z.2} := by
    ext z
    simp [mapDigraph]
  rw [Digraph.IsBorel, h]
  exact (measurableSet_eq_fun measurable_fst measurable_snd).compl.inter
    (MeasurableSet.iUnion fun i => measurableSet_eq_fun ((hf i).comp measurable_fst) measurable_snd)

private theorem triangle_map_arc_finite {X : Type} {n : ℕ} (f : Fin n → X → X)
    (hcycle : ∀ i x, f i (f i (f i x)) = x) :
    (mapDigraph f).IsLocallyCountable := by
  intro x
  have h : {y | (mapDigraph f).Adj x y} ⊆
      Set.range (fun i => f i x) ∪ Set.range (fun i => f i (f i x)) := by
    intro y hy
    rcases hy with ⟨_, i, rfl⟩ | ⟨_, i, hi⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, hi ▸ hcycle i y⟩
  exact ((Set.finite_range _).union (Set.finite_range _)).countable.mono h

private theorem triangle_map_outdegree {X : Type} {n : ℕ} (f : Fin n → X → X)
    (hfixed : ∀ i x, f i x ≠ x) (hdistinct : ∀ x, Function.Injective (fun i => f i x)) (x : X) :
    {y : X | (mapDigraph f).Arc x y}.encard = n ∧
      Nat.card {y : X // (mapDigraph f).Arc x y} = n := by
  let map : Fin n → {y : X // (mapDigraph f).Arc x y} := fun i =>
    ⟨f i x, (hfixed i x).symm, i, rfl⟩
  have hm : Function.Bijective map := by
    refine ⟨fun i j he => hdistinct x (congrArg Subtype.val he), ?_⟩
    rintro ⟨y, _, i, rfl⟩
    exact ⟨i, rfl⟩
  constructor
  · change ENat.card {y : X // (mapDigraph f).Arc x y} = _
    rw [← ENat.card_congr (Equiv.ofBijective map hm), ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
  · rw [← Nat.card_congr (Equiv.ofBijective map hm), Nat.card_fin]

private theorem has_three_colors_of_period_three {X : Type} [MeasurableSpace X]
    [StandardBorelSpace X] (f : X → X) (hf : Measurable f) (hfixed : ∀ x, f x ≠ x)
    (hcycle : ∀ x, f (f (f x)) = x) : (singleMapDigraph f).HasColoring 3 := by
  obtain ⟨e, he⟩ := MeasureTheory.exists_measurableEmbedding_real X
  let M : Set X := {x | e x < e (f x) ∧ e x < e (f (f x))}
  have hM : MeasurableSet M :=
    (measurableSet_lt he.measurable (he.measurable.comp hf)).inter
      (measurableSet_lt he.measurable (he.measurable.comp (hf.comp hf)))
  have hneq (x : X) : f (f x) ≠ x := fun hx =>
    hfixed x ((congrArg f hx).symm.trans (hcycle x))
  have hInd : (singleMapDigraph f).IsIndependent M := by
    intro x y hx hy hxy
    obtain ⟨_, rfl⟩ := (singleMapDigraph_arc_iff f x y).mp hxy
    have hlt : e (f x) < e (f (f (f x))) := hy.2
    rw [hcycle] at hlt
    exact (not_lt_of_ge hx.1.le) hlt
  apply singleMapDigraph_hasColoring_three_of_recurrent f hf M hM hInd
  intro x
  have hhit : x ∈ M ∨ f x ∈ M ∨ f (f x) ∈ M := by
    have h₁ : e x ≠ e (f x) := fun h => (hfixed x).symm (he.injective h)
    have h₂ : e (f x) ≠ e (f (f x)) := fun h => (hfixed (f x)).symm (he.injective h)
    have h₃ : e x ≠ e (f (f x)) := fun h => (hneq x).symm (he.injective h)
    change _ ∨ _ ∨ _
    simp only [M, mem_setOf_eq, hcycle]
    rcases lt_or_gt_of_ne h₁ with a | a <;>
      rcases lt_or_gt_of_ne h₂ with b | b <;>
      rcases lt_or_gt_of_ne h₃ with c | c <;>
      first
      | exact Or.inl ⟨a, c⟩
      | exact Or.inr (Or.inl ⟨b, a⟩)
      | exact Or.inr (Or.inr ⟨c, b⟩)
      | linarith only [a, b, c]
  have h₁ : (singleMapDigraph f).Arc x (f x) :=
    (singleMapDigraph_arc_iff f _ _).mpr ⟨(hfixed x).symm, rfl⟩
  have h₂ : (singleMapDigraph f).Arc (f x) (f (f x)) :=
    (singleMapDigraph_arc_iff f _ _).mpr ⟨(hfixed (f x)).symm, rfl⟩
  rcases hhit with h | h | h
  · exact ⟨0, (singleMapDigraph f).reachesWithin_self h 0⟩
  · exact ⟨1, (singleMapDigraph f).reachesWithin_next h₁ h⟩
  · exact ⟨2, (singleMapDigraph f).reachesWithin_next_next h₁ h₂ h⟩

private theorem triangle_map_finitelyColorable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i)) (hfixed : ∀ i x, f i x ≠ x)
    (hcycle : ∀ i x, f i (f i (f i x)) = x) : (mapDigraph f).FinitelyColorable := by
  classical
  choose c hcm hcp using fun i => has_three_colors_of_period_three (f i) (hf i) (hfixed i) (hcycle i)
  let e := Fintype.equivFin (Fin n → Fin 3)
  refine ⟨_, fun x => e (fun i => c i x), ?_, ?_⟩
  · intro a
    have h : (fun x => e (fun i => c i x)) ⁻¹' {a} =
        ⋂ i : Fin n, (c i) ⁻¹' {(e.symm a) i} := by
      ext x
      simp [← e.eq_symm_apply, funext_iff]
    rw [h]
    exact MeasurableSet.iInter fun i => hcm i _
  · rintro x y ⟨hxy, i, hfi⟩ he
    exact hcp i x y ((singleMapDigraph_arc_iff (f i) x y).mpr ⟨hxy, hfi⟩)
      (congrFun (e.injective he) i)

/-- A Borel triangle partition property supplies the exact out-degree sharpness witness. -/
theorem borelPartiteDominatingSetSharp_of_triangle_partition {X : Type} [MeasurableSpace X]
    [StandardBorelSpace X] {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (hfixed : ∀ i x, f i x ≠ x) (hcycle : ∀ i x, f i (f i (f i x)) = x)
    (hdistinct : ∀ x, Function.Injective (fun i => f i x))
    (hpartition : ∀ c : X → Fin n, (∀ i, MeasurableSet (c ⁻¹' {i})) →
      ∃ x i, c x = i ∧ c (f i x) = i ∧ c (f i (f i x)) = i) :
    ∃ (Y : Type) (m : MeasurableSpace Y),
      letI : MeasurableSpace Y := m
      StandardBorelSpace Y ∧
      ∃ D : Digraph Y, D.IsBorel ∧ D.IsLocallyCountable ∧ D.OutdegreeLE n ∧
        (∀ x : Y, Nat.card {y : Y // D.Arc x y} = n) ∧ D.FinitelyColorable ∧
        ¬ D.HasBorelPartiteDominatingSet n := by
  refine ⟨X, ‹MeasurableSpace X›, ‹StandardBorelSpace X›, mapDigraph f,
    triangle_map_borel f hf, triangle_map_arc_finite f hcycle, ?_, ?_,
    triangle_map_finitelyColorable f hf hfixed hcycle,
    no_partiteDominatingSet_of_triangle_partition f hf hfixed hcycle hpartition⟩
  · exact fun x => (triangle_map_outdegree f hfixed hdistinct x).1.le
  · exact fun x => (triangle_map_outdegree f hfixed hdistinct x).2

end BorelGraphMission

end

section

/- From BorelGraphMission.KernelFreeProduct. -/

/-! The cyclic free-product shifts and their finite palettes. -/
set_option autoImplicit false

namespace BorelGraphMission.KernelShift

open Function Set
open Monoid.CoprodI

abbrev Factor := Multiplicative (ZMod 3)
abbrev Factors (n : ℕ) : Fin n → Type := fun _ => Factor
abbrev Group (n : ℕ) := Monoid.CoprodI (Factors n)
abbrev Coord (n : ℕ) := Group n × Fin n
abbrev Config (n : ℕ) := Coord n → Fin 3

def factorGen : Factor := Multiplicative.ofAdd 1

def letter {n : ℕ} (i : Fin n) : Factor →* Group n := Monoid.CoprodI.of (M := Factors n) (i := i)

def generator {n : ℕ} (i : Fin n) : Group n := letter i factorGen

instance countableGroup (n : ℕ) : Countable (Group n) := by
  letI : ∀ i : Fin n, Countable (Factors n i) := fun _ =>
    inferInstanceAs (Countable (ZMod 3))
  have h : Injective (fun g : Group n => (Word.equiv (M := Factors n) g).toList) :=
    fun _ _ he => Word.equiv.injective (Word.ext he)
  exact h.countable

theorem factorGen_ne : factorGen ≠ 1 := by decide

theorem generator_ne_one {n : ℕ} (i : Fin n) : generator i ≠ 1 := by
  intro h
  have he : letter i factorGen = letter i 1 := h.trans (map_one _).symm
  exact factorGen_ne (Monoid.CoprodI.of_injective (M := Factors n) i he)

theorem generator_cube {n : ℕ} (i : Fin n) : generator i ^ 3 = 1 := by
  rw [generator, ← map_pow]
  have h : factorGen ^ 3 = 1 := by decide
  rw [h, map_one]

theorem generator_inj {n : ℕ} : Injective (generator (n := n)) := by
  intro i j h
  let F (i : Fin n) : Word (Factors n) :=
    Word.cons (i := i) factorGen Word.empty (by simp [Word.fstIdx]) factorGen_ne
  have hg (i : Fin n) : (F i).prod = generator i := by simp [F, generator, letter]
  have hw : (Word.equiv (M := Factors n)).symm (F i) = Word.equiv.symm (F j) :=
    (hg i).trans (h.trans (hg j).symm)
  have hh := (Word.equiv (M := Factors n)).symm.injective hw
  have he := congrArg Word.fstIdx hh
  simpa [F] using he

/-- A shift acts by reindexing configurations. -/
def shift {n : ℕ} (g : Group n) (x : Config n) : Config n :=
  fun i => x (g⁻¹ * i.1, i.2)

@[simp] theorem shift_one {n : ℕ} (x : Config n) : shift 1 x = x := by
  funext i
  rcases i with ⟨g, j⟩
  simp [shift]

@[simp] theorem shift_mul {n : ℕ} (g h : Group n) (x : Config n) :
    shift (g * h) x = shift g (shift h x) := by
  funext i
  simp [shift, mul_assoc]

theorem measurable_shift {n : ℕ} (g : Group n) : Measurable (shift g) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (g⁻¹ * i.1, i.2))

def free {n : ℕ} : Set (Config n) :=
  {x | ∀ g : Group n, g ≠ 1 → shift g x ≠ x}

theorem free_measurable (n : ℕ) : MeasurableSet (free (n := n)) := by
  have h : free (n := n) = ⋂ g : {g : Group n // g ≠ 1}, {x | shift g.val x ≠ x} := by
    ext x
    rw [mem_iInter]
    exact ⟨fun hx g => hx g.val g.property, fun hx g hg => hx ⟨g, hg⟩⟩
  rw [h]
  exact MeasurableSet.iInter fun g =>
    (measurableSet_eq_fun (measurable_shift g.val) measurable_id).compl

abbrev FreeConfig (n : ℕ) := (free (n := n) : Set (Config n))

instance standardBorelFree (n : ℕ) : StandardBorelSpace (FreeConfig n) :=
  (free_measurable n).standardBorel

theorem shift_mem_free {n : ℕ} {x : Config n} (hx : x ∈ free) (g : Group n) :
    shift g x ∈ free := by
  intro h hne he
  have hn : g⁻¹ * h * g ≠ 1 := by
    intro hn
    apply hne
    have h' := congrArg (fun a => g * a * g⁻¹) hn
    simpa [mul_assoc] using h'
  apply hx _ hn
  calc
    shift (g⁻¹ * h * g) x = shift g⁻¹ (shift h (shift g x)) := by
      rw [mul_assoc, shift_mul, shift_mul]
    _ = shift g⁻¹ (shift g x) := congrArg (shift g⁻¹) he
    _ = x := by rw [← shift_mul, inv_mul_cancel, shift_one]

def freeShift {n : ℕ} (g : Group n) (x : FreeConfig n) : FreeConfig n :=
  ⟨shift g x.val, shift_mem_free x.property g⟩

@[simp] theorem freeShift_one {n : ℕ} (x : FreeConfig n) : freeShift 1 x = x :=
  Subtype.ext (shift_one x.val)

@[simp] theorem freeShift_mul {n : ℕ} (g h : Group n) (x : FreeConfig n) :
    freeShift (g * h) x = freeShift g (freeShift h x) :=
  Subtype.ext (shift_mul g h x.val)

theorem measurable_freeShift {n : ℕ} (g : Group n) : Measurable (freeShift g) :=
  ((measurable_shift g).comp measurable_subtype_coe).subtype_mk

theorem freeShift_variation_injective {n : ℕ} (x : FreeConfig n) :
    Injective (fun g : Group n => freeShift g x) := by
  intro g h he
  by_contra hne
  have hh : h⁻¹ * g ≠ 1 := fun h' => hne ((inv_mul_eq_one.mp h').symm)
  apply x.property _ hh
  have hh' := congrArg (shift h⁻¹) (congrArg Subtype.val he)
  change shift h⁻¹ (shift g x.val) = shift h⁻¹ (shift h x.val) at hh'
  simpa only [← shift_mul, inv_mul_cancel, shift_one] using hh'

theorem generator_shift_fixed_free {n : ℕ} (i : Fin n) (x : FreeConfig n) :
    freeShift (generator i) x ≠ x := by
  intro he
  exact generator_ne_one i (freeShift_variation_injective x (he.trans (freeShift_one x).symm))

theorem generator_shift_cycle {n : ℕ} (i : Fin n) (x : FreeConfig n) :
    freeShift (generator i) (freeShift (generator i) (freeShift (generator i) x)) = x := by
  rw [← freeShift_mul, ← freeShift_mul, ← pow_two, ← pow_succ,
    generator_cube, freeShift_one]

/-- The graph construction and cardinality conclusions from the cyclic partition lemma. -/
theorem sharpness_of_free_triangle_partition {n : ℕ}
    (hpartition : ∀ c : FreeConfig n → Fin n, (∀ i, MeasurableSet (c ⁻¹' {i})) →
      ∃ x i, c x = i ∧ c (freeShift (generator i) x) = i ∧
        c (freeShift (generator i) (freeShift (generator i) x)) = i) :
    ∃ (X : Type) (m : MeasurableSpace X),
      letI : MeasurableSpace X := m
      StandardBorelSpace X ∧
      ∃ D : Digraph X, D.IsBorel ∧ D.IsLocallyCountable ∧ D.OutdegreeLE n ∧
        (∀ x : X, Nat.card {y : X // D.Arc x y} = n) ∧ D.FinitelyColorable ∧
        ¬ D.HasBorelPartiteDominatingSet n :=
  borelPartiteDominatingSetSharp_of_triangle_partition
    (fun i => freeShift (generator i)) (fun i => measurable_freeShift (generator i))
    generator_shift_fixed_free generator_shift_cycle
    (fun x => (freeShift_variation_injective x).comp generator_inj) hpartition


open Monoid.CoprodI

/-- The reduced word normal form. -/
def word {n : ℕ} (g : Group n) : Word (Factors n) := Word.equiv g

@[simp] theorem word_prod {n : ℕ} (w : Word (Factors n)) : word w.prod = w :=
  Word.equiv.apply_symm_apply w

@[simp] theorem prod_word {n : ℕ} (g : Group n) : (word g).prod = g :=
  Word.equiv.symm_apply_apply g

theorem word_lmul {n : ℕ} (g h : Group n) : word (g * h) = g • word h := by
  apply (Word.equiv (M := Factors n)).symm.injective
  change (word (g * h)).prod = (g • word h).prod
  rw [Word.prod_smul, prod_word, prod_word]

/-- A coordinate owned by the factor of its first letter, with the second coordinate
selecting the owner for the empty word. -/
def owner {n : ℕ} (c : Coord n) : Fin n :=
  (word c.1).fstIdx.getD c.2

/-- The length of the reduced word controlling when a coordinate is played. -/
def level {n : ℕ} (c : Coord n) : ℕ := (word c.1).toList.length

def splitWord {n : ℕ} (i : Fin n) (g : Group n) : Word.Pair (Factors n) i :=
  Word.equivPair i (word g)

theorem splitWord_lmul {n : ℕ} (i : Fin n) (a : Factor) (g : Group n) :
    splitWord i (letter i a * g) =
      { splitWord i g with head := a * (splitWord i g).head } := by
  rw [splitWord, word_lmul]
  exact Word.equivPair_smul_same (M := Factors n) (i := i) a (word g)

theorem splitWord_rcons {n : ℕ} (i : Fin n) (g : Group n) :
    Word.rcons (splitWord i g) = word g :=
  (Word.equivPair i).symm_apply_apply _

def tailCoord {n : ℕ} (i : Fin n) (c : Coord n) : Coord n :=
  ((splitWord i c.1).tail.prod, c.2)

def rootCoord {n : ℕ} (i : Fin n) (c : Coord n) : Prop :=
  (splitWord i c.1).tail = Word.empty ∧ c.2 = i

instance rootCoordDecidable {n : ℕ} (i : Fin n) (c : Coord n) : Decidable (rootCoord i c) :=
  inferInstanceAs (Decidable ((splitWord i c.1).tail = Word.empty ∧ c.2 = i))

@[simp] theorem tailCoord_lmul {n : ℕ} (i : Fin n) (a : Factor) (c : Coord n) :
    tailCoord i (letter i a * c.1, c.2) = tailCoord i c := by
  simp only [tailCoord, splitWord_lmul]

@[simp] theorem rootCoord_lmul {n : ℕ} (i : Fin n) (a : Factor) (c : Coord n) :
    rootCoord i (letter i a * c.1, c.2) ↔ rootCoord i c := by
  simp only [rootCoord, splitWord_lmul]

theorem splitWord_of_owner_ne {n : ℕ} {i : Fin n} {c : Coord n} (h : owner c ≠ i) :
    splitWord i c.1 = ⟨1, word c.1, fun hc => h (by simp [owner, hc])⟩ :=
  Word.equivPair_eq_of_fstIdx_ne _

theorem rootCoord_owner {n : ℕ} {i : Fin n} {c : Coord n} (h : rootCoord i c) :
    owner c = i := by
  have hw := splitWord_rcons i c.1
  by_cases he : (splitWord i c.1).head = 1
  · rw [Word.rcons, dif_pos he, h.1] at hw
    simp [owner, ← hw, Word.fstIdx, h.2]
  · rw [Word.rcons, dif_neg he] at hw
    simp [owner, ← hw]

theorem tailCoord_eq_of_owner_ne {n : ℕ} {i : Fin n} {c : Coord n} (h : owner c ≠ i) :
    tailCoord i c = c := by
  rcases c with ⟨g, j⟩
  rw [tailCoord, splitWord_of_owner_ne h, prod_word]

theorem level_tailCoord_lt {n : ℕ} {i : Fin n} {c : Coord n}
    (hown : owner c = i) (hnroot : ¬ rootCoord i c) : level (tailCoord i c) < level c := by
  have hhead : (splitWord i c.1).head ≠ 1 := by
    intro he
    have hw := splitWord_rcons i c.1
    rw [Word.rcons, dif_pos he] at hw
    have hFst : (word c.1).fstIdx ≠ some i := hw ▸ (splitWord i c.1).fstIdx_ne
    have hf : (word c.1).fstIdx = none := by
      cases h : (word c.1).fstIdx with
      | none => rfl
      | some j =>
        have hij : j = i := by simpa [owner, h] using hown
        exact (hFst (h.trans (congrArg some hij))).elim
    have hempty : word c.1 = Word.empty := by
      apply Word.ext
      simpa [Word.fstIdx, Word.empty] using hf
    exact hnroot ⟨hw.trans hempty, by simpa [owner, hf] using hown⟩
  have hw := splitWord_rcons i c.1
  rw [Word.rcons, dif_neg hhead] at hw
  simp only [level, tailCoord, word_prod]
  rw [← hw, Word.cons_toList, List.length_cons]
  exact Nat.lt_succ_self _

theorem splitWord_letter {n : ℕ} (i : Fin n) (a : Factor) :
    splitWord i (letter i a) = ⟨a, Word.empty, by simp [Word.fstIdx]⟩ := by
  rw [← mul_one (letter i a), splitWord_lmul]
  have h₁ : word (1 : Group n) = Word.empty := by
    rw [← Word.prod_empty (M := Factors n), word_prod]
  have h₂ : splitWord i (1 : Group n) = ⟨1, Word.empty, by simp [Word.fstIdx]⟩ := by
    unfold splitWord
    rw [h₁]
    exact Word.equivPair_eq_of_fstIdx_ne _
  rw [h₂]
  simp

end BorelGraphMission.KernelShift

end

section

/- From BorelGraphMission.KernelShiftGames. -/

/-! The synchronized plays of the cyclic free-product partition game. -/
set_option autoImplicit false

namespace BorelGraphMission.KernelShift

open Set

universe u

abbrev Rounds (M : Type u) := ℕ → M × M
abbrev FirstStrategy (M : Type u) := (k : ℕ) → (Fin k → M × M) → M
abbrev SecondStrategy (M : Type u) := (k : ℕ) → (Fin k → M × M) → M → M

def PlaysFirst {M : Type u} (s : FirstStrategy M) (p : Rounds M) : Prop :=
  ∀ k, (p k).1 = s k (fun j => p j.val)

def PlaysSecond {M : Type u} (s : SecondStrategy M) (p : Rounds M) : Prop :=
  ∀ k, (p k).2 = s k (fun j => p j.val) (p k).1

/-- Move values outside the current level or outside the player's coordinates
are ignored. -/
def decode {n : ℕ} (i : Fin n) (p : Rounds (Config n)) : Config n :=
  fun c => if owner c = i then (p (level c)).1 c else (p (level c)).2 c

def FirstWins {n : ℕ} (i : Fin n) (A : Set (Config n)) : Prop :=
  ∃ s : FirstStrategy (Config n), ∀ p, PlaysFirst s p → decode i p ∉ A

def SecondWins {n : ℕ} (i : Fin n) (A : Set (Config n)) : Prop :=
  ∃ s : SecondStrategy (Config n), ∀ p, PlaysSecond s p → decode i p ∈ A

private def firstRounds {n : ℕ} (s : Fin n → FirstStrategy (Config n))
    (k : ℕ) : Fin n → Config n × Config n :=
  let first (i : Fin n) := s i k (fun j => firstRounds s j.val i)
  fun i => (first i, fun c => first (owner c) c)
termination_by k
decreasing_by exact Fin.isLt _

private theorem playsFirst_firstRounds {n : ℕ} (s : Fin n → FirstStrategy (Config n))
    (i : Fin n) : PlaysFirst (s i) (fun k => firstRounds s k i) := by
  intro k
  change (firstRounds s k i).1 = s i k (fun j => firstRounds s j.val i)
  rw [firstRounds]

private theorem decode_firstRounds {n : ℕ} (s : Fin n → FirstStrategy (Config n))
    (i : Fin n) :
    decode i (fun k => firstRounds s k i) = fun c =>
      (firstRounds s (level c) (owner c)).1 c := by
  funext c
  simp only [decode]
  split
  · rename_i h
    rw [h]
  · conv_lhs => rw [firstRounds]
    conv_rhs => rw [firstRounds]

private def secondRounds {n : ℕ} (i : Fin n) (s : SecondStrategy (Config n))
    (z : Factor → Fin 3) (k : ℕ) : Factor → Config n × Config n :=
  fun a =>
    let first (c : Coord n) :=
      if rootCoord i c then z (a⁻¹ * (splitWord i c.1).head)
      else if _h : level (tailCoord i c) < k then
        (secondRounds i s z (level (tailCoord i c))
          ((splitWord i c.1).head⁻¹ * a)).2 (tailCoord i c)
      else 0
    (first, s k (fun j => secondRounds i s z j.val a) first)
termination_by k
decreasing_by all_goals first | exact Fin.isLt _ | assumption

private theorem playsSecond_secondRounds {n : ℕ} (i : Fin n) (s : SecondStrategy (Config n))
    (z : Factor → Fin 3) (a : Factor) : PlaysSecond s (fun k => secondRounds i s z k a) := by
  intro k
  change (secondRounds i s z k a).2 =
    s k (fun j => secondRounds i s z j.val a) (secondRounds i s z k a).1
  rw [secondRounds]

private def secondOutcome {n : ℕ} (i : Fin n) (s : SecondStrategy (Config n))
    (z : Factor → Fin 3) : Config n :=
  fun c => if rootCoord i c then z (splitWord i c.1).head
    else (secondRounds i s z (level (tailCoord i c))
      ((splitWord i c.1).head⁻¹)).2 (tailCoord i c)

private theorem decode_secondRounds {n : ℕ} (i : Fin n) (s : SecondStrategy (Config n))
    (z : Factor → Fin 3) (a : Factor) :
    decode i (fun k => secondRounds i s z k a) = shift (letter i a) (secondOutcome i s z) := by
  funext c
  have hval : (letter i a)⁻¹ * c.1 = letter i a⁻¹ * c.1 := by rw [map_inv]
  simp only [decode, shift, hval, secondOutcome, rootCoord_lmul, tailCoord_lmul, splitWord_lmul]
  change (if owner c = i then (secondRounds i s z (level c) a).1 c
    else (secondRounds i s z (level c) a).2 c) =
      (if rootCoord i c then z (a⁻¹ * (splitWord i c.1).head)
      else (secondRounds i s z (level (tailCoord i c))
        ((a⁻¹ * (splitWord i c.1).head)⁻¹)).2 (tailCoord i c))
  by_cases hroot : rootCoord i c
  · rw [if_pos hroot, if_pos (rootCoord_owner hroot)]
    conv_lhs => rw [secondRounds]
    simp only [if_pos hroot]
  · rw [if_neg hroot]
    by_cases hown : owner c = i
    · rw [if_pos hown]
      have hlt := level_tailCoord_lt hown hroot
      conv_lhs => rw [secondRounds]
      simp [hroot, hlt]
    · rw [if_neg hown, tailCoord_eq_of_owner_ne hown, splitWord_of_owner_ne hown]
      simp

private theorem secondOutcome_letter {n : ℕ} (i : Fin n) (s : SecondStrategy (Config n))
    (z : Factor → Fin 3) (a : Factor) :
    secondOutcome i s z (letter i a, i) = z a := by
  have h : rootCoord i (letter i a, i) := by simp [rootCoord, splitWord_letter]
  simp [secondOutcome, h, splitWord_letter]

/-- For a partition of all configurations, determinacy of the cyclic-factor
games supplies a whole monochromatic factor orbit with arbitrary given
values on its three factor coordinates. -/
theorem monochromatic_factor_of_determined {n : ℕ}
    (c : Config n → Fin n)
    (hdet : ∀ i, FirstWins i (c ⁻¹' {i}) ∨ SecondWins i (c ⁻¹' {i})) :
    ∃ i : Fin n, ∀ z : Factor → Fin 3, ∃ x : Config n,
      (∀ a : Factor, c (shift (letter i a) x) = i) ∧
      (∀ a : Factor, x (letter i a, i) = z a) := by
  classical
  have hsome : ∃ i : Fin n, SecondWins i (c ⁻¹' {i}) := by
    by_contra! hno
    have hfirst : ∀ i : Fin n, FirstWins i (c ⁻¹' {i}) :=
      fun i => (hdet i).resolve_right (hno i)
    choose s hs using hfirst
    let x : Config n := fun b => (firstRounds s (level b) (owner b)).1 b
    have hno' := hs (c x) (fun k => firstRounds s k (c x)) (playsFirst_firstRounds s (c x))
    rw [decode_firstRounds] at hno'
    exact hno' rfl
  obtain ⟨i, s, hs⟩ := hsome
  refine ⟨i, fun z => ⟨secondOutcome i s z, fun a => ?_, secondOutcome_letter i s z⟩⟩
  have h := hs (fun k => secondRounds i s z k a) (playsSecond_secondRounds i s z a)
  rw [decode_secondRounds] at h
  exact h

end BorelGraphMission.KernelShift

end

section

/- From BorelGraphMission.KernelSeedColoring. -/

/-! Countable proper labels for a finite family of measurable moves. -/

set_option autoImplicit false

namespace BorelGraphMission

open Set Function

universe u v

/-- Comparing a sufficiently long finite prefix of a Borel separating code
distinguishes a point from every distinct one of its finitely many neighbors. -/
theorem exists_measurable_separating_color {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] {J : Type v} [Finite J] [Nonempty J]
    (q : J → X → X) (hq : ∀ j, Measurable (q j)) :
    ∃ c : X → ℕ, Measurable c ∧ ∀ (x : X) (j : J), q j x ≠ x → c (q j x) ≠ c x := by
  classical
  letI := Fintype.ofFinite J
  obtain ⟨code, hcode, hcode_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (α := X)
  let Good (k : ℕ) (x : X) : Prop :=
    ∀ j : J, q j x = x ∨ ∃ i : Fin k, code (q j x) i.val ≠ code x i.val
  have good_meas (k : ℕ) : MeasurableSet {x : X | Good k x} := by
    have he :
        {x : X | Good k x} =
        ⋂ j : J, {x : X | q j x = x} ∪
          (⋃ i : Fin k, {x : X | code (q j x) i.val ≠ code x i.val}) := by
      ext x
      simp [Good]
    rw [he]
    exact MeasurableSet.iInter fun j =>
      (measurableSet_eq_fun (hq j) measurable_id).union
        (MeasurableSet.iUnion fun i =>
          (measurableSet_eq_fun
            ((measurable_pi_apply i.val).comp (hcode.comp (hq j)))
            ((measurable_pi_apply i.val).comp hcode)).compl)
  have hex (x : X) : ∃ k, Good k x := by
    have hex' (j : J) : ∃ k, q j x = x ∨ ∃ i : Fin k, code (q j x) i.val ≠ code x i.val := by
      by_cases h : q j x = x
      · exact ⟨0, Or.inl h⟩
      · have hne : code (q j x) ≠ code x := fun he => h (hcode_inj he)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        exact ⟨i + 1, Or.inr ⟨⟨i, Nat.lt_succ_self i⟩, hi⟩⟩
    choose ks hks using hex'
    let K := (Finset.univ.image ks).max' (Finset.univ_nonempty.image ks)
    refine ⟨K, fun j => ?_⟩
    have hj : ks j ≤ K := Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rcases hks j with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨i.castLE hj, hi⟩
  let n (x : X) := Nat.find (hex x)
  have hn : Measurable n := measurable_find hex good_meas
  let F := Σ k : ℕ, Fin k → Bool
  let v (x : X) : F := ⟨n x, fun i => code x i.val⟩
  obtain ⟨encode, hencode⟩ := exists_injective_nat F
  refine ⟨encode ∘ v, Digraph.measurable_map_of_fibers ?_, ?_⟩
  · intro q
    by_cases hr : q ∈ Set.range encode
    · obtain ⟨⟨k, a⟩, rfl⟩ := hr
      have hset : (encode ∘ v) ⁻¹' {encode ⟨k, a⟩} =
          (n ⁻¹' {k}) ∩ ⋂ i : Fin k, {x : X | code x i.val = a i} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, comp_apply, hencode.eq_iff, mem_inter_iff,
          mem_iInter, mem_setOf_eq]
        constructor
        · intro he
          have hx : n x = k := congrArg Sigma.fst he
          refine ⟨hx, fun i => ?_⟩
          cases hx
          exact congrFun (eq_of_heq (Sigma.ext_iff.mp he).2) i
        · rintro ⟨hx, ha⟩
          cases hx
          exact Sigma.ext rfl (heq_of_eq (funext ha))
      rw [hset]
      exact (hn (measurableSet_singleton k)).inter (MeasurableSet.iInter fun i =>
        measurableSet_eq_fun ((measurable_pi_apply i.val).comp hcode) measurable_const)
    · have he : (encode ∘ v) ⁻¹' ({q} : Set ℕ) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => hr ⟨v x, hx⟩
      rw [he]
      exact MeasurableSet.empty
  · intro x j hne he
    have hv : v (q j x) = v x := hencode he
    have hp : Good (n x) x := Nat.find_spec (hex x)
    obtain ⟨i, hi⟩ := (hp j).resolve_left hne
    have hnx : n (q j x) = n x := congrArg Sigma.fst hv
    have hi' : code (q j x) i.val = code x i.val := by
      have hlt : i.val < n (q j x) := hnx.symm ▸ i.isLt
      have hre := congrArg (fun a : F => if h : i.val < a.1 then a.2 ⟨i.val, h⟩ else false) hv
      simpa only [v, dif_pos i.isLt, dif_pos hlt] using hre
    exact hi hi'

end BorelGraphMission

end

section

/- From BorelGraphMission.KernelSeeds. -/

/-! Borel seeds at fixed points and at collisions of two cyclic moves. -/

set_option autoImplicit false

namespace BorelGraphMission.KernelSeeds

open Set Function
open scoped Classical

universe u

variable {X : Type u} {n : ℕ} (f : Fin n → X → X)

abbrev SeedSets (X : Type u) (n : ℕ) := Fin n → Set X

def occupied (A : SeedSets X n) : Set X := ⋃ i, A i

def FixedSeeds (i : Fin n) : Set X :=
  {x | f i x = x ∧ ∀ j : Fin n, j < i → f j x ≠ x}

def Valid (A : SeedSets X n) : Prop :=
  ∀ i x, x ∈ A i → f i x = x ∨
    ∃ j, j ≠ i ∧ (f i x ∈ A j ∨ f i (f i x) ∈ A j)

def DisjointLabels (A : SeedSets X n) : Prop :=
  ∀ {i j x}, x ∈ A i → x ∈ A j → i = j

theorem fixedSeeds_valid : Valid f (FixedSeeds f) :=
  fun _ _ hx => Or.inl hx.1

theorem fixedSeeds_disjoint : DisjointLabels (FixedSeeds f) := by
  intro i j x hi hj
  rcases lt_trichotomy i j with h | rfl | h
  · exact (hj.2 i h hi.1).elim
  · rfl
  · exact (hi.2 j h hj.1).elim

theorem fixedSeeds_occupied {x : X} {i : Fin n} (h : f i x = x) :
    x ∈ occupied (FixedSeeds f) := by
  classical
  let s := Finset.univ.filter (fun j => f j x = x)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s id
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  refine mem_iUnion.mpr ⟨j, (Finset.mem_filter.mp hj).2, fun l hl hfx => ?_⟩
  exact hl.not_ge (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩))

theorem fixedSeeds_measurable [MeasurableSpace X] [MeasurableEq X]
    (hf : ∀ i, Measurable (f i)) (i : Fin n) : MeasurableSet (FixedSeeds f i) := by
  have he :
      FixedSeeds f i = {x | f i x = x} ∩ ⋂ J : {j : Fin n // j < i}, {x | f J.val x ≠ x} := by
    ext x
    simp only [FixedSeeds, mem_setOf_eq, mem_inter_iff, mem_iInter, Subtype.forall]
  rw [he]
  exact (measurableSet_eq_fun (hf i) measurable_id).inter
    (MeasurableSet.iInter fun j => (measurableSet_eq_fun (hf j.val) measurable_id).compl)

abbrev Stage (n : ℕ) := ℕ × Fin n × Fin n

def Roots (c : X → ℕ) (stage : Stage n) (A : SeedSets X n) : Set X :=
  {x | c x = stage.1 ∧ stage.2.1 ≠ stage.2.2 ∧ f stage.2.1 x = f stage.2.2 x ∧
      f stage.2.1 x ≠ x ∧ x ∉ occupied A ∧ f stage.2.1 x ∉ occupied A}

def Extend (c : X → ℕ) (stage : Stage n) (A : SeedSets X n) (i : Fin n) : Set X :=
  A i ∪ (if i = stage.2.1 then Roots f c stage A else ∅) ∪
    (if i = stage.2.2 then f stage.2.1 '' Roots f c stage A else ∅)

theorem subset_extend (c : X → ℕ) (stage : Stage n) (A : SeedSets X n) (i : Fin n) :
    A i ⊆ Extend f c stage A i :=
  fun _ h => Or.inl (Or.inl h)

theorem mem_extend_iff (c : X → ℕ) (stage : Stage n) (A : SeedSets X n)
    (i : Fin n) (x : X) :
    x ∈ Extend f c stage A i ↔ x ∈ A i ∨
      (i = stage.2.1 ∧ x ∈ Roots f c stage A) ∨
      (i = stage.2.2 ∧ x ∈ f stage.2.1 '' Roots f c stage A) := by
  by_cases h1 : i = stage.2.1 <;> by_cases h2 : i = stage.2.2 <;>
    simp [Extend, h1, h2, or_assoc]

theorem extend_valid (c : X → ℕ) (stage : Stage n) (A : SeedSets X n)
    (hcycle : ∀ i x, f i (f i (f i x)) = x) (hA : Valid f A) :
    Valid f (Extend f c stage A) := by
  intro i x hx
  rcases (mem_extend_iff f c stage A i x).mp hx with h | ⟨rfl, h⟩ | ⟨rfl, ⟨y, hy, rfl⟩⟩
  · rcases hA i x h with hf | ⟨j, hj, hf | hf⟩
    · exact Or.inl hf
    · exact Or.inr ⟨j, hj, Or.inl (subset_extend f c stage A j hf)⟩
    · exact Or.inr ⟨j, hj, Or.inr (subset_extend f c stage A j hf)⟩
  · refine Or.inr ⟨stage.2.2, h.2.1.symm, Or.inl ?_⟩
    exact (mem_extend_iff f c stage A _ _).mpr (Or.inr (Or.inr
      ⟨rfl, mem_image_of_mem _ h⟩))
  · refine Or.inr ⟨stage.2.1, hy.2.1, Or.inr ?_⟩
    rw [hy.2.2.1, hcycle]
    exact (mem_extend_iff f c stage A _ _).mpr (Or.inr (Or.inl ⟨rfl, hy⟩))

theorem extend_disjoint (c : X → ℕ) (stage : Stage n) (A : SeedSets X n)
    (hcolor : ∀ x i, f i x ≠ x → c (f i x) ≠ c x) (hA : DisjointLabels A) :
    DisjointLabels (Extend f c stage A) := by
  let R := Roots f c stage A
  have hAleft (i : Fin n) : Disjoint (A i) R :=
    Set.disjoint_left.mpr fun x hx h => h.2.2.2.2.1 (mem_iUnion.mpr ⟨i, hx⟩)
  have hAright (i : Fin n) : Disjoint (A i) (f stage.2.1 '' R) :=
    Set.disjoint_left.mpr fun x hx ⟨y, h, he⟩ =>
      h.2.2.2.2.2 (mem_iUnion.mpr ⟨i, he.symm ▸ hx⟩)
  have hLR : Disjoint R (f stage.2.1 '' R) :=
    Set.disjoint_left.mpr fun x hx ⟨y, hy, he⟩ =>
      hcolor y stage.2.1 hy.2.2.2.1
        ((congrArg c (show f stage.2.1 y = x from he)).trans (hx.1.trans hy.1.symm))
  intro i j x hi hj
  rcases (mem_extend_iff f c stage A _ _).mp hi with h₁ | ⟨e₁, h₁⟩ | ⟨e₁, h₁⟩ <;>
    rcases (mem_extend_iff f c stage A _ _).mp hj with h₂ | ⟨e₂, h₂⟩ | ⟨e₂, h₂⟩
  · exact hA h₁ h₂
  · exact (Set.disjoint_left.mp (hAleft i) h₁ h₂).elim
  · exact (Set.disjoint_left.mp (hAright i) h₁ h₂).elim
  · exact (Set.disjoint_left.mp (hAleft j) h₂ h₁).elim
  · exact e₁.trans e₂.symm
  · exact (Set.disjoint_left.mp hLR h₁ h₂).elim
  · exact (Set.disjoint_left.mp (hAright j) h₂ h₁).elim
  · exact (Set.disjoint_left.mp hLR h₂ h₁).elim
  · exact e₁.trans e₂.symm

theorem extend_measurable [MeasurableSpace X] [MeasurableEq X]
    (hf : ∀ i, Measurable (f i)) (hcycle : ∀ i x, f i (f i (f i x)) = x)
    (c : X → ℕ) (hc : Measurable c) (stage : Stage n)
    (A : SeedSets X n) (hA : ∀ i, MeasurableSet (A i)) (i : Fin n) :
    MeasurableSet (Extend f c stage A i) := by
  let R := Roots f c stage A
  have hm : MeasurableSet (occupied A) := MeasurableSet.iUnion hA
  have hmNe : MeasurableSet {x : X | stage.2.1 ≠ stage.2.2} := by
    by_cases h : stage.2.1 = stage.2.2
    · have he : {x : X | stage.2.1 ≠ stage.2.2} = ∅ := by ext; simp [h]
      rw [he]
      exact MeasurableSet.empty
    · have he : {x : X | stage.2.1 ≠ stage.2.2} = univ := by ext; simp [h]
      rw [he]
      exact MeasurableSet.univ
  have hR : MeasurableSet R := by
    exact (hc (measurableSet_singleton stage.1)).inter (hmNe.inter
      ((measurableSet_eq_fun (hf stage.2.1) (hf stage.2.2)).inter
        ((measurableSet_eq_fun (hf stage.2.1) measurable_id).compl.inter
          (hm.compl.inter (hf stage.2.1 hm.compl)))))
  have hImage : f stage.2.1 '' R = (fun x => f stage.2.1 (f stage.2.1 x)) ⁻¹' R := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, hcycle] using hy
    · intro hx
      exact ⟨f stage.2.1 (f stage.2.1 x), hx, hcycle _ _⟩
  unfold Extend
  refine ((hA i).union ?_).union ?_
  · split_ifs
    · exact hR
    · exact MeasurableSet.empty
  · split_ifs
    · change MeasurableSet (f stage.2.1 '' R)
      rw [hImage]
      exact ((hf _).comp (hf _)) hR
    · exact MeasurableSet.empty

def stages (c : X → ℕ) (schedule : ℕ → Stage n) : ℕ → SeedSets X n
  | 0 => FixedSeeds f
  | k + 1 => Extend f c (schedule k) (stages c schedule k)

theorem stages_mono (c : X → ℕ) (schedule : ℕ → Stage n) (i : Fin n) :
    Monotone (fun k => stages f c schedule k i) :=
  monotone_nat_of_le_succ fun k => subset_extend f c (schedule k) (stages f c schedule k) i

/-- A Borel family of disjoint seeds meets every component that has a fixed
point or a collision of two distinct outgoing moves. -/
theorem exists_seeds [MeasurableSpace X] [StandardBorelSpace X]
    (hn : 0 < n) (hf : ∀ i, Measurable (f i)) (hcycle : ∀ i x, f i (f i (f i x)) = x) :
    ∃ A : SeedSets X n, (∀ i, MeasurableSet (A i)) ∧ DisjointLabels A ∧ Valid f A ∧
      (∀ i x, f i x = x → x ∈ occupied A) ∧
      (∀ i j x, i ≠ j → f i x = f j x →
        x ∈ occupied A ∨ f i x ∈ occupied A) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨c, hc, hp⟩ := exists_measurable_separating_color f hf
  obtain ⟨schedule, hs⟩ := exists_surjective_nat (Stage n)
  let S := stages f c schedule
  let A (i : Fin n) := ⋃ k, S k i
  have hm (k : ℕ) (i : Fin n) : MeasurableSet (S k i) := by
    induction k generalizing i with
    | zero => exact fixedSeeds_measurable f hf i
    | succ k ih => exact extend_measurable f hf hcycle c hc (schedule k) (S k) ih i
  have hd (k : ℕ) : DisjointLabels (S k) := by
    induction k with
    | zero => exact fixedSeeds_disjoint f
    | succ k ih => exact extend_disjoint f c (schedule k) (S k) hp ih
  have hv (k : ℕ) : Valid f (S k) := by
    induction k with
    | zero => exact fixedSeeds_valid f
    | succ k ih => exact extend_valid f c (schedule k) (S k) hcycle ih
  have hin (i : Fin n) (k : ℕ) : S k i ⊆ A i := subset_iUnion (fun k => S k i) k
  have hOcc (k : ℕ) : occupied (S k) ⊆ occupied A := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hin i k hi⟩
  have hFix (i : Fin n) (x : X) (h : f i x = x) : x ∈ occupied A :=
    hOcc 0 (fixedSeeds_occupied f h)
  refine ⟨A, fun i => MeasurableSet.iUnion (fun k => hm k i), ?_, ?_, hFix, ?_⟩
  · intro i j x hi hj
    obtain ⟨k, hk⟩ := mem_iUnion.mp hi
    obtain ⟨l, hl⟩ := mem_iUnion.mp hj
    exact hd (max k l) (stages_mono f c schedule i (le_max_left _ _) hk)
      (stages_mono f c schedule j (le_max_right _ _) hl)
  · intro i x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    rcases hv k i x hk with he | ⟨j, hj, h | h⟩
    · exact Or.inl he
    · exact Or.inr ⟨j, hj, Or.inl (hin j k h)⟩
    · exact Or.inr ⟨j, hj, Or.inr (hin j k h)⟩
  · intro i j x hij he
    by_cases hfix : f i x = x
    · exact Or.inl (hFix i x hfix)
    by_contra! hnone
    obtain ⟨k, hk⟩ := hs (c x, i, j)
    have hr : x ∈ Roots f c (schedule k) (S k) := by
      rw [hk]
      exact ⟨rfl, hij, he, hfix, fun h => hnone.1 (hOcc k h), fun h => hnone.2 (hOcc k h)⟩
    have hadded : x ∈ S (k + 1) i := by
      change x ∈ Extend f c (schedule k) (S k) i
      exact (mem_extend_iff f c _ _ _ _).mpr (Or.inr (Or.inl ⟨by rw [hk], hr⟩))
    exact hnone.1 (hOcc (k + 1) (mem_iUnion.mpr ⟨i, hadded⟩))

end BorelGraphMission.KernelSeeds

end

section

/- From BorelGraphMission.KernelRegularDomain. -/

/-! Extending a partition over the components reached from the Borel seeds. -/

set_option autoImplicit false

namespace BorelGraphMission.KernelSeeds

open Set Function
open scoped Classical

universe u

variable {X : Type u} {n : ℕ} (f : Fin n → X → X)

/-- Closed neighborhoods of the seeds in the graph of all cyclic moves. -/
def balls (S : Set X) : ℕ → Set X
  | 0 => S
  | k + 1 => balls S k ∪ ⋃ i : Fin n,
      (f i ⁻¹' balls S k) ∪ ((f i ∘ f i) ⁻¹' balls S k)

def reached (S : Set X) : Set X := ⋃ k, balls f S k

theorem balls_measurable [MeasurableSpace X] (hf : ∀ i, Measurable (f i))
    {S : Set X} (hS : MeasurableSet S) (k : ℕ) : MeasurableSet (balls f S k) := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    exact ih.union (MeasurableSet.iUnion fun i =>
      (hf i ih).union (((hf i).comp (hf i)) ih))

theorem reached_measurable [MeasurableSpace X] (hf : ∀ i, Measurable (f i))
    {S : Set X} (hS : MeasurableSet S) : MeasurableSet (reached f S) :=
  MeasurableSet.iUnion (balls_measurable f hf hS)

theorem used_subset_reached (S : Set X) : S ⊆ reached f S := by
  intro x hx
  exact mem_iUnion.mpr ⟨0, hx⟩

theorem preimage_reached {S : Set X} {x : X} (i : Fin n)
    (hx : f i x ∈ reached f S) : x ∈ reached f S := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨k + 1, Or.inr (mem_iUnion.mpr ⟨i, Or.inl hk⟩)⟩

theorem preimage2_reached {S : Set X} {x : X} (i : Fin n)
    (hx : f i (f i x) ∈ reached f S) : x ∈ reached f S :=
  preimage_reached f i (preimage_reached f i hx)

theorem image_reached (hcycle : ∀ i x, f i (f i (f i x)) = x)
    {S : Set X} {x : X} (i : Fin n) (hx : x ∈ reached f S) : f i x ∈ reached f S :=
  preimage2_reached f i (by rw [hcycle]; exact hx)

private theorem exists_bad_label [MeasurableSpace X] [StandardBorelSpace X]
    (hf : ∀ i, Measurable (f i)) (hcycle : ∀ i x, f i (f i (f i x)) = x)
    (A : SeedSets X n) (hm : ∀ i, MeasurableSet (A i))
    (hd : DisjointLabels A) (hvalid : Valid f A) :
    ∃ c : reached f (occupied A) → Fin n, Measurable c ∧
      ∀ (x : reached f (occupied A)) (i : Fin n), f i x.val ≠ x.val →
        c x = i →
        ∀ (hy : f i x.val ∈ reached f (occupied A))
          (hz : f i (f i x.val) ∈ reached f (occupied A)),
          c ⟨f i x.val, hy⟩ = i → c ⟨f i (f i x.val), hz⟩ = i → False := by
  classical
  let B := reached f (occupied A)
  let ball := balls f (occupied A)
  have hball (k : ℕ) : MeasurableSet (ball k) :=
    balls_measurable f hf (MeasurableSet.iUnion hm) k
  have hit (x : B) : ∃ k, x.val ∈ ball k := mem_iUnion.mp x.property
  let dist (x : B) := Nat.find (hit x)
  have hdMeas : Measurable dist := measurable_find hit (fun k => measurable_subtype_coe (hball k))
  have hdist (x : B) : x.val ∈ ball (dist x) := Nat.find_spec (hit x)
  have hmin (x : B) (k : ℕ) (hx : x.val ∈ ball k) : dist x ≤ k :=
    Nat.find_min' (hit x) hx
  let region (i : Fin n) : ℕ → Set X
    | 0 => A i
    | k + 1 => (f i ⁻¹' ball k) ∪ ((f i ∘ f i) ⁻¹' ball k)
  have hregion (i : Fin n) (k : ℕ) : MeasurableSet (region i k) := by
    cases k with
    | zero => exact hm i
    | succ k => exact (hf i (hball k)).union (((hf i).comp (hf i)) (hball k))
  have hlabel_exists (x : B) : ∃ i, x.val ∈ region i (dist x) := by
    have hx := hdist x
    cases h : dist x with
    | zero =>
      rw [h] at hx
      exact mem_iUnion.mp hx
    | succ k =>
      rw [h] at hx
      rcases hx with hball' | hnext
      · have hle := hmin x k hball'
        omega
      · exact mem_iUnion.mp hnext
  have hMeas (i : Fin n) : MeasurableSet {x : B | x.val ∈ region i (dist x)} := by
    have he : {x : B | x.val ∈ region i (dist x)} =
        ⋃ k : ℕ, (dist ⁻¹' {k}) ∩ (Subtype.val ⁻¹' region i k) := by
      ext x
      exact ⟨fun hx => mem_iUnion.mpr ⟨dist x, rfl, hx⟩,
        fun hx => by
          obtain ⟨k, (he : dist x = k), hy⟩ := mem_iUnion.mp hx
          change x.val ∈ region i (dist x)
          rw [he]
          exact hy⟩
    rw [he]
    exact MeasurableSet.iUnion fun k =>
      (hdMeas (measurableSet_singleton k)).inter (measurable_subtype_coe (hregion i k))
  let P (k : ℕ) (x : B) : Prop := ∃ i : Fin n, i.val = k ∧ x.val ∈ region i (dist x)
  have hP (k : ℕ) : MeasurableSet {x : B | P k x} := by
    by_cases hk : k < n
    · convert hMeas ⟨k, hk⟩ using 1
      ext x
      exact ⟨fun ⟨i, hi, hx⟩ => (Fin.ext hi : i = ⟨k, hk⟩) ▸ hx,
        fun hx => ⟨⟨k, hk⟩, rfl, hx⟩⟩
    · have he : {x : B | P k x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨i, hi, _⟩ =>
        hk (hi ▸ i.isLt)
      rw [he]
      exact MeasurableSet.empty
  have hex (x : B) : ∃ k, P k x := by
    obtain ⟨i, hi⟩ := hlabel_exists x
    exact ⟨i.val, i, rfl, hi⟩
  let color (x : B) : Fin n := ⟨Nat.find (hex x), by
    obtain ⟨i, hi, _⟩ := Nat.find_spec (hex x)
    exact hi ▸ i.isLt⟩
  have hc : Measurable color := Digraph.measurable_map_of_fibers fun i => by
    have hh : Measurable (fun x => Nat.find (hex x)) := measurable_find hex hP
    convert hh (measurableSet_singleton i.val) using 1
    ext x
    change color x = i ↔ (color x).val = i.val
    exact ⟨congrArg Fin.val, Fin.ext⟩
  have hcSpec (x : B) : x.val ∈ region (color x) (dist x) := by
    obtain ⟨i, h, hx⟩ := Nat.find_spec (hex x)
    exact (Fin.ext h : i = color x) ▸ hx
  let step (i : Fin n) (x : B) : B := ⟨f i x.val, image_reached f hcycle i x.property⟩
  have step3 (i : Fin n) (x : B) : step i (step i (step i x)) = x :=
    Subtype.ext (hcycle i x.val)
  have step_ne_fixed (i : Fin n) (x : B) (hx : f i x.val ≠ x.val) :
      ∀ y : B, y = x ∨ y = step i x ∨ y = step i (step i x) → f i y.val ≠ y.val := by
    rintro y (rfl | rfl | rfl) h
    · exact hx h
    · exact hx (by
        have h' : f i (f i x.val) = f i x.val := h
        have h'' := congrArg (f i) h'
        rw [hcycle, h'] at h''
        exact h''.symm)
    · have h' : f i (f i (f i x.val)) = f i (f i x.val) := h
      rw [hcycle] at h'
      exact hx ((congrArg (f i) h').trans (hcycle i x.val))
  have c_seed (i : Fin n) (x : B) (hx : x.val ∈ A i) : color x = i := by
    have hz : dist x = 0 := Nat.eq_zero_of_le_zero (hmin x 0 (mem_iUnion.mpr ⟨i, hx⟩))
    have h := hcSpec x
    rw [hz] at h
    exact hd h hx
  have rank_progress (i : Fin n) (x : B) (h : color x = i) :
      x.val ∈ A i ∨ dist (step i x) < dist x ∨ dist (step i (step i x)) < dist x := by
    have hspec := hcSpec x
    rw [h] at hspec
    cases hd : dist x with
    | zero =>
      rw [hd] at hspec
      exact Or.inl hspec
    | succ k =>
      rw [hd] at hspec
      change f i x.val ∈ ball k ∨ f i (f i x.val) ∈ ball k at hspec
      rcases hspec with h | h
      · exact Or.inr (Or.inl (Nat.lt_succ_of_le (hmin (step i x) k h)))
      · exact Or.inr (Or.inr (Nat.lt_succ_of_le (hmin (step i (step i x)) k h)))
  have seed_conflict (i : Fin n) (x : B) (hx : f i x.val ≠ x.val)
      (hs : x.val ∈ A i) (hy : color (step i x) = i)
      (hz : color (step i (step i x)) = i) : False := by
    rcases hvalid i x.val hs with he | ⟨j, hj, hm | hm⟩
    · exact hx he
    · exact hj ((c_seed j (step i x) hm).symm.trans hy)
    · exact hj ((c_seed j (step i (step i x)) hm).symm.trans hz)
  refine ⟨color, hc, fun x i hfree h0 _ _ h1 h2 => ?_⟩
  have hp0 := rank_progress i x h0
  have hp1 := rank_progress i (step i x) h1
  have hp2 := rank_progress i (step i (step i x)) h2
  have he := step3 i x
  rw [he] at hp1 hp2
  rcases hp0 with hs | hp0
  · exact seed_conflict i x hfree hs h1 h2
  rcases hp1 with hs | hp1
  · exact seed_conflict i (step i x) (step_ne_fixed i x hfree _ (Or.inr (Or.inl rfl)))
      hs h2 (he.symm ▸ h0)
  rcases hp2 with hs | hp2
  · have he' := congrArg (step i) he
    exact seed_conflict i (step i (step i x))
      (step_ne_fixed i x hfree _ (Or.inr (Or.inr rfl))) hs (he.symm ▸ h0) (he'.symm ▸ h1)
  omega

/-- On the unreached invariant Borel subset every cyclic move is fixed-point free and
distinct from the other moves. Every Borel partition on that subset extends to the
whole space without creating a new monochromatic three-element factor orbit. -/
theorem exists_regular_domain [MeasurableSpace X] [StandardBorelSpace X]
    (hn : 0 < n) (hf : ∀ i, Measurable (f i)) (hcycle : ∀ i x, f i (f i (f i x)) = x) :
    ∃ U : Set X, MeasurableSet U ∧
      (∀ i x, x ∈ U → f i x ∈ U) ∧
      (∀ i x, x ∈ U → f i x ≠ x) ∧
      (∀ x ∈ U, Injective (fun i => f i x)) ∧
      ∀ c : U → Fin n, (∀ i, MeasurableSet (c ⁻¹' {i})) →
        ∃ d : X → Fin n, (∀ i, MeasurableSet (d ⁻¹' {i})) ∧
          (∀ x : U, d x.val = c x) ∧
          ∀ x i, f i x ≠ x → d x = i → d (f i x) = i →
            d (f i (f i x)) = i → x ∈ U := by
  classical
  obtain ⟨A, hm, hd, hvalid, hfixed, hcollide⟩ := exists_seeds f hn hf hcycle
  let B := reached f (occupied A)
  let U := Bᶜ
  have hBm : MeasurableSet B := reached_measurable f hf (MeasurableSet.iUnion hm)
  have hUm : MeasurableSet U := hBm.compl
  have hClosed (i : Fin n) (x : X) (hx : x ∈ U) : f i x ∈ U :=
    fun h => hx (preimage_reached f i h)
  have hNoFix (i : Fin n) (x : X) (hx : x ∈ U) : f i x ≠ x :=
    fun h => hx (used_subset_reached f _ (hfixed i x h))
  have hInj (x : X) (hx : x ∈ U) : Injective (fun i => f i x) := by
    intro i j he
    by_contra hn
    rcases hcollide i j x hn he with h | h
    · exact hx (used_subset_reached f _ h)
    · exact (hClosed i x hx) (used_subset_reached f _ h)
  obtain ⟨b, hbm, hb⟩ := exists_bad_label f hf hcycle A hm hd hvalid
  refine ⟨U, hUm, hClosed, hNoFix, hInj, fun c hc => ?_⟩
  let d (x : X) : Fin n := if hx : x ∈ B then b ⟨x, hx⟩ else c ⟨x, hx⟩
  have hdm (i : Fin n) : MeasurableSet (d ⁻¹' {i}) := by
    have he : (d ⁻¹' {i}) = (Subtype.val '' (b ⁻¹' {i})) ∪ (Subtype.val '' (c ⁻¹' {i})) := by
      ext x
      by_cases hx : x ∈ B
      · exact ⟨fun he => Or.inl ⟨⟨x, hx⟩, by simpa [d, hx] using (show d x = i from he), rfl⟩,
          fun he => by
            rcases he with ⟨y, hy, rfl⟩ | ⟨y, _, rfl⟩
            · simpa [d, y.property] using hy
            · exact (y.property hx).elim⟩
      · exact ⟨fun he => Or.inr ⟨⟨x, hx⟩, by simpa [d, hx] using (show d x = i from he), rfl⟩,
          fun he => by
            rcases he with ⟨y, _, rfl⟩ | ⟨y, hy, rfl⟩
            · exact (hx y.property).elim
            · simpa [d, show y.val ∉ B from y.property] using hy⟩
    rw [he]
    exact (hBm.subtype_image (hbm (measurableSet_singleton i))).union
      (hUm.subtype_image (hc i))
  refine ⟨d, hdm, (fun x => dif_neg x.property), fun x i hfree h0 h1 h2 hx => ?_⟩
  have hy : f i x ∈ B := image_reached f hcycle i hx
  have hz : f i (f i x) ∈ B := image_reached f hcycle i hy
  exact hb ⟨x, hx⟩ i hfree (by simpa [d, hx] using h0) hy hz
    (by simpa [d, hy] using h1) (by simpa [d, hz] using h2)

end BorelGraphMission.KernelSeeds

end

section

/- From BorelGraphMission.KernelSharpnessConstruction. -/

/-! The sharpness theorem from the determinacy of the cyclic partition games. -/
set_option autoImplicit false

namespace BorelGraphMission.KernelShift

open Set Function

/-- Determinacy of the Borel payoffs of the cyclic partition games suffices for
the exact maximal-outdegree example. -/
theorem sharp_of_borel_round_determinacy (n : ℕ) (hn : 0 < n)
    (hdet : ∀ i : Fin n, ∀ P : Set (Config n), MeasurableSet P →
      FirstWins i P ∨ SecondWins i P) :
    ∃ (X : Type) (m : MeasurableSpace X),
      letI : MeasurableSpace X := m
      StandardBorelSpace X ∧
      ∃ D : Digraph X, D.IsBorel ∧ D.IsLocallyCountable ∧ D.OutdegreeLE n ∧
        (∀ x : X, Nat.card {y : X // D.Arc x y} = n) ∧ D.FinitelyColorable ∧
        ¬ D.HasBorelPartiteDominatingSet n := by
  let f (i : Fin n) : Config n → Config n := shift (generator i)
  have hf (i : Fin n) : Measurable (f i) := measurable_shift (generator i)
  have hcy (i : Fin n) (x : Config n) : f i (f i (f i x)) = x := by
    unfold f
    rw [← shift_mul, ← shift_mul, ← pow_two, ← pow_succ, generator_cube, shift_one]
  obtain ⟨U, Um, hclosed, hfix, hinj, hext⟩ := KernelSeeds.exists_regular_domain f hn hf hcy
  letI : StandardBorelSpace U := Um.standardBorel
  let g (i : Fin n) (x : U) : U := ⟨f i x.val, hclosed i x.val x.property⟩
  refine borelPartiteDominatingSetSharp_of_triangle_partition g
    (fun i => ((hf i).comp measurable_subtype_coe).subtype_mk)
    (fun i x h => hfix i x.val x.property (congrArg Subtype.val h))
    (fun i x => Subtype.ext (hcy i x.val))
    (fun x i j h => hinj x.val x.property (congrArg Subtype.val h)) ?_
  intro c hc
  obtain ⟨d, hdm, hd, hrestricted⟩ := hext c hc
  obtain ⟨i, hi⟩ := monochromatic_factor_of_determined d (fun i => hdet i _ (hdm i))
  let z : Factor → Fin 3 := fun a => (ZMod.finEquiv 3).symm a.toAdd
  have hz : Injective z := (ZMod.finEquiv 3).symm.injective.comp (fun _ _ h => h)
  obtain ⟨x, hwin, hzproj⟩ := hi z
  have hnotfix : f i x ≠ x := by
    intro he
    have h := congrFun he (letter i 1, i)
    change x ((letter i factorGen)⁻¹ * letter i 1, i) = x (letter i 1, i) at h
    rw [← map_inv, ← map_mul, mul_one, hzproj, hzproj] at h
    exact factorGen_ne (inv_eq_one.mp (hz h))
  have h0 : d x = i := by simpa only [map_one, shift_one] using hwin 1
  have h1 : d (f i x) = i := hwin factorGen
  have h2 : d (f i (f i x)) = i := by
    simpa only [f, generator, map_mul, shift_mul] using hwin (factorGen * factorGen)
  have hx := hrestricted x i hnotfix h0 h1 h2
  refine ⟨⟨x, hx⟩, i, ?_, ?_, ?_⟩
  · exact (hd ⟨x, hx⟩).symm.trans h0
  · exact (hd (g i ⟨x, hx⟩)).symm.trans h1
  · exact (hd (g i (g i ⟨x, hx⟩))).symm.trans h2

end BorelGraphMission.KernelShift

end


section

/- From BorelGraphMission.KernelDeterminacyPool.Basic.General. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Basic.General

Auxiliary declarations for the Borel determinacy formalization.
-/


attribute [mfld_simps]
  List.length_append List.length_cons List.length_nil
  List.length_take List.length_drop List.length_map List.length_tail

variable {α β I : Type*} {γ : Type* → Type*} {a : α}

--used in gale stewart and undetermined
@[simp] lemma Nat.add_div' (k m n : ℕ) (h : n < k) : (k * m + n) / k = m := by
  apply Nat.div_eq_of_lt_le <;> linarith --omega instead of linarith fails for either subgoal
@[simp] lemma Nat.add_sub_sub_of_le {m n p : ℕ} (mn : m ≤ n) (np : n ≤ p) :
  (n - m) + (p - n) = p - m := by zify [mn, np, mn.trans np]; ring
@[simp] lemma div_add_self (n : ℕ) : (n + n) % 2 = 0 := by omega

lemma Set.hEq_of_image_eq {α} {A A' : Set α} (h : A = A') {B : Set A} {B' : Set A'}
  (h' : Subtype.val '' B = Subtype.val '' B') : HEq B B' := by
  subst h; rw [← Set.preimage_image_eq B Subtype.val_injective,
    ← Set.preimage_image_eq B' Subtype.val_injective, h']
--cf. exists_exists_eq_and
lemma exists_exists_and_eq {f : α → β} {p : β → Prop} :
    (∃ b, p b ∧ (∃ a, b = f a)) ↔ ∃ a, p (f a) := by aesop
lemma exists_exists_and_eq' {f : α → β} {p : β → Prop} {r : α → Prop} :
    (∃ b, p b ∧ (∃ a, r a ∧ b = f a)) ↔ ∃ a, r a ∧ p (f a) := by aesop
lemma Disjoint.subset_iff_empty {s t : Set α} (h : Disjoint s t) : s ⊆ t ↔ s ⊆ ∅ := by
  rw [Set.disjoint_iff_inter_eq_empty] at h
  constructor <;> intro h' x hx
  · exact h.subset ⟨hx, h' hx⟩
  · cases h' hx
lemma pairwiseDisjoint_iff {α : I → Type*} (f : ∀ i, α i → β) :
  Set.univ.PairwiseDisjoint (fun i ↦ Set.range (f i)) ↔ ∀ ⦃i x j y⦄, f i x = f j y → i = j := by
  constructor
  · intros h i x j y he; by_contra hne
    apply @h i trivial j trivial hne {f i x}
    · rintro _ rfl; use x
    · rintro _ rfl; use y; exact he.symm
    · rfl
  · intros h i _ j _ ij _ hi hj _ hx; obtain ⟨_, rfl⟩ := hi hx; obtain ⟨_, he⟩ := hj hx
    exact ij <| h he.symm

lemma sigma_eq {β : α → Sort*} {a a' : α} (h : a = a') {b : β a} :
  PSigma.mk a b = PSigma.mk a' (cast (by rw [h]) b : β a') := by
  subst h; rfl

/-- Auxiliary declaration for the Borel determinacy formalization. -/
noncomputable def uncurryProp {α : Type*} {β : α → Prop} {γ : ∀ a, β a → Sort*} --exists already?
  (f : ∀ (x) (y : β x), γ x y) (x : {a | β a}) : γ x.val x.prop := f x.val x.prop

open Cardinal
lemma equals_nonempty_some {A : Set α} {ne : A.Nonempty} (h : a = ne.some) : a ∈ A := --avoid
  cast (h.symm ▸ rfl) ne.some_mem
universe u in
lemma Cardinal.choose_injection {α β : Type u} (f : α → Set β) (h : ∀ a, #α ≤ #(f a)) :
    ∃ g : α → β, g.Injective ∧ ∀ a, g a ∈ f a := by
  let ⟨wo, hwo, hwol⟩ := Cardinal.exists_ord_eq α
  let recg (a : α) (recg : (b : α) → wo b a → β) : β :=
    (Set.nonempty_iff_ne_empty.mpr fun hf ↦
      not_le_of_gt (lt_of_lt_of_le (lt_of_le_of_lt
      (Cardinal.mk_le_of_surjective Set.rangeFactorization_surjective :
        #(Set.range (uncurryProp recg)) ≤ _)
      (Cardinal.card_typein_lt (r := wo) a hwol)) (h a))
      (Cardinal.mk_le_mk_of_subset (Set.diff_eq_empty.mp hf))).some
  refine ⟨hwo.fix (r := wo) recg, ?_, ?_⟩
  · intro a a' he
    rcases trichotomous_of wo a a' with h | h | h <;> [symm at he; exact h; skip] <;>
     (rw [hwo.fix_eq] at he; cases (equals_nonempty_some he.symm).2 ⟨⟨_, h⟩, rfl⟩)
  · intro a; rw [hwo.fix_eq]; exact Set.diff_subset (Set.Nonempty.some_mem _)

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Basic.FinLists. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Basic.FinLists

Auxiliary declarations for the Borel determinacy formalization.
-/


variable {α β γ : Type*} {a : α} {m n : ℕ}

namespace List
variable (x y z : List α)
/-@[congr] lemma congr_get (m : Fin x.length) (h : x = y) : -not needed anymore with List.getElem?
  x.get m = y.get ⟨m.val, h ▸ m.prop⟩ := h ▸ rfl
--this does still work, so does simp backtrack?
example (x : List α) {n m} (h : n = m) : x.get n = x.get m := by simp [h]-/

@[simp] lemma append_compose (x y : List α) : (x ++ ·) ∘ (y ++ ·) = ((x ++ y) ++ ·) := by
  ext1; simp [List.append_assoc]
@[simp] lemma subAtFin_append (T : Set (List α)) (x y : List α) :
  (y ++ ·)⁻¹' ((x ++ ·)⁻¹' T) = ((x ++ y) ++ ·)⁻¹' T := by
  simp [← Set.preimage_comp]

lemma eq_take_concat (x : List α) n (h : x.length = n + 1) :
  x = x.take n ++ [x[n]] := by
  rw [take_concat_get', ← h, take_length]
lemma head_eq_get (x : List α) h : x.head h = x[0]'(List.length_pos_iff.mpr h) :=
  (getElem_zero (List.length_pos_iff.mpr h)).symm
lemma tail_eq_drop : ∀ x : List α, x.tail = x.drop 1
  | [] => by simp
  | _ :: _ => by simp
lemma tail_take : (x.take (n + 1)).tail = x.tail.take n := by
  cases x <;> simp
lemma head_tail_take (x : List α) h : x.head h :: x.tail.take n = x.take (n + 1) := by
  cases x <;> simp at h ⊢
lemma tail_getElem (x : List α) n (h : n < x.tail.length) :
  x.tail[n] = x[n + 1]'(by as_aux_lemma => simp at h; omega) := by
  simp_rw [tail_eq_drop, getElem_drop, add_comm]
lemma zipWith_left : ∀ (x : List α) (z : List β), List.zipWith (fun a _ ↦ a) x z = x.take z.length
  | [], _ => by simp
  | _, [] => by simp
  | x :: xs, z :: zs => by simpa [zipWith_cons_cons] using zipWith_left xs zs
end List

namespace List
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev mapEval {α : Type*} {β : α → Type*} (a : α) (x : List (∀ a, β a)) := x.map (fun f ↦ f a)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def zipFun {α : Type*} {β : α → Type*} {n : ℕ} (f : (a : α) → List (β a))
  (h : ∀ a, (f a).length = n) :
   List ((a : α) → β a) := match n with
  | 0 => []
  | n + 1 => (fun a ↦ (f a).head (ne_nil_of_length_eq_add_one (h a)))
    :: zipFun (fun a ↦ (f a).tail) ((by simp [h]) : ∀ a, length _ = n)
@[simp] lemma mapEval_zip {β : α → Type*} (f : (a : α) → List (β a)) (h : ∀ a, (f a).length = n) :
 (zipFun f h).mapEval a = f a := by
  induction n generalizing f with
  | zero =>
    specialize h a; simp at h; simp [zipFun, h]
  | succ n ih =>
    simp [zipFun, ih]
@[simp] lemma zip_mapEval {β : α → Type*} (x : List ((a : α) → β a)) :
  zipFun x.mapEval (n := x.length) (by simp) = x := by induction x <;> simp [zipFun, *]
lemma mapEval_joint_epi {β : α → Type*} {x y : List (∀ a, β a)} (hl : x.length = y.length)
  (h : ∀ a, x.mapEval a = y.mapEval a) : x = y := by
  rw [← zip_mapEval x, ← zip_mapEval y]; simp_rw [hl, h]
@[simp, mfld_simps] lemma zipFun_len {β : α → Type*} (f : (a : α) → List (β a))
  (h : ∀ a, (f a).length = n) : (zipFun f h).length (α := no_index _) = n := by
  induction n generalizing f with
  | zero => simp [zipFun]
  | succ n ih => simp [zipFun, ih]
@[simp] lemma zipFun_zero {β : α → Type*} (f : (a : α) → List (β a)) (h : ∀ a, (f a).length = 0) :
  zipFun f h = [] := by apply eq_nil_of_length_eq_zero; simp
@[simp] lemma zipFun_append {β : α → Type*} (f g : (a : α) → List (β a))
  (hf : ∀ a, (f a).length = m) (hg : ∀ a, (g a).length = n) :
  zipFun f hf ++ zipFun g hg = zipFun (n := m + n) (fun a ↦ f a ++ g a) (by simp [hf, hg]) := by
  induction m generalizing f with
  | zero =>
    simp [eq_nil_of_length_eq_zero (hf _)]
  | succ m ih =>
    have hf' a : f a ≠ [] := by intro h; simpa [h] using hf a
    simp [zipFun, Nat.succ_add, ih, hf']
@[gcongr] lemma zipFun_mono {β : α → Type*} (f g : (a : α) → List (β a))
  (hf : ∀ a, (f a).length = m) (hg : ∀ a, (g a).length = n) (hm : m ≤ n) (h : ∀ a, f a <+: g a) :
  zipFun f hf <+: zipFun g hg := by
  use zipFun (n := n - m) (fun a ↦ drop m (g a)) (by simp [hg]); rw [zipFun_append]
  congr
  · omega
  · ext a; nth_rw 2 [← take_append_drop m (g a)]
    rw [← hf a, ← prefix_iff_eq_take.mp (h a)]

variable (x y : List α) (a : α) (f : α → List α → β)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def zipInitsMap := x.zipWith f x.inits.tail
@[simp] lemma zipInitsMap_nil : [].zipInitsMap f = [] := by simp [zipInitsMap]
@[simp] lemma zipInitsMap_singleton : [a].zipInitsMap f = [f a [a]] := rfl
lemma zipInitsMap_append : (x ++ y).zipInitsMap f
  = x.zipInitsMap f ++ y.zipInitsMap (fun a z ↦ f a (x ++ z)) := by
  have h : ¬ x.inits.isEmpty := by rw [List.isEmpty_iff_length_eq_zero]; simp
  simp [zipInitsMap, tail_append, h, zipWith_append, - map_tail, zipWith_map_right]
lemma IsPrefix.zipInitsMap (h : x <+: y) : x.zipInitsMap f <+: y.zipInitsMap f := by
  obtain ⟨_, rfl⟩ := h; rw [zipInitsMap_append]; constructor; rfl
@[simp] lemma zipInitsMap_concat :
  (x ++ [a]).zipInitsMap f = x.zipInitsMap f ++ [f a (x ++ [a])] := by
  simp [zipInitsMap_append]
@[simp, mfld_simps] lemma zipInitsMap_length :
  (x.zipInitsMap f).length (α := no_index _) = x.length := by simp [zipInitsMap]
lemma zipInitsMap_take : (x.zipInitsMap f).take n = (x.take n).zipInitsMap f := by
  simp [zipInitsMap, take_zipWith, take_inits, tail_take]
lemma map_zipInitsMap (f : α → β) (g : β → List β → γ) :
  x.zipInitsMap (fun a y ↦ g (f a) (y.map f)) = (x.map f).zipInitsMap g := by
  simp [zipInitsMap, map_inits, ← map_tail]
lemma zipInitsMap_map (g : β → γ) :
  x.zipInitsMap (fun a b ↦ g (f a b)) = (x.zipInitsMap f).map g := by
  simp [zipInitsMap, map_zipWith]
@[simp] lemma zipInitsMap_eq_map (g : α → β) :
  x.zipInitsMap (fun a _ ↦ g a) = x.map g := by
  simp [zipInitsMap, ← map_zipWith, zipWith_left]
@[simp] lemma zipInitsMap_get n (h : n < (x.zipInitsMap f).length) : (x.zipInitsMap f)[n]
  = f (x[n]'(by simpa using h)) (x.take (n + 1)) := by
  simp [zipInitsMap]

end List

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Basic.InfLists. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Basic.InfLists

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace Stream'
attribute [mfld_simps] length_take
variable {A B : Type*} (f : A → B) (m n : ℕ) (a b : Stream' A) (x y : List A)
--compare PiNat, CantorScheme

namespace Discrete
@[simp] lemma append_inf_compose (x y : List A) :
  (x ++ₛ ·) ∘ (y ++ₛ ·) = ((x ++ y) ++ₛ ·) := by
  ext1; simp
@[simp] lemma subAtInf_append (T : Set (Stream' A)) (x y : List A) :
  (y ++ₛ ·)⁻¹' ((x ++ₛ ·)⁻¹' T) = ((x ++ y) ++ₛ ·)⁻¹' T := by
  simp [← Set.preimage_comp]

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def principalOpen : Set (Stream' A) := Set.range (x ++ₛ ·)
@[simp] lemma principalOpen_nil : @principalOpen A [] = Set.univ := by simp [principalOpen]
@[simp] lemma principalOpen_append :
  x ++ₛ a ∈ principalOpen (x ++ y) ↔ a ∈ principalOpen y := by simp [principalOpen]
@[simp] lemma principalOpen_append_nil : x ++ₛ a ∈ principalOpen x := by
  simpa using principalOpen_append a x []
@[simp] lemma principalOpen_cons_nil (a : A) (as : Stream' A) : as.cons a ∈ principalOpen [a] := by
  apply principalOpen_append_nil
@[simp] lemma extend_sub : a ∈ principalOpen (a.take n) := by
  use a.drop n; simp
lemma principalOpen_iff_restrict : a ∈ principalOpen x ↔ x = a.take x.length := by
  constructor
  · rintro ⟨b, _, rfl⟩; simp [take_append_of_le_length]
  · rintro h; rw [h]; exact extend_sub _ _
lemma principalOpen_cons {as : Stream' A} {x : List A} {a : A} :
  as ∈ principalOpen (a :: x) ↔ as.get 0 = a ∧ tail as ∈ principalOpen x := by
  simp_rw [principalOpen, Set.mem_range]
  nth_rw 1 [← exists_and_left, ← cons_head_tail as]
  simp_rw [cons_append_stream, cons_injective2.eq_iff, Eq.comm]
lemma principalOpen_index : a ∈ principalOpen x ↔ ∀ (n) (_ : n < x.length), a.get n = x[n] := by
  rw [principalOpen_iff_restrict]; constructor <;> intro h
  · intro n h'; simp_rw (config := {singlePass := true}) [h, take_get]
  · symm; apply List.ext_getElem (by simp)
    simp; tauto --simpa using h --fails since mathlib update
lemma principalOpen_concat {as : Stream' A} {x : List A} {a : A} :
  as ∈ principalOpen (x ++ [a]) ↔ as ∈ principalOpen x ∧ as.get x.length = a := by
  induction x generalizing as with
  | nil => simp [principalOpen_cons]
  | cons x xs ih =>
    simp [principalOpen_cons, @ih (tail as), and_assoc]
lemma principalOpen_restrict : a ∈ principalOpen (b.take n) ↔ ∀ m < n, a.get m = b.get m := by
  rw [principalOpen_index]; simp (config := {contextual := true})
@[simp] lemma principalOpen_sub : principalOpen (x ++ y) ⊆ principalOpen x := by
  intro _ ⟨z, h⟩; use y ++ₛ z; dsimp only; rwa [← append_append_stream]
@[gcongr] lemma principalOpen_mono {x y : List A} (h : x <+: y) :
  principalOpen y ⊆ principalOpen x := by obtain ⟨z, rfl⟩ := h; apply principalOpen_sub

lemma principalOpen_complement : (principalOpen x)ᶜ
  = ⋃ (y) (_ : x.length = y.length ∧ x ≠ y), principalOpen y := by
  ext a; constructor <;> simp only [Set.mem_iUnion]
  · intro h; use a.take x.length
    conv => simp
    intro h'; apply h; rw [h']; simp
  · intro ⟨x', ⟨hl, hne⟩, ⟨a1, h1⟩⟩ ⟨a2, h2⟩
    exact hne (append_left_injective (x := x) (y := x') (a := a2) (b := a1) (by
      dsimp at h1 h2
      rw [h2, h1]) hl)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
scoped instance prodDisc A : TopologicalSpace (Stream' A) :=
  Pi.topologicalSpace (t₂ := fun _ ↦ ⊥)

section «Section1»
/-- Auxiliary declaration for the Borel determinacy formalization. -/
local instance instTopologicalSpaceLeanPool : TopologicalSpace A := ⊥
local instance : DiscreteTopology A := ⟨rfl⟩
lemma continuous_pi' {X} [TopologicalSpace X] {f : X → Stream' A}
  (h : ∀ i, Continuous fun a => (f a).get i) : Continuous f :=
  continuous_pi_iff.2 h
lemma drop_con : Continuous (@drop A n) := continuous_pi' fun i ↦ continuous_apply (i + n)
lemma tail_con : Continuous (@tail A) := drop_con 1
lemma append_con : Continuous (x ++ₛ ·) := by
  apply continuous_pi'; intro i; rcases lt_or_ge i x.length with h | h
  · simp_rw [get_append_left _ _ _ h]; exact continuous_const
  · obtain ⟨i, rfl⟩ := le_iff_exists_add.mp h
    simp_rw [get_append_right]
    change @Continuous (∀ _ : ℕ, A) A Pi.topologicalSpace ⊥ (fun a ↦ a i)
    exact continuous_apply i
/-- The principal opens form a neighborhood basis for the product topology. -/
lemma hasBasis_principalOpen : (nhds a).HasBasis
  (fun x ↦ a ∈ principalOpen x) (fun x ↦ principalOpen x) := by
  rw [show @nhds (Stream' A) (prodDisc A) a =
      Filter.pi (fun i : ℕ ↦ Pure.pure (f := Filter) (a i)) by
    change @nhds (∀ _ : ℕ, A) (Pi.topologicalSpace) a =
      Filter.pi (fun i : ℕ ↦ Pure.pure (f := Filter) (a i))
    rw [nhds_pi]
    simp [nhds_discrete]]
  apply Filter.HasBasis.to_hasBasis (Filter.hasBasis_pi_pure (fun i : ℕ ↦ a i))
  · intro I hI
    have ⟨N, hN⟩ := hI.bddAbove
    refine ⟨a.take (N + 1), extend_sub _ _, fun b hb n hn ↦ ?_⟩
    exact (principalOpen_restrict (a := (b : Stream' A)) (b := a) (n := N + 1)).mp hb
      n <| lt_of_le_of_lt (hN hn) (Nat.lt_succ_self _)
  · intro x hx
    refine ⟨(Finset.range x.length : Set ℕ), Finset.finite_toSet _, fun b hb ↦ ?_⟩
    exact (principalOpen_index (a := (b : Stream' A)) (x := x)).mpr fun n hn ↦
      (hb n (by simp [hn])).trans ((principalOpen_index (a := a) (x := x)).mp hx n hn)
end «Section1»

lemma hasBasis_principalOpen' : (nhds a).HasBasis
  (fun n ↦ n ≥ m) (fun n ↦ principalOpen (a.take n)) := by
  apply Filter.HasBasis.to_hasBasis (hasBasis_principalOpen a)
  · intro x hx; rw [principalOpen_iff_restrict] at hx; rw [hx]
    use m + x.length; simp [principalOpen_mono]
  · intro n _; use a.take n; simp
@[simp] lemma principalOpen_isOpen : IsOpen (principalOpen x) :=
  isOpen_iff_mem_nhds.mpr fun a h ↦ (hasBasis_principalOpen a).mem_iff.mpr ⟨x, h, subset_rfl⟩
@[simp] lemma principalOpen_isClosed : IsClosed (principalOpen x) := by
  rw [← isOpen_compl_iff, principalOpen_complement]
  exact isOpen_biUnion fun i _ ↦ principalOpen_isOpen i
end Discrete
end Stream'

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Tree.Trees. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Tree.Trees

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace Descriptive.Tree
--TODO if continue commits, add newline between declarations before
variable {A A' : Type*} (S T : tree A) (x y : List A)

/-- Set of children of node x as elements of T -/
def ExtensionsAt {T : tree A} (x : T) := { a : A // x.val ++ [a] ∈ T }
namespace ExtensionsAt
variable {S T}
variable {n : ℕ} {x : T} (a : ExtensionsAt x)
/-- The underlying list of a child -/
def val' := x.val ++ [a.val]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps coe] def valT' : T := ⟨a.val', a.prop⟩
@[ext] lemma ext {a b : ExtensionsAt x} (h : a.val = b.val) : a = b := Subtype.ext h
lemma ext_val' {a b : ExtensionsAt x} (h : a.val' = b.val') : a = b := by
  ext; simpa [val'] using h
lemma ext_valT' {a b : ExtensionsAt x} (h : a.valT' = b.valT') : a = b :=
  ext_val' <| congr_arg Subtype.val h
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def drop {T : tree A} {n : ℕ} {x : T} :
  ExtensionsAt x ≃ ExtensionsAt (Tree.drop T n x) where --TODO fix T explicit
  toFun a := ⟨a.val, by simpa [← List.append_assoc] using a.prop⟩
  invFun a := ⟨a.val, by simpa [← List.append_assoc] using a.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] lemma val'_length :
  a.val' (A := no_index _).length (α := no_index _) = x.val.length (α := no_index _) + 1 := by
  simp [ExtensionsAt.val']
lemma val'_get_last_of_eq (a : ExtensionsAt x) (h : n = x.val.length) :
  a.val'[n]'(by simp [h]) = a.val := by simp [val', h]
@[simp↓ 1100] lemma val'_get_last (a : ExtensionsAt x) :
  a.val' (A := no_index _)[x.val.length (α := no_index _)] = a.val := by simp [val']
lemma val'_take_of_le (a : ExtensionsAt x) (h : n ≤ x.val.length) :
  a.val'.take n = x.val.take n := by simpa [val']
lemma val'_take_of_eq (a : ExtensionsAt x) (h : n = x.val.length) :
  a.val'.take n = x.val := by simp [val', h]
@[simp↓ 1100] lemma val'_take (a : ExtensionsAt x) :
  a.val' (A := no_index _).take (x.val.length (α := no_index _)) = x.val := by simp [val']
lemma valT'_take_of_le (a : ExtensionsAt x) (h : n ≤ x.val.length) :
  take n a.valT' = take n x := Subtype.ext <| a.val'_take_of_le h
lemma valT'_take_of_eq (a : ExtensionsAt x) (h : n = x.val.length) :
  take n a.valT' = x := Subtype.ext <| a.val'_take_of_eq h
@[simp↓ 1100] lemma valT'_take (a : ExtensionsAt x) :
  take (x.val.length (α := no_index _)) a.valT'  (A := no_index _) = x := Subtype.ext a.val'_take
end ExtensionsAt

/-- A tree is pruned if it has no leaves -/
def IsPruned : Prop := ∀ x : T, Nonempty (ExtensionsAt x)
lemma IsPruned.sub {T : tree A} (h : IsPruned T) (x : List A) : IsPruned (subAt T x) := by
  intro ⟨y, h'⟩
  simpa only [ExtensionsAt, nonempty_subtype, List.append_assoc, mem_subAt] using h ⟨_, h'⟩
lemma IsPruned.pullSub {T : tree A} (hP : IsPruned T) (x : List A) : IsPruned (pullSub T x) := by
  intro ⟨y, hy⟩; rcases lt_or_ge y.length x.length with h | h
  · rw [mem_pullSub_short (by omega), List.prefix_iff_eq_take] at hy; use x.get ⟨y.length, h⟩
    simp_rw (config := {singlePass := true}) [hy.1]
    conv => simp [h.le]
    constructor
    · rw [List.take_take]; apply List.take_prefix
    · rw [List.drop_take]; simpa [h] using hy.2
  · rw [mem_pullSub_long h] at hy; obtain ⟨z, hz, rfl⟩ := hy; obtain ⟨a, ha⟩ := hP ⟨z, hz⟩
    use a; simpa
@[simp] lemma pullSub_ne {T : tree A} x : [] ∈ pullSub T x ↔ [] ∈ T := by
  simp [mem_pullSub_short]
@[simp] lemma top_isPruned [h : Nonempty A] : IsPruned (⊤ : tree A) :=
  fun _ ↦ ⟨h.some, CompleteSublattice.mem_top⟩

/-- Order elements of a tree by the prefix relation -/
@[simps] instance instPartialOrderTree (T : tree A) : PartialOrder T where
  le x y := x.val <+: y.val
  le_refl _ := List.prefix_refl _
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm _ _ h h' :=
    Subtype.ext <| List.IsPrefix.eq_of_length h <| h.length_le.antisymm h'.length_le
lemma apply_append {S : tree A} {T : tree A'} (f : OrderHom S T)
  {x y : List A} (h : x ++ y ∈ S) :
  ∃ z, (f ⟨x ++ y, h⟩).val = f ⟨x, mem_of_append h⟩ ++ z :=
  let ⟨z, h⟩ := f.monotone (a := ⟨x, mem_of_append h⟩) (b := ⟨_, h⟩) ⟨y, rfl⟩
  ⟨z, h.symm⟩

attribute [mfld_simps] take_coe drop_coe ExtensionsAt.valT'_coe ExtensionsAt.val'_length
end Tree
end Descriptive

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Tree.TreeBody. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Tree.TreeBody

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace Descriptive.Tree
open Stream'.Discrete

variable {A : Type*} (S T : tree A)

/-- The body of a tree T, also written [T] in the literature, is the set of infinite branches,
  implemented as `Stream` -/
def body : Set (Stream' A) := { y | ∀ x, y ∈ principalOpen x → x ∈ T }
@[gcongr] lemma body_mono {S T : tree A} (h : S ≤ T) : body S ⊆ body T :=
  fun _ h' x y ↦ h (h' x y)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simp] lemma take_mem_body {T : tree A} {x} (h : x ∈ body T) n : x.take n ∈ T := h _ (by simp)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps coe] def body.take {T : tree A} (n : ℕ) (x : body T) : T := ⟨_, take_mem_body x.2 n⟩
attribute [mfld_simps] body.take_coe
lemma mem_body_of_take m (T : tree A) (x : Stream' A) (h : ∀ n ≥ m, x.take n ∈ T) :
  x ∈ body T := by
  intro y hy; rw [principalOpen_iff_restrict] at hy
  simpa [← hy] using Tree.take_mem ⟨_, h (m + y.length) (by omega)⟩ (n := y.length)

/-- Taking bodies preserves arbitrary intersections -/
def bodyInfHom : sInfHom (tree A) (Set (Stream' A)) where
  toFun := Tree.body
  map_sInf' := by
    intro s; ext a; simp only [body, principalOpen, Set.mem_range, CompleteSublattice.mem_sInf,
      forall_exists_index, Set.sInf_eq_sInter, Set.sInter_image, Set.mem_iInter]
    constructor
    · rintro h T hT x a rfl; exact h x a rfl _ hT
    · rintro h x a rfl T hT; exact h T hT _ _ rfl
@[simp] lemma body_inter {S T : tree A} : body (S ⊓ T) = body S ∩ body T := by
  change bodyInfHom (S ⊓ T) = bodyInfHom S ∩ bodyInfHom T; simp
@[simp] lemma body_bot : body (⊥ : tree A) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; exact fun x h ↦ h [] (by simp)
@[simp] lemma body_isClosed : IsClosed (body T) := by
  simp_rw [← isOpen_compl_iff, isOpen_iff_mem_nhds, mem_nhds_iff]
  intro a ha
  conv at ha => simp [body]
  let ⟨x, ha1, ha2⟩ := ha
  exact ⟨principalOpen x, fun a ah h ↦ ha2 (h _ ah), principalOpen_isOpen x, ha1⟩

@[simp] lemma subAt_body (x : List A) :
  body (subAt T x) = (x ++ₛ ·)⁻¹' (body T) := by
  ext a; constructor
  · intro h y ⟨b, h'⟩
    apply mem_of_append (y := b.take (x.length - y.length))
    have hx : x ++ a.take (y.length - x.length) ∈ T := by
      simpa using h (a.take (y.length - x.length)) (extend_sub _ _)
    convert hx using 1
    apply List.ext_getElem (by simp; omega)
    simp [Stream'.append_take, h']
  · intro h _ _; apply h; simpa

/-- Appending lists to the front of a branch lifts as an operation on bodies -/
@[simps -fullyApplied coe]
def body.append {T : tree A} (x : List A) (y : body (subAt T x)) : body T :=
  ⟨x ++ₛ y.val, by simpa using y.prop⟩
@[simp] lemma body_append_nil (y : body T) : body.append (T := no_index _) [] y = y := rfl
lemma body.append_con {T : tree A} (x : List A) : Continuous (@body.append A T x) :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
    (Stream'.Discrete.append_con x).comp continuous_subtype_val
@[congr] lemma range_body_append (x y : List A) (h : x = y) :
  Set.range (@body.append _ T x) = Set.range (@body.append _ T y) := by congr!
@[simp] lemma subtype_body_append x :
  Subtype.val '' Set.range (@body.append _ T x) = principalOpen x ∩ body T := by
  ext a; constructor
  · rintro ⟨_, ⟨⟨a, rfl⟩, rfl⟩⟩
    exact ⟨by simp, by simpa [subAt_body] using a.prop⟩
  · rintro ⟨⟨b, rfl⟩, ha⟩; use ⟨x ++ₛ b, ha⟩, ⟨⟨b, by simpa⟩, rfl⟩
/-- Dropping the first elements of a branch lifts as an operation on bodies -/
@[simps -fullyApplied coe]
def body.drop {T : tree A} (n : ℕ) (x : body T) : body (subAt T (x.val.take n)) :=
  ⟨x.1.drop n, by simp⟩

section «Section1»
variable {T : tree A} (X : Set (body T)) (x : List A)
@[simp] lemma subAt_body_image : Subtype.val '' ((body.append x)⁻¹' X)
  = (x ++ₛ ·)⁻¹' (Subtype.val '' X) := by
  ext; simp; tauto
lemma subAt_body_image_compl : Subtype.val '' ((body.append x)⁻¹' X)ᶜ
    = (x ++ₛ ·)⁻¹' body T \ (x ++ₛ ·)⁻¹' (Subtype.val '' X) := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    constructor
    · exact (body.append x b).prop
    · rintro ⟨z, hz, hz_eq⟩
      apply hb
      have hbz : body.append x b = z := by
        ext1
        exact hz_eq.symm
      simpa [hbz] using hz
  · intro h
    refine ⟨⟨a, ?_⟩, ?_, rfl⟩
    · simpa [subAt_body] using h.1
    · intro ha
      exact h.2 ⟨body.append x ⟨a, by simpa [subAt_body] using h.1⟩, ha, rfl⟩
lemma subAt_body_image_compl_preimage (y : List A) :
    (fun a ↦ y ++ₛ a) ⁻¹' (Subtype.val '' ((body.append x)⁻¹' X)ᶜ)
      = (fun a ↦ x ++ₛ (y ++ₛ a)) ⁻¹' body T \
        (fun a ↦ x ++ₛ (y ++ₛ a)) ⁻¹' (Subtype.val '' X) := by
  ext a
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_compl_iff, Subtype.exists, subAt_body,
    exists_and_right, exists_eq_right, Set.mem_diff, not_exists]
  tauto
lemma subAt_body_image_compl_compl_preimage (y : List A) :
    (fun a ↦ y ++ₛ a) ⁻¹' (Subtype.val '' ((body.append x)⁻¹' X)ᶜᶜ)
      = (fun a ↦ x ++ₛ (y ++ₛ a)) ⁻¹' (Subtype.val '' X) := by
  ext a
  simp
lemma mem_subAt_body y : y ∈ (body.append x)⁻¹' X ↔ x ++ₛ y.val ∈ Subtype.val '' X := by
  simp [body.append, by simpa using y.prop]
end «Section1»

@[simp] lemma pullSub_body (T : tree A) (x : List A) :
  body (pullSub T x) = (x ++ₛ ·) '' body T := by
  ext y; constructor
  · intro h; obtain ⟨z, hzT, hzE⟩ :=
      (mem_pullSub_long (y := y.take x.length) (by simp)).mp (h _ (by simp))
    have hzE' := congr_arg List.length hzE; conv at hzE' => simp
    subst hzE'; conv at hzE => simp
    rw [← Stream'.append_take_drop x.length y, hzE]
    conv => simp
    intro z hz; specialize h (x ++ z); rw [← Stream'.append_take_drop x.length y, hzE] at h
    simpa using h (by rwa [principalOpen_append])
  · rintro ⟨a, haB, rfl⟩; apply mem_body_of_take x.length
    intro n hn; obtain ⟨m, rfl⟩ := le_iff_exists_add.mp hn; rw [← Stream'.append_take]
    simp [haB]

lemma IsPruned.body_ne_iff_ne {T : tree A} (h : IsPruned T) :
  (body T).Nonempty ↔ [] ∈ T := by
  constructor
  · intro ⟨a, ha⟩; apply ha; simp
  · intro hne
    let f (n : ℕ) : T := Nat.recOn n ⟨[], hne⟩ (fun _ p ↦ ⟨_, (Classical.choice (h p)).prop⟩)
    let a (n : ℕ) : A := List.getLast (f (n + 1)).val (by simp [f])
    use a; intro x h'; suffices x = (f x.length).val by rw [this]; exact (f x.length).prop
    induction x using List.reverseRecOn with
    | nil => dsimp [f]
    | append_singleton x b ih =>
      specialize ih (principalOpen_sub _ _ h')
      rw [List.length_append, List.length_eq_one_iff.mpr ⟨b, rfl⟩]
      obtain ⟨z, h'⟩ := h'; apply_fun (fun y ↦ y.get x.length) at h'; conv at h' => simp
      simp_rw [h', a]; congr!; simp [Stream'.get, f]
lemma isPruned_iff_principalOpen_ne {T : tree A} :
  IsPruned T ↔ ∀ x : T, (principalOpen x ∩ body T).Nonempty := by
  constructor
  · intro hP x; obtain ⟨y, h⟩ := (hP.sub x.val).body_ne_iff_ne.mpr (by simp)
    use x.val ++ₛ y; simpa using h
  · intro h x; obtain ⟨y, hx, hT⟩ := h x; use y.get x.val.length
    rw [principalOpen_iff_restrict] at hx; nth_rw 1 [hx, ← Stream'.take_succ']
    exact hT _ (extend_sub _ y)

end Descriptive.Tree

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Game.Player. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Game.Player

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame

/-- a player in a Gale-Stewart game -/
inductive Player
  | zero
  | one

section «Section1»
attribute [mfld_simps]
  iff_true iff_false true_iff false_iff
  and_true true_and and_false false_and
  or_true true_or or_false false_or
  ite_eq_iff eq_ite_iff ite_prop_iff_or
  --apply_ite
  --maybe reduce priority to stop (apply_ite (Eq _))
attribute [mfld_simps] reduceCtorEq
end «Section1»

variable {A : Type*} (x : List A) (p q : Player)
namespace Player
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def toNat : Player → ℕ
  | zero => 0
  | one => 1
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[mfld_simps] lemma apply_ite_toNat (P : Prop) [Decidable P] (a b : Player) :
    toNat (if P then a else b) = if P then toNat a else toNat b := by
  simpa using (apply_ite toNat P a b)
@[simp, mfld_simps] lemma zero_toNat : zero.toNat = 0 := rfl
@[simp, mfld_simps] lemma one_toNat : one.toNat = 1 := rfl
@[ext] lemma ext (h : p.toNat = q.toNat) : p = q := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def swap : Player → Player
  | zero => one
  | one => zero
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[mfld_simps] lemma apply_ite_swap (P : Prop) [Decidable P] (a b : Player) :
    swap (if P then a else b) = if P then swap a else swap b := by
  simpa using (apply_ite swap P a b)
@[simp, mfld_simps] lemma swap_zero : zero.swap = one := rfl
@[simp, mfld_simps] lemma swap_one : one.swap = zero := rfl

/-- if `p` moves in position `[]`, then `p.residual x` moves in position `x` -/
@[mfld_simps] def residual := if x.length % 2 = 0 then p else p.swap
end Player

/-- is player `p` to move in position `x`? -/
@[mfld_simps] def IsPosition (x : List A) (p : Player) : Prop := x.length % 2 = p.toNat



namespace Player
@[simp] lemma residual_swap :
  (p.residual x).swap = p.swap.residual x := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_residual {x y : List A} :
  (p.residual x).residual y = p.residual (x ++ y) := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_even (h : x.length % 2 = 0) :
  p.residual x = p := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_odd (h : x.length % 2 = 1) :
  p.residual x = p.swap := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_append_both {y} : (p.residual (x ++ (y ++ x))) = p.residual y := by
  (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_cons {a} : (p.residual (a :: x)) = (p.residual x).swap := by
  (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_append_cons {a} {y} :
  (p.residual (x ++ a :: y)) = (p.residual (x ++ y)).swap := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
lemma residual_concat {a} : (p.residual (x ++ [a])) = (p.residual x).swap := by
  (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
lemma residual_concat2 {a b} : (p.residual (x ++ [a, b])) = p.residual x := by
  (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
end Player
/-this should probably be removed
namespace Player
@[simp] lemma zero_toNat_iff : p.toNat = 0 ↔ p = zero := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma zero_toNat_iff' : 0 = p.toNat ↔ p = zero := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma one_toNat_iff : p.toNat = 1 ↔ p = one := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma one_toNat_iff' : 1 = p.toNat ↔ p = one := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))

@[simp] lemma equal_swap_ne : p ≠ q ↔ p = q.swap := by
  cases p <;> cases q <;> tauto
@[simp] lemma swap_rhs : p.swap = q ↔ p = q.swap := by
  cases p <;> cases q <;> tauto
@[simp] lemma swap_swap : p.swap.swap = p := by cases p <;> rfl
@[simp] lemma swap_toNat : p.swap.toNat = 1 - p.toNat := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))

@[simp] lemma residual_even (h : x.length % 2 = 0) :
  p.residual x = p := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_odd (h : x.length % 2 = 1) :
  p.residual x = p.swap := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_residual {x y : List A} :
  (p.residual x).residual y = p.residual (x ++ y) := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_toNat : (p.residual x).toNat = (p.toNat + x.length) % 2 := by
  (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_swap :
  (p.residual x).swap = p.swap.residual x := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_cons {a} : (p.residual (a :: x)) = (p.residual x).swap := by
  (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_concat {a} : (p.residual (x ++ [a])) = (p.residual x).swap := by
  (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_concat2 {a b} : (p.residual (x ++ [a, b])) = p.residual x := by
  (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual_append_both {y} : (p.residual (x ++ (y ++ x))) = p.residual y := by
  (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
end Player
namespace IsPosition
lemma append_left {x y : List A} :
  IsPosition (x ++ y) p ↔ (x.length % 2 = 0 ↔ IsPosition y p) := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
lemma append_right {x y : List A} :
  IsPosition (x ++ y) p ↔ (y.length % 2 = 0 ↔ IsPosition x p) := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma append_both {x y : List A} :
  IsPosition (x ++ (y ++ x)) p ↔ IsPosition y p := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma even {p : Player} {x : List A} (h : x.length % 2 = 0) :
  IsPosition x p ↔ p = Player.zero := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma odd {p : Player} {x : List A} (h : x.length % 2 = 1) :
  IsPosition x p ↔ p = Player.one := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma not {x : List A} {p : Player} :
  ¬ IsPosition x p ↔ IsPosition x p.swap := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma change {x : List A} {a : A} {p : Player} :
  IsPosition (x ++ [a]) p ↔ IsPosition x p.swap := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma change2 {x : List A} {a b : A} {p : Player} :
  IsPosition (x ++ [a, b]) p ↔ IsPosition x p := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma cons {x : List A} {a : A} {p : Player} :
  IsPosition (a :: x) p ↔ IsPosition x p.swap := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma residual {x y : List A}  {p : Player} :
  IsPosition y (p.residual x) ↔ IsPosition (x ++ y) p := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
end IsPosition-/

end GaleStewartGame

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Game.Strategies. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Game.Strategies

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame
open Descriptive Tree
variable {A : Type*} (T : tree A) (p : Player)
/-- a `PreStrategy` is a weak form of a strategy given by specifying not a single move,
  but a possibly empty set of valid moves in all positions. This can be defined for
  arbitrary trees and not just games as the payoff set is irrelevant -/
def PreStrategy := ∀ x : T, IsPosition x.val p → Set (ExtensionsAt x) --TODO synth arg?
variable {T p}
namespace PreStrategy
@[ext] lemma ext {f g : PreStrategy T p} (h : ∀ x hp, f x hp = g x hp) : f = g :=
  funext fun x ↦ funext (h x)
instance : PartialOrder (PreStrategy T p) where
  le f g := ∀ x hx, f x hx ⊆ g x hx
  le_refl _ _ _ := subset_rfl
  le_trans _ _ _ ab bc _ _ := subset_trans (ab _ _) (bc _ _)
  le_antisymm _ _ ab ba := PreStrategy.ext fun x hp ↦ subset_antisymm (ab x hp) (ba x hp)
variable (S : PreStrategy T p)

/-- the tree of plays valid with a `PreStrategy` -/
def subtree : tree A where
  val := { x | ∃ (hx : x ∈ T), ∀ {y} {a}, (hpr : y ++ [a] <+: x) → (hpo : IsPosition y p)
    → ⟨a, mem_of_prefix hpr hx⟩ ∈ S ⟨y, mem_of_append (mem_of_prefix hpr hx)⟩ hpo }
  property := fun _ _ ⟨hx, h⟩ ↦
    ⟨mem_of_append hx, fun hpr _ ↦ h (hpr.trans (List.prefix_append _ _)) _⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simp] lemma subtree_ne : [] ∈ S.subtree ↔ [] ∈ T := by simp [subtree]
@[simp] lemma subtree_sub : S.subtree ≤ T := fun _ ⟨h, _⟩ ↦ h
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def subtreeIncl (x : S.subtree) : T := ⟨x.val, S.subtree_sub x.prop⟩
attribute [mfld_simps] subtreeIncl_coe

@[gcongr] lemma subtree_mono {f g : PreStrategy T p} (h : f ≤ g) : f.subtree ≤ g.subtree :=
  fun _ ⟨hx, h'⟩ ↦ ⟨hx, fun {y} {_} hpr hpo ↦ h ⟨y, _⟩ hpo (h' hpr hpo)⟩
lemma subtree_fair (x : S.subtree) {a : A} (hp : IsPosition x.val p.swap) :
  x ++ [a] ∈ S.subtree ↔ x ++ [a] ∈ T := by
  refine ⟨fun h ↦ S.subtree_sub h, fun ha ↦ ⟨ha, fun {y b} hpr hpo ↦ ?_⟩⟩
  obtain ⟨hx, h'⟩ := x.prop; rcases List.prefix_concat_iff.mp hpr with heq | hpr
  · obtain ⟨he, _⟩ := List.append_inj' heq rfl
    have hp₁ : x.val.length % 2 = p.swap.toNat := hp
    have hp₂ : x.val.length % 2 = p.toNat := he ▸ hpo
    cases p <;> simp only [Player.swap_zero, Player.swap_one, Player.zero_toNat,
      Player.one_toNat] at hp₁ hp₂ <;> omega
  · exact h' hpr hpo
lemma subtree_compatible (x : S.subtree) (hp : IsPosition x.val p) {a}
  (hx : x.val ++ [a] ∈ S.subtree) : ⟨a, hx.1⟩ ∈ S (S.subtreeIncl x) hp :=
  hx.2 List.prefix_rfl _
lemma subtree_compatible_iff (x : S.subtree) (hp : IsPosition x.val p) {a} :
  x.val ++ [a] ∈ S.subtree ↔ ∃ hx : x.val ++ [a] ∈ T, ⟨a, hx⟩ ∈ S (S.subtreeIncl x) hp := by
  refine ⟨fun h ↦ ⟨h.1, (subtree_compatible S x hp h)⟩, fun h ↦ ⟨h.1, fun {y b} hpr hpo ↦ ?_⟩⟩
  rcases List.prefix_concat_iff.mp hpr with heq | hpr
  · obtain ⟨rfl, heq⟩ := List.append_inj' heq rfl; obtain rfl := by simpa using heq
    exact h.2
  · apply x.prop.2 hpr
lemma subtree_induction {S S' : PreStrategy T p} {x} (h : x ∈ S.subtree)
  (h' : ∀ n (hn : n < x.length), x.take n ∈ S'.subtree → ∀ hp,
    ⟨x[n], by simpa using take_mem ⟨x, subtree_sub _ h⟩⟩ ∈
      S (Tree.take n (S.subtreeIncl ⟨x, h⟩)) hp →
    ⟨x[n], by simpa using take_mem ⟨x, subtree_sub _ h⟩⟩ ∈
      S' (Tree.take n (S.subtreeIncl ⟨x, h⟩)) hp) : x ∈ S'.subtree := by
  suffices ∀ n ≤ x.length, x.take n ∈ S'.subtree by simpa using this x.length le_rfl
  intro n hn
  induction n with
  | zero =>
    simpa using mem_of_prefix x.nil_prefix h
  | succ n ih =>
    rw [← List.take_concat_get' _ _ hn]; specialize ih (by omega)
    by_cases hp : IsPosition (x.take n) p
    · rw [S'.subtree_compatible_iff ⟨_, ih⟩ hp]
      use by simpa using S.subtree_sub (take_mem ⟨x, h⟩)
      apply h' n hn ih
      apply S.subtree_compatible (Tree.take _ ⟨x, h⟩); simpa using take_mem ⟨x, h⟩
    · rw [S'.subtree_fair ⟨_, ih⟩ (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
      simpa using S.subtree_sub (take_mem ⟨x, h⟩)

/-- restrict a `PreStrategy` to a subtree of the game tree -/
def restrictTree (rto : tree A) (hr : rto ≤ T) :
  PreStrategy rto p := fun x hx a ↦ S ⟨x.val, hr x.prop⟩ hx ⟨a.val, hr a.prop⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev restrict (rto : PreStrategy T p.swap) :
  PreStrategy rto.subtree p := S.restrictTree rto.subtree rto.subtree_sub
lemma restrict_sub (rto : tree A) (hr : rto ≤ T) :
  (S.restrictTree rto hr).subtree ≤ S.subtree := fun _ ⟨hx, h⟩ ↦ ⟨hr hx, h⟩
lemma restrict_valid (rto : tree A) (hr : rto ≤ T) :
  (S.restrictTree rto hr).subtree ≤ rto := by simp
@[simp] lemma restrict_subtree (rto : tree A) (hr : rto ≤ T) :
  (S.restrictTree rto hr).subtree = S.subtree ⊓ rto :=
  le_antisymm
    (le_inf (restrict_sub S rto hr) (restrict_valid S rto hr))
    (fun _ h ↦ ⟨h.2, h.1.2⟩)

/-- the residual strategy for the game starting in position x -/
def residual (x : List A) : PreStrategy (subAt T x) (p.residual x) :=
  fun y hy ↦ {a | ⟨a.val, by simpa [List.append_assoc] using a.prop⟩ ∈
      S ⟨x ++ y.val, y.prop⟩ (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))}
lemma sub_residual_subtree (x : List A) :
  subAt S.subtree x ≤ (S.residual x).subtree := by
  intro y ⟨hT, h⟩; use hT; intro _ _ hpr _
  replace hpr := (List.prefix_append_right_inj x).mpr hpr; rw [← List.append_assoc] at hpr
  exact h hpr (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
@[simp] lemma residual_subtree (x : S.subtree) :
  (S.residual x).subtree = subAt S.subtree x := by
  ext y; constructor
  · intro ⟨h, h'⟩; use h; intro z a hpr hpo; have ⟨_, hx⟩ := x.prop
    rcases List.prefix_or_prefix_of_prefix hpr (List.prefix_append _ _) with h | ⟨y', h⟩
    · exact hx h hpo
    · induction y' using List.reverseRecOn with
      | nil => simp [hx, ← h]
      | append_singleton y' b ih =>
        rw [← List.append_assoc] at h; obtain ⟨rfl, rfl⟩ : x ++ y'= z ∧ b = a := by
          have ⟨hz, ha'⟩ := List.append_inj' h rfl; exact ⟨hz, by injection ha'⟩
        apply h'
        · apply (List.prefix_append_right_inj x).mp; rwa [← List.append_assoc]
        · have hp₀ : (x.val ++ y').length % 2 = p.toNat := hpo
          change y'.length % 2 = (p.residual x.val).toNat
          simp only [List.length_append] at hp₀
          cases p <;>
            simp only [Player.residual, Player.apply_ite_toNat, Player.swap_zero,
              Player.swap_one, Player.zero_toNat, Player.one_toNat] at hp₀ ⊢ <;>
            split_ifs <;> omega
  · apply sub_residual_subtree

/-- A quasistrategy is a `PreStrategy` that allows at least one move in every position -/
def IsQuasi (S : PreStrategy T p) := ∀ x hx, (S x hx).Nonempty
end PreStrategy
variable (T p) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def QuasiStrategy := PSigma (@PreStrategy.IsQuasi A T p)
@[ext] lemma QuasiStrategy.ext {f g : QuasiStrategy T p} (h : f.1 = g.1) : f = g := by
  obtain ⟨f, hf⟩ := f; obtain ⟨g, hg⟩ := g
  conv at h => simp
  simp_rw [h] --make general lemma?
variable (T p) in
/-- A quasistrategy is a `PreStrategy` that allows exactly one move in every position -/
def Strategy := ∀ x : T, IsPosition x.val p → ExtensionsAt x
@[ext] lemma Strategy.ext {f g : Strategy T p} (h : ∀ x hp, f x hp = g x hp) : f = g :=
  funext fun x ↦ funext (h x)

@[congr] lemma PreStrategy.eval_val_congr {U : tree A}
  (S S' : PreStrategy U p) (h : S = S') (x x' : U) (h' : x = x') hp :
  Subtype.val '' (S x hp) = Subtype.val '' (S' x' (by subst h'; exact hp)) := by
  subst h
  subst h'
  rfl
lemma PreStrategy.eval_mem_congr {U : tree A} (S : PreStrategy U p) {x x' : U}
    (hx : x = x') (hp : IsPosition x.val p) (hp' : IsPosition x'.val p)
    {a : ExtensionsAt x} {a' : ExtensionsAt x'} (ha : a.val = a'.val) :
    a ∈ S x hp ↔ a' ∈ S x' hp' := by
  subst hx
  have haa : a = a' := ExtensionsAt.ext ha
  subst haa
  have hhp : hp = hp' := Subsingleton.elim hp hp'
  subst hhp
  rfl
@[congr] lemma Strategy.eval_val_congr {U : tree A} (S S' : Strategy U p) (h : S = S') (x x' : U)
  (h' : x = x') hp : (S x hp).val = (S' x' (by subst h'; exact hp)).val := by
  subst h
  subst h'
  rfl

/-- regard a Strategy as PreStrategy -/
abbrev Strategy.pre (S : Strategy T p) : PreStrategy T p := fun x hx ↦ {S x hx}
@[simp] lemma Strategy.isQuasi (S : Strategy T p) : S.pre.IsQuasi := by
  simp [PreStrategy.IsQuasi]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev Strategy.quasi (S : Strategy T p) : QuasiStrategy T p := ⟨S.pre, S.isQuasi⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
noncomputable def PreStrategy.IsQuasi.choose {S : PreStrategy T p} (h : S.IsQuasi) :
  Strategy T p := fun x hp ↦ (h x hp).some
lemma PreStrategy.choose_sub {S : PreStrategy T p} (h : S.IsQuasi) :
  h.choose.pre ≤ S := by
  intro x hp
  simpa [GaleStewartGame.PreStrategy.IsQuasi.choose] using (h x hp).some_mem

lemma QuasiStrategy.subtree_isPruned (S : QuasiStrategy T p) (hT : IsPruned T) :
  IsPruned S.1.subtree := by
  intro ⟨x, ⟨hx, h⟩⟩; by_cases hp : IsPosition x p
  · use (S.2 ⟨x, hx⟩ hp).some.val; rw [S.1.subtree_compatible_iff _ hp]
    exact ⟨_, (S.2 ⟨x, hx⟩ hp).some_mem⟩
  · obtain ⟨a, ha⟩ := hT ⟨_, hx⟩
    exact ⟨a, (S.1.subtree_fair ⟨x, ⟨hx, h⟩⟩ (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).mpr ha⟩
lemma PreStrategy.IsQuasi.restrictTree_isQuasi {S : PreStrategy T p} (rto : tree A)
  (h : S.IsQuasi) (hfair : ∀ (x : rto) (a : A), IsPosition x.val p →
  x ++ [a] ∈ T → x ++ [a] ∈ rto) (hr : rto ≤ T) : (S.restrictTree rto hr).IsQuasi := by
  intro x hp; let ⟨nev, nep⟩ := h ⟨x.val, hr x.prop⟩ hp
  use ⟨nev.val, hfair x nev.val hp nev.prop⟩, nep
lemma PreStrategy.IsQuasi.restrict_isQuasi {S : PreStrategy T p} (rto : PreStrategy T p.swap)
  (h : S.IsQuasi) : (S.restrict rto).IsQuasi :=
  GaleStewartGame.PreStrategy.IsQuasi.restrictTree_isQuasi rto.subtree h (by
    intro x a hp hx; rwa [rto.subtree_fair x (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))])
    rto.subtree_sub
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev QuasiStrategy.restrict (S : QuasiStrategy T p) (rto : PreStrategy T p.swap) :
  QuasiStrategy rto.subtree p := ⟨_, S.2.restrict_isQuasi rto⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def QuasiStrategy.residual (S : QuasiStrategy T p) (x : List A) :
  QuasiStrategy (subAt T x) (p.residual x) := ⟨S.1.residual x, by
  intro y hy; have ne := S.2 ⟨x ++ y.val, y.prop⟩ (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
  use ⟨ne.choose.val, by simpa using ne.choose.prop⟩, ne.choose_spec⟩

end GaleStewartGame

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Game.Games. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Game.Games

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame
open Stream'.Discrete Descriptive Tree

variable {A : Type*} {p : Player}

/-- a Gale-Stewart game is given by a tree of valid plays (usually pruned) and a payoff set
  specifying the winner of an infinite play `a` : player 0 wins if and only if `a ∈ G.payoff` -/
@[ext 900] structure Game (A : Type*) where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  tree : tree A
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  payoff : Set (body tree)
@[congr] lemma subtype_payoff {G G' : Game A} (h : G = G') :
  Subtype.val '' G.payoff = Subtype.val '' G'.payoff := by congr!
namespace Game
@[ext] lemma ext' {G G' : Game A} (ht : G.tree = G'.tree)
  (hp : Subtype.val '' G.payoff = Subtype.val '' G'.payoff) : G = G' := by
  ext1
  · exact ht
  · apply Set.hEq_of_image_eq _ hp
    rw [ht]
/-- The residual game starting in position x -/
@[simps tree] def residual (G : Game A) (x : List A) : Game A where
  tree := subAt G.tree x
  payoff := (body.append x)⁻¹' if x.length % 2 = 0 then G.payoff else G.payoffᶜ
@[simp] lemma residual_payoff_even (G : Game A) (x : List A) (h : x.length % 2 = 0) :
  (G.residual x).payoff = (body.append x)⁻¹' G.payoff := by simp [residual, h]
@[simp] lemma residual_payoff_odd (G : Game A) (x : List A) (h : x.length % 2 = 1) :
  (G.residual x).payoff = ((body.append x)⁻¹' G.payoff)ᶜ := by simp [residual, h]
@[simp] lemma residual_nil (G : Game A) : G.residual [] = G := rfl
@[simp] lemma residual_append (G : Game A) (x y : List A) :
  (G.residual x).residual y = G.residual (x ++ y) := by
  ext1
  · simp [residual]
  · by_cases hy : y.length % 2 = 0
    · by_cases hx : x.length % 2 = 0
      · have hxy : (x.length + y.length) % 2 = 0 := by omega
        simp [residual, hy, hx, hxy]
      · have hxy : (x.length + y.length) % 2 = 1 := by omega
        simp [residual, hy, hx, hxy]
    · by_cases hx : x.length % 2 = 0
      · have hxy : (x.length + y.length) % 2 = 1 := by omega
        conv => simp [residual, hy, hx, hxy]
        ext a
        conv => simp
        constructor
        · rintro ⟨ha, hnot⟩
          constructor
          · exact ha
          · intro ha' hpay
            exact hnot hpay
        · rintro ⟨ha, hnot⟩
          refine ⟨ha, ?_⟩
          intro hpay
          exact hnot ha hpay
      · have hx1 : x.length % 2 = 1 := Nat.mod_two_ne_zero.mp hx
        have hy1 : y.length % 2 = 1 := Nat.mod_two_ne_zero.mp hy
        have hxy : (x.length + y.length) % 2 = 0 := by omega
        conv => simp [residual, hy, hx, hxy]
        ext a
        conv => simp
        constructor
        · rintro ⟨ha, hnn⟩
          refine ⟨ha, ?_⟩
          by_contra hnot
          exact hnn fun hpay ↦ hnot (by simpa [body.append] using hpay)
        · rintro ⟨ha, hpay⟩
          refine ⟨ha, ?_⟩
          intro hnot
          exact hnot (by simpa [body.append] using hpay)
lemma empty_of_tree (G : Game A) (h : G.tree = ⊥) : G = ⟨⊥, ∅⟩ := by
  ext1 <;> simp [Set.eq_empty_iff_forall_notMem, h]
lemma residual_notMem (G : Game A) (x : List A) (h : x ∉ G.tree) : G.residual x = ⟨⊥, ∅⟩ := by
  apply empty_of_tree; simpa
end Game

variable {G : Game A}
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev PreStrategy.subgame (S : PreStrategy G.tree p) : Game A where
  tree := S.subtree
  payoff := Subtype.val⁻¹' G.payoff

namespace Player
/-- player p wins if and only if the resulting play lies in `p.payoff G` -/
def payoff (p : Player) (G : Game A) : Set (body G.tree) := match p with
  | zero => G.payoff
  | one => G.payoffᶜ
@[simp] lemma payoff_zero : zero.payoff G = G.payoff := rfl
@[simp] lemma payoff_one : one.payoff G = G.payoffᶜ := rfl
@[simp] lemma payoff_swap : p.swap.payoff G = (p.payoff G)ᶜ := by cases p <;> simp
@[simp] lemma payoff_swap_residual {x : List A} :
  (p.swap.residual x).payoff G = ((p.residual x).payoff G)ᶜ := by
  rw [← p.residual_swap, payoff_swap]
@[simp] lemma payoff_residual x :
  p.payoff (G.residual x) = (body.append x)⁻¹' (p.residual x).payoff G := by
  by_cases h : x.length % 2 = 0
  · cases p
    · unfold Player.payoff Player.residual
      rw [if_pos h]
      rw [Game.residual_payoff_even G x h]
    · unfold Player.payoff Player.residual
      rw [if_pos h]
      rw [Game.residual_payoff_even G x h]
      ext y
      rfl
  · have hodd : x.length % 2 = 1 := Nat.mod_two_ne_zero.mp h
    cases p
    · unfold Player.payoff Player.residual
      rw [if_neg h]
      rw [Game.residual_payoff_odd G x hodd]
      ext y
      rfl
    · unfold Player.payoff Player.residual
      rw [if_neg h]
      rw [Game.residual_payoff_odd G x hodd]
      exact compl_compl (body.append x ⁻¹' G.payoff)
end Player
@[congr] lemma subtype_val_player_payoff {G' p'} (h : G = G') (hp : p = p') :
  Subtype.val '' (p.payoff G) = Subtype.val '' (p'.payoff G') := by congr!

/-- a PreStrategy is winning if all compatible plays are won -/
abbrev PreStrategy.IsWinning (s : PreStrategy G.tree p) := body s.subtree ⊆ p.payoff G
lemma PreStrategy.sub_winning {s t : PreStrategy G.tree p} (h : s ≤ t) (h' : t.IsWinning) :
  s.IsWinning := subset_trans (by gcongr) h'
lemma PreStrategy.IsWinning.residual {s : PreStrategy G.tree p} (h : s.IsWinning)
  (x : s.subtree) : (s.residual x).IsWinning (G := G.residual x) := by
  have hpay : (p.residual x.val).payoff (G.residual x.val) = (body.append x.val)⁻¹' p.payoff G := by
    by_cases hx : x.val.length % 2 = 0
    · cases p
      · simp [Player.payoff, Player.residual, Game.residual, hx]
      · simp [Player.payoff, Player.residual, Game.residual, hx]
        rfl
    · have hx1 : x.val.length % 2 = 1 := Nat.mod_two_ne_zero.mp hx
      cases p
      · simp only [Player.payoff_residual, Player.residual_residual, List.length_append,
          div_add_self, Player.residual_even, Player.payoff_zero]
      · simp [Player.payoff, Player.residual, Game.residual, hx1]
  rw [GaleStewartGame.PreStrategy.IsWinning, hpay]
  simpa [PreStrategy.residual, Game.residual, subAt_body, subAt_body_image] using
    Set.preimage_mono (f := fun a ↦ x.val ++ₛ a) h
lemma PreStrategy.IsWinning.choose (s : QuasiStrategy G.tree p) (h : s.1.IsWinning) :
  s.2.choose.pre.IsWinning :=
  GaleStewartGame.PreStrategy.sub_winning (s.1.choose_sub s.2) h

namespace Game
@[congr] lemma exists_isWinning (S T : Game A) (p q : Player) (hS : S = T) (hp : p = q) :
  (∃ s : Strategy S.tree p, s.pre.IsWinning) ↔ ∃ s : Strategy T.tree q, s.pre.IsWinning := by
  subst hS hp; rfl
/-- whether a winning strategy exists for player p -/
def ExistsWinning (G : Game A) p := ∃ S : Strategy G.tree p, S.pre.IsWinning
lemma existsWinning_iff_quasi :
  G.ExistsWinning p ↔ ∃ S : QuasiStrategy G.tree p, S.1.IsWinning :=
  ⟨fun ⟨S, h'⟩ ↦ ⟨S.quasi, h'⟩, fun ⟨_, h'⟩ ↦ ⟨_, h'.choose⟩⟩
namespace ExistsWinning
variable (hW : G.ExistsWinning p)
include hW in lemma pruned (hW' : G.ExistsWinning p.swap) : IsPruned G.tree := by
  intro x; by_cases hp : IsPosition x.val p <;>
    [obtain ⟨S, _⟩ := hW; obtain ⟨S, _⟩ := hW'] <;> exact ⟨S x (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))⟩
include hW in lemma not_both_winning (hNe : [] ∈ G.tree) : ¬ G.ExistsWinning p.swap := by
  intro hW'; have hP := hW.pruned hW'; rw [existsWinning_iff_quasi] at hW hW'
  obtain ⟨S, hS⟩ := hW; obtain ⟨S', hS'⟩ := hW'
  have h : body (S.1.subtree ⊓ S'.1.subtree) = ∅ := by
    cases p <;> simpa using Set.inter_subset_inter hS hS'
  let ⟨_, ha⟩ := ((S.restrict S'.1).subtree_isPruned
    (S'.subtree_isPruned hP)).body_ne_iff_ne.mpr
    ((S.restrict S'.1).1.subtree_ne.mpr (S'.1.subtree_ne.mpr hNe))
  exact h.subset (by simpa using ha)
end ExistsWinning
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def AllWinning (G : Game A) (p : Player) := p.payoff G = Set.univ
lemma AllWinning.residual (hW : G.AllWinning p) x :
  (G.residual x).AllWinning (p.residual x) := by
  cases p
  · simp only [AllWinning, Player.payoff_zero] at hW ⊢
    by_cases hx : x.length % 2 = 0
    · rw [Player.residual_even x Player.zero hx, Player.payoff_zero,
        Game.residual_payoff_even G x hx, hW]
      exact Set.preimage_univ
    · have hx1 : x.length % 2 = 1 := Nat.mod_two_ne_zero.mp hx
      rw [Player.residual_odd x Player.zero hx1, Player.swap_zero, Player.payoff_one,
        Game.residual_payoff_odd G x hx1, hW]
      exact compl_compl ((body.append x) ⁻¹' Set.univ)
  · simp only [AllWinning, Player.payoff_one] at hW ⊢
    by_cases hx : x.length % 2 = 0
    · rw [Player.residual_even x Player.one hx, Player.payoff_one,
        Game.residual_payoff_even G x hx]
      ext a
      constructor
      · intro _
        exact Set.mem_univ a
      · intro _ hmem
        have hcompl : body.append x a ∈ G.payoffᶜ := by
          rw [hW]
          exact Set.mem_univ _
        exact hcompl hmem
    · have hx1 : x.length % 2 = 1 := Nat.mod_two_ne_zero.mp hx
      rw [Player.residual_odd x Player.one hx1, Player.swap_one, Player.payoff_zero,
        Game.residual_payoff_odd G x hx1]
      ext a
      constructor
      · intro _
        exact Set.mem_univ a
      · intro _ hmem
        have hcompl : body.append x a ∈ G.payoffᶜ := by
          rw [hW]
          exact Set.mem_univ _
        exact hcompl hmem
/-- a game is determined if some player has a winning strategy -/
def IsDetermined (G : Game A) := ∃ p, G.ExistsWinning p
end Game

end GaleStewartGame

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Game.BuildStrategies. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Game.BuildStrategies

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame
open Stream'.Discrete Descriptive Tree Game PreStrategy

variable {A : Type*} {T : tree A}
namespace PreStrategy

section «tryAndElse»
variable {p : Player}
/-- try following PreStrategy `planA` if possible, else follow `planB` -/
noncomputable def tryAndElse (planA planB : PreStrategy T p) :
  PreStrategy T p := by
  classical
  exact fun x hp ↦
    if (planA x hp).Nonempty then planA x hp else planB x hp
variable {planA planB planB' : PreStrategy T p}
@[gcongr] lemma tryAndElse_mono (hB : planB ≤ planB') :
  tryAndElse planA planB ≤ tryAndElse planA planB' := by
  intro _ _; unfold tryAndElse; split_ifs
  · rfl
  · apply hB
lemma quasi_of_planB (h : planB.IsQuasi) :
  (planA.tryAndElse planB).IsQuasi := by
  dsimp [IsQuasi, tryAndElse]; intros; split_ifs
  · assumption
  · apply h
lemma planA_sub : planA ≤ planA.tryAndElse planB := by
  intro _ _ _ h'; dsimp [tryAndElse]; split_ifs with h
  · exact h'
  · cases h ⟨_, h'⟩
lemma eq_planA (hQ : ∀ (x : planA.subtree) (hp : IsPosition x.val p),
  ∃ a, a ∈ planA ⟨x.val, x.prop.1⟩ hp) :
  (planA.tryAndElse planB).subtree = planA.subtree := by
  apply le_antisymm _ (subtree_mono planA_sub)
  intro x hx; apply subtree_induction hx
  intro _ _ hx hp; unfold tryAndElse; split_ifs with h
  · exact id
  · cases h (hQ ⟨_, hx⟩ hp)
@[simp] lemma tryAndElse_residual (x : List A) :
  (tryAndElse planA planB).residual x = tryAndElse (planA.residual x) (planB.residual x) := by
  ext1 y hp; dsimp [tryAndElse, PreStrategy.residual]
  split_ifs with h h' h' <;> try rfl
  · obtain ⟨a, h⟩ := h; cases h' ⟨⟨a.1, by simpa using a.2⟩, h⟩
  · obtain ⟨a, h'⟩ := h'; cases h ⟨⟨a.1, by simpa using a.2⟩, h'⟩
end «tryAndElse»

section «void»
variable {p : Player}
instance (T : tree A) (p : Player) : OrderBot (PreStrategy T p) where
  bot _ _ := ∅
  bot_le S _ := by simp
@[simp] lemma eval_bot x hp : (⊥ : PreStrategy T p) x hp = ∅ := rfl
instance (T : tree A) (p : Player) : OrderTop (PreStrategy T p) where
  top _ _ := Set.univ
  le_top S _ := by simp
@[simp] lemma eval_top x hp : (⊤ : PreStrategy T p) x hp = Set.univ := rfl
lemma top_isQuasi (h : IsPruned T) : (⊤ : PreStrategy T p).IsQuasi := by
  intro x _; obtain ⟨xa⟩ := h x
  rw [eval_top, ← Set.nonempty_iff_univ_nonempty]; exact ⟨xa⟩
@[simp] lemma top_subtree : (⊤ : PreStrategy T p).subtree = T :=
  CompleteSublattice.ext fun x ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp⟩⟩
@[simp] lemma top_residual (x : List A) : (⊤ : PreStrategy T p).residual x = ⊤ := rfl

variable (A p) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def emptyStrategy : Strategy (A := A) ⊥ p := fun x _ ↦ x.prop.elim
@[simp] lemma emptyStrategy_subtree : (emptyStrategy A p).pre.subtree = ⊥ := by
  ext x
  simp [emptyStrategy, PreStrategy.subtree]
lemma existsWinning_empty : ExistsWinning (A := A) ⟨⊥, ∅⟩ p :=
  ⟨emptyStrategy A p, by simp [PreStrategy.IsWinning]⟩

lemma _root_.GaleStewartGame.Game.AllWinning.existsWinning
  {G : Game A} (h : G.AllWinning p) (hP : IsPruned G.tree) :
  G.ExistsWinning p := existsWinning_iff_quasi.mpr ⟨⟨⊤, top_isQuasi hP⟩,
  subset_trans (by simp) (Set.image_mono h.superset)⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev extQuasi (S : PreStrategy T p) (h : IsPruned T) : QuasiStrategy T p :=
  ⟨tryAndElse S ⊤, quasi_of_planB <| top_isQuasi h⟩
lemma eq_extQuasi (S : PreStrategy T p) (hT : IsPruned T)
  (h : ∀ (x : S.subtree) (hp : IsPosition x.val p), ∃ a, a ∈ S (S.subtreeIncl x) hp) :
  (S.extQuasi hT).1.subtree = S.subtree := eq_planA h
@[simp] lemma extQuasi_residual (S : PreStrategy T p) (h : IsPruned T) (x : List A) :
  (S.extQuasi h).residual x = (S.residual x).extQuasi (h.sub x) := by ext1; simp
end «void»

section «sew»
variable (f : ∀ a, [a] ∈ T → PreStrategy (subAt T [a]) Player.zero)
/-- sew a map from possible opponent moves to strategies in the resulting residual games to a
  strategy in the original game -/
def sew : PreStrategy T Player.one
  | ⟨[], _⟩, hp => by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
  | ⟨a :: x, hx⟩, hp => f a (singleton_mem T hx) ⟨x, hx⟩ (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
lemma sew_isQuasi (hf : ∀ a ha, (f a ha).IsQuasi) : (sew f).IsQuasi := by
  intro ⟨x, hx⟩ hp; rcases x
  · have hf₀ : (0 : ℕ) = 1 := hp
    omega
  · apply hf
lemma sew_subtree a x :
  a :: x ∈ (sew f).subtree ↔ ∃ h, x ∈ (f a h).subtree := ⟨
    fun ⟨ht, hs⟩ ↦ ⟨(singleton_mem T ht), ⟨ht, fun hpr hpo ↦
    hs (y := a :: _) (List.cons_prefix_cons.mpr ⟨rfl, hpr⟩) (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))⟩⟩,
    fun ⟨_, ht, hs⟩ ↦ ⟨ht, by
      intro y b hpr hpo
      rcases y with (_ | ⟨a', y⟩)
      · have hf₀ : (0 : ℕ) = 1 := hpo
        omega
      · obtain ⟨rfl, hpr'⟩ := List.cons_prefix_cons.mp hpr
        exact hs hpr' (by
          have hp₀ : (a' :: y).length % 2 = 1 := hpo
          change y.length % 2 = 0
          simp only [List.length_cons] at hp₀
          omega)⟩⟩
lemma sew_body (x : Stream' A) a :
  x.cons a ∈ body (PreStrategy.sew f).subtree ↔ ∃ h, x ∈ body (f a h).subtree := by
  constructor <;> intro h
  · use (h _ (by simp)).1; intro y hy
    specialize h ([a] ++ y) ((principalOpen_append _ _ _).mpr hy)
    rw [List.singleton_append, sew_subtree] at h; exact h.2
  · intro y hy; rcases y with (_ | ⟨a', y⟩)
    · conv => simp
      apply mem_of_append; exact (h.2 [] (by simp)).1
    · simp_rw [principalOpen_cons] at hy; obtain ⟨rfl, hy⟩ := hy
      rw [sew_subtree]; use h.1; exact h.2 _ hy
variable {G : Game A} (f : ∀ a, [a] ∈ G.tree → PreStrategy (G.residual [a]).tree Player.zero)
lemma sew_isWinning (h : ∀ a h, (f a h).IsWinning) :
  (PreStrategy.sew f).IsWinning := by
  intro a h'; rw [← Stream'.cons_head_tail a, sew_body] at h'
  obtain ⟨ha, htail⟩ := h'
  have hwin := h (a.get 0) ha htail
  simpa [Player.payoff, Game.residual, body.append, Stream'.cons_head_tail, subAt_body] using hwin
lemma sew_residual (S : PreStrategy T Player.one) : sew (fun a _ ↦ S.residual [a]) = S := by
  ext x hp; rcases x with (_ | ⟨x, a⟩)
  · have hf₀ : (0 : ℕ) = 1 := hp
    omega
  · rfl
end «sew»

section «firstMove»
variable (a : A) (h : [a] ∈ T) (s : PreStrategy (subAt T [a]) Player.one)
/-- in the first move, play `a`, then follow `s` -/
noncomputable def firstMove : PreStrategy T Player.zero := by
  classical
  exact fun
    | ⟨[], _⟩, _ => {⟨a, h⟩}
    | ⟨b :: x, hx⟩, hp =>
      if heq : a = b then by
        subst heq
        exact s ⟨x, hx⟩ (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
      else ∅
@[simp] lemma firstMove_subtree a' x :
  a' :: x ∈ (s.firstMove a h).subtree ↔ a = a' ∧ x ∈ s.subtree := by
  constructor
  · intro ⟨hf, hs⟩; have heq : a = a' := by
      specialize hs (y := []) (List.prefix_iff_eq_take.mpr rfl) (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
      simp_rw [PreStrategy.firstMove] at hs
      exact congrArg Subtype.val hs |>.symm
    subst heq; use rfl, hf; intro y b hpr hpo
    simpa [PreStrategy.firstMove] using hs (y := a :: y) (by simpa) (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
  · rintro ⟨rfl, hf, hs⟩; use hf; intro y b hpr hpo
    rcases y with (_ | ⟨a', y⟩)
    · simp [List.cons_prefix_cons] at hpr; simp [hpr, PreStrategy.firstMove]
    · obtain ⟨rfl, hpr2⟩ := List.cons_prefix_cons.mp hpr
      simpa [PreStrategy.firstMove] using hs hpr2 (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
@[simp] lemma firstMove_body a' (x : Stream' A) :
  x.cons a' ∈ body (s.firstMove a h).subtree ↔ a = a' ∧ x ∈ body s.subtree := by
  constructor
  · intro h; have heq : a = a' := by
      specialize h [a'] (by simp); rw [firstMove_subtree] at h; exact h.1
    subst heq; use rfl
    intro y hy; specialize h ([a] ++ y) ((principalOpen_append _ _ _).mpr hy)
    rw [List.singleton_append, firstMove_subtree] at h; exact h.2
  · rintro ⟨rfl, h⟩ y hy; rcases y with (_ | ⟨a', y⟩)
    · conv => simp
      exact mem_of_append (h [] (by simp)).1
    · simp_rw [principalOpen_cons] at hy; obtain ⟨rfl, hy⟩ := hy
      rw [firstMove_subtree]; exact ⟨rfl, h _ hy⟩
variable {G : Game A} (h : [a] ∈ G.tree) (s : PreStrategy (G.residual [a]).tree Player.one)
@[simp] lemma firstMove_isWinning :
  (s.firstMove a h).IsWinning ↔ s.IsWinning := by
  constructor
  · intro hw b hb
    have hb' : Stream'.cons a b ∈ body (s.firstMove a h).subtree :=
      (firstMove_body a h s a b).mpr ⟨rfl, hb⟩
    have hw' := hw hb'
    simpa [Player.payoff, Game.residual, body.append] using hw'
  · intro hw b hb
    rw [← Stream'.cons_head_tail b, firstMove_body] at hb
    obtain ⟨rfl, hb⟩ := hb
    have hw' := hw hb
    simpa [Player.payoff, Game.residual, body.append] using hw'
lemma firstMove_extQuasi_tree (hs : s.IsQuasi) (hT : IsPruned G.tree) :
  ((s.firstMove a h).extQuasi hT).1.subtree = (s.firstMove a h).subtree := by
  apply eq_extQuasi; intro ⟨x, hx⟩ hp
  rcases x with (_ | ⟨b, x⟩)
  · use ⟨a, h⟩
    rfl
  · conv at hx => simp
    obtain ⟨rfl, hx'⟩ := hx
    obtain ⟨b, hbs⟩ := hs ⟨_, hx'.1⟩ (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
    exact ⟨b, by
      convert hbs using 1 <;>
        first
          | rfl
          | (simp only [firstMove, subtreeIncl, dif_pos]; rfl)⟩
@[simp] lemma firstMove_extQuasi_isWinning (hT : IsPruned G.tree) (hs : s.IsQuasi) :
  ((s.firstMove a h).extQuasi hT).1.IsWinning ↔ s.IsWinning := by
  unfold IsWinning; rw [firstMove_extQuasi_tree a h s hs]; apply firstMove_isWinning a h s
end «firstMove»

section «PreserveProp»
variable {p : Player}
variable (P : ∀ x : T, IsPosition x.val p.swap → Prop)
/-- play such that the proposition `P x` holds in every position `x` resulting from your move -/
def preserveProp : PreStrategy T p := fun x hp ↦ {a | P a.valT' (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))}
lemma preserveProp_eq_extQuasi (h : ∀ x hp, P x hp → ∀ a : ExtensionsAt x,
  (preserveProp P a.valT' (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).Nonempty) (hT : IsPruned T)
  (hst0 : (hp : p = Player.zero) → ∃ a ha, P ⟨[a], ha⟩ (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
  (hst1 : (hp : p = Player.one) → (hn : [] ∈ T) →
    P ⟨[], hn⟩ (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))) :
  ((preserveProp P).extQuasi hT).1.subtree = (preserveProp P).subtree := by
  apply PreStrategy.eq_extQuasi; intro ⟨x, hx⟩ hp
  rcases x.eq_nil_or_concat' with rfl | ⟨x, a, rfl⟩
  · obtain ⟨a, aT, ha⟩ := hst0 (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))); exact ⟨⟨a, aT⟩, ha⟩
  · rcases x.eq_nil_or_concat' with rfl | ⟨x, b, rfl⟩
    · exact h _ _ (hst1 (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) (mem_of_append hx).1) ⟨_, hx.1⟩
    · exact h ⟨x ++ [b], mem_of_append hx.1⟩ (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
        (((preserveProp P).subtree_compatible_iff ⟨x, mem_of_append (mem_of_append hx)⟩
        (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).mp (mem_of_append hx)).2 ⟨a, hx.1⟩
end «PreserveProp»
end PreStrategy

variable {G G' : Game A} {p p' : Player}
namespace Game
/-- a position is winning if there is a winning strategy in the residual game -/
def WinningPosition (G : Game A) (x : List A) (p : Player := Player.zero) :=
  (G.residual x).ExistsWinning p
@[simp] lemma winningPosition_residual x y :
  (G.residual x).WinningPosition y p ↔ G.WinningPosition (x ++ y) p := by
  simp [WinningPosition]
/-- a position is won if it cannot be lost by playing however -/
def WonPosition (G : Game A) (x : List A) (p : Player := Player.zero) :=
  (G.residual x).AllWinning p
@[simp] lemma wonPosition_residual x y :
 (G.residual x).WonPosition y p ↔ G.WonPosition (x ++ y) p := by
  simp [WonPosition]
lemma WonPosition.extend {x} y (hW : WonPosition G x p) :
  WonPosition G (x ++ y) (p.residual y) := by
  rw [WonPosition, ← Game.residual_append]
  exact Game.AllWinning.residual hW y
lemma wonPosition_iff_disjoint' {x} :
  G.WonPosition x p ↔ Set.range (body.append x) ∩ (p.swap.residual x).payoff G = ∅ := by
  rw [WonPosition, AllWinning]
  simp only [Set.eq_univ_iff_forall, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff,
    Set.mem_range]
  constructor
  · intro h z hz
    rcases hz with ⟨⟨a, rfl⟩, hpay⟩
    rw [Player.payoff_swap_residual] at hpay
    have hpre := h a
    rw [Player.payoff_residual] at hpre
    exact hpay hpre
  · intro h a
    by_contra hpay
    have hpay' : body.append x a ∉ (Player.residual x p).payoff G := by
      intro hp
      apply hpay
      rw [Player.payoff_residual]
      exact hp
    exact h (body.append x a) ⟨⟨a, rfl⟩, by
      rw [Player.payoff_swap_residual]
      exact hpay'⟩
lemma wonPosition_iff_disjoint {x} :
  G.WonPosition x p ↔ principalOpen x ∩ (p.swap.residual x).payoff G = ∅ := by
  simpa [← Set.image_val_inj, Set.inter_assoc, ← Set.inter_diff_assoc] using
    wonPosition_iff_disjoint'

/-- the defensive PreStrategy never moves into a winning position of the opponent -/
def defensivePre (G : Game A) (p : Player) : PreStrategy G.tree p :=
  preserveProp (fun x _ ↦ ¬ WinningPosition G x.val)
@[simp] lemma defensivePre_residual {x} :
  (defensivePre G p).residual x = defensivePre (G.residual x) (p.residual x) := by
  ext y hp a
  simp [PreStrategy.residual, defensivePre, preserveProp, ExtensionsAt.valT'_coe,
    ExtensionsAt.val', List.append_assoc, Set.mem_setOf_eq, winningPosition_residual]
@[congr] lemma defensivePre_subtree {hG : G = G'} {hp : p = p'} :
  (defensivePre G p).subtree = (defensivePre G' p').subtree := by congr!
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def defensiveQuasi (G : Game A) (p : Player) := (defensivePre G p).extQuasi
@[congr] lemma defensiveQuasi_subtree {hG : G = G'} {hp : p = p'} h :
  (defensiveQuasi G p h).1.subtree = (defensiveQuasi G' p' (hG ▸ h)).1.subtree := by
  subst hG hp; rfl
end Game
namespace PreStrategy

lemma subtree_induction_body {f g : PreStrategy T p} {x} (h : x ∈ body f.subtree)
  (h' : ∀ n, x.take n ∈ g.subtree → ∀ hp,
    ⟨x.get n, by apply subtree_sub; apply h; simp⟩ ∈
      f (f.subtreeIncl (body.take n ⟨x, h⟩)) hp →
    ⟨x.get n, by apply subtree_sub; apply h; simp⟩ ∈
      g (f.subtreeIncl (body.take n ⟨x, h⟩)) hp) : x ∈ body g.subtree := by
  apply mem_body_of_take 0; intro n _; apply f.subtree_induction (by apply h; simp)
  intro m hm hx hp; simp at hm
  have hnode : take m (f.subtreeIncl ⟨Stream'.take n x, by apply h; simp⟩) =
      f.subtreeIncl (body.take m ⟨x, h⟩) := by
    ext
    simp [hm.le]
  intro ha
  let hp' : IsPosition (f.subtreeIncl (body.take m ⟨x, h⟩)).val p := by
    simpa [← hnode] using hp
  have ha' : ⟨x.get m, by apply subtree_sub; apply h; simp⟩ ∈
      f (f.subtreeIncl (body.take m ⟨x, h⟩)) hp' :=
    (PreStrategy.eval_mem_congr f hnode hp hp' (by simp)).mp ha
  have hb' := h' m (by simpa [hm.le] using hx) hp' ha'
  exact (PreStrategy.eval_mem_congr g hnode hp hp' (by simp)).mpr hb'

section «followUntilWon»
variable (S : PreStrategy G.tree p)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
noncomputable def followUntilWon : PreStrategy G.tree p := by
  classical
  exact fun x hp ↦
    if G.WonPosition x.val (p.residual x.val) then Set.univ else S x hp
lemma le_followUntilWon : S ≤ S.followUntilWon := by
  intro; unfold followUntilWon; split_ifs <;> simp
lemma followUntilWon_body : body S.followUntilWon.subtree ≤ body S.subtree ∪ p.payoff G := by
  intro x hx; by_cases h' : ∃ n, G.WonPosition (x.take n) (p.residual (x.take n))
  · right; have hx' := body_mono S.followUntilWon.subtree_sub hx; conv => simp [hx']
    let ⟨n, h'⟩ := h'
    conv at h' => simp [WonPosition, AllWinning]
    have hmem := Set.range_subset_iff.mp h' (body.drop n ⟨x, hx'⟩)
    simpa [body.append] using hmem
  · left; apply subtree_induction_body hx
    intros _ _ _; unfold followUntilWon; split_ifs
    · tauto
    · exact id
@[simp] lemma followUntilWon_isWinning : S.followUntilWon.IsWinning ↔ S.IsWinning :=
  ⟨sub_winning S.le_followUntilWon, fun h ↦ subset_trans S.followUntilWon_body (by simpa)⟩
end «followUntilWon»

end GaleStewartGame.PreStrategy

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Game.GaleStewart. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Game.GaleStewart

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame
open Stream'.Discrete Descriptive Tree PreStrategy

/-!
#Closed determinacy

This file proves the Gale-Stewart lemma on the determinacy of closed games. More precisely, the
defensive strategy is winning for closed games.
-/

variable {A : Type*} {T : tree A} {G G' : Game A} {p p' : Player}

lemma PreStrategy.cast_quasi {T T' : tree A} {p p' : Player} (hT : T = T') (hP : p = p')
  (S : PreStrategy T p) :
  (cast (by rw [hT, hP]) S : PreStrategy T' p').IsQuasi ↔ S.IsQuasi := by subst hT hP; rfl
lemma PreStrategy.cast_winning {G G' : Game A} (h : G = G') (S : PreStrategy G.tree p) :
  (cast (by rw [h]) S : PreStrategy G'.tree p).IsWinning
  ↔ S.IsWinning := by subst h; rfl
namespace Game
lemma defensive_equals_pre {G : Game A} {p : Player} (hP : IsPruned G.tree)
  (h : ¬ G.ExistsWinning p.swap) :
  (defensiveQuasi G p hP).1.subtree = (defensivePre G p).subtree := by
  refine preserveProp_eq_extQuasi _ ?_ hP ?_ ?_
  · intro x hp nw a; simp_rw [preserveProp, WinningPosition]
    by_contra hc; conv at hc => simp [Set.Nonempty]
    apply nw; rw [WinningPosition, existsWinning_iff_quasi]
    let f (b : A) (h : [b] ∈ ((G.residual x).residual [a.val]).tree) :
      PreStrategy (((G.residual x).residual [a.val]).residual [b]).tree Player.zero :=
      cast (by simp [ExtensionsAt.val']) (hc ⟨b, by simpa [ExtensionsAt.val']⟩).choose.pre
    let S := (sew f).firstMove _ (by exact a.prop)
    use S.extQuasi (hP.sub _); rw [firstMove_extQuasi_isWinning]
    · apply sew_isWinning; intro b h
      rw [cast_winning (G := G.residual _) (by simp [ExtensionsAt.val'])]
      exact (hc ⟨b, by simpa [ExtensionsAt.val']⟩).choose_spec
    · apply sew_isQuasi; intros
      exact (PreStrategy.cast_quasi (by simp [ExtensionsAt.val']) rfl _).mpr (Strategy.isQuasi _)
  · rintro rfl; by_contra hc; conv at hc => simp
    apply h; rw [existsWinning_iff_quasi]
    let f (a : A) (h : [a] ∈ G.tree) := (existsWinning_iff_quasi.mp (hc a h)).choose
    use ⟨sew (fun a h ↦ (f a h).1), sew_isQuasi _ (fun a h ↦ (f a h).2)⟩
    apply sew_isWinning (f := fun a h ↦ (f a h).1); intro a ha
    exact (existsWinning_iff_quasi.mp (hc a ha)).choose_spec
  · rintro rfl _; simpa [WinningPosition, ExistsWinning] using h

lemma isClosed_image_payoff {G : Game A} :
  IsClosed G.payoff ↔ IsClosed (Subtype.val '' G.payoff) :=
  (Topology.IsClosedEmbedding.subtypeVal (body_isClosed G.tree)).isClosed_iff_image_isClosed
lemma defensive_winning_isClosed (hC : IsClosed G.payoff) (hP : IsPruned G.tree) :
  (defensivePre G Player.zero).IsWinning := by
  intro a ha; rw [Player.payoff_zero,
    ← (isClosed_image_payoff.mp hC).closure_eq,
    mem_closure_iff_nhds_basis (hasBasis_principalOpen a)]
  intro x h; by_contra hfa; simp_rw [not_exists, not_and'] at hfa
  specialize ha (a.take (2 * (x.length / 2)) ++ [a.get (2 * (x.length / 2))]) (by simp)
  apply (defensivePre G Player.zero).subtree_compatible ⟨_, mem_of_append ha⟩
    (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) ha
  apply AllWinning.existsWinning _ (hP.sub _); apply wonPosition_iff_disjoint.mpr
  rw [← Set.subset_empty_iff]; intro a' ⟨h1, h2⟩; apply hfa a'
  · conv at h1 => simp [ExtensionsAt.val']
    apply principalOpen_mono _ h1
    rw [(principalOpen_iff_restrict _ _).mp h]; simp; omega
  · rw [Player.residual_odd _ _ (by simp)] at h2; simpa using h2

lemma defensive_winning_isOpen (hC : IsOpen G.payoff) (hP : IsPruned G.tree) :
  (defensivePre G Player.one).IsWinning := by
  rw [← sew_residual (defensivePre G Player.one)]; apply sew_isWinning
  simp only [defensivePre_residual]; intro a _; apply defensive_winning_isClosed
  · exact isClosed_compl_iff.mpr (hC.preimage (body.append_con [a]))
  · exact hP.sub _
lemma gale_stewart_precise (h : IsClosed G.payoff) (hP : IsPruned G.tree)
  (h' : ¬ G.ExistsWinning Player.one) : (defensiveQuasi G Player.zero hP).1.IsWinning := by
  dsimp [IsWinning]; rw [defensive_equals_pre hP h' (p := Player.zero)]
  exact defensive_winning_isClosed h hP
lemma gale_stewart (h : IsClosed G.payoff) (hP : IsPruned G.tree) : G.IsDetermined := by
  classical
  exact
    if h' : _ then ⟨Player.one, h'⟩
    else ⟨Player.zero, existsWinning_iff_quasi.mpr ⟨_, gale_stewart_precise h hP h'⟩⟩
lemma gale_stewart_precise' (h : IsOpen G.payoff) (hP : IsPruned G.tree)
  (h' : ¬ ∃ S : Strategy G.tree Player.zero, S.pre.IsWinning) :
  (defensiveQuasi G Player.one hP).1.IsWinning := by
  dsimp [IsWinning]; rw [defensive_equals_pre hP h' (p := Player.one)]
  exact defensive_winning_isOpen h hP

end GaleStewartGame.Game

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Basic.MiscCat. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Basic.MiscCat

Auxiliary declarations for the Borel determinacy formalization.
-/


open CategoryTheory

universe u u1 v1 w
variable {α C D : Type*} [Category C] [Category D]

@[congr] lemma inv_congr {X Y : C} (f g : X ⟶ Y) [IsIso f] (h : f = g) :
  inv f = inv g (I := by subst h; infer_instance) := by simp [h]

lemma hom_inv_id_apply {FC : C → C → Type*} {CC : C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] {c d : C}
  (f : c ≅ d) (x : ToType d) : f.hom (f.inv x) = x := by
  rw [← CategoryTheory.comp_apply]; simp
lemma inv_hom_id_apply {FC : C → C → Type*} {CC : C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] {c d : C}
  (f : c ≅ d) (x : ToType c) : f.inv (f.hom x) = x := by
  rw [← CategoryTheory.comp_apply]; simp
lemma cancel_inv_left {FC : C → C → Type*} {CC : C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] {c d : C}
  (f : c ⟶ d) [IsIso f] (x : ToType c) : inv f (f x) = x := by
  rw [← CategoryTheory.comp_apply]; simp
lemma cancel_inv_right {FC : C → C → Type*} {CC : C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] {c d : C}
  (f : c ⟶ d) [IsIso f] (x : ToType d) : f (inv f x) = x := by
  rw [← CategoryTheory.comp_apply]; simp
lemma naturality_apply {FD : D → D → Type*} {CD : D → Type w}
  [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory D FD]
  {F G : C ⥤ D} (α : F ⟶ G) {c d : C} (f : c ⟶ d) (x : ToType (F.obj c)) :
  α.app d (F.map f x) = G.map f (α.app c x) := by
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, α.naturality]
lemma cancel_inv_left_types {c d : Type u}
  (f : c ⟶ d) [IsIso f] (x : c) : inv f (f x) = x := by
  apply cancel_inv_left (C := Type u)
lemma cancel_inv_right_types {c d : Type u}
  (f : c ⟶ d) [IsIso f] (x : d) : f (inv f x) = x := by
  apply cancel_inv_right (C := Type u)
lemma naturality_apply_types {F G : C ⥤ Type u} (α : F ⟶ G)
  {c d : C} (f : c ⟶ d) (x : F.obj c) :
  α.app d (F.map f x) = G.map f (α.app c x) := by
  apply naturality_apply (D := Type u)

@[simp] lemma cat_preimage_id {c : Type u} (x : Set c) :
  (𝟙 c)⁻¹' x = x := Set.preimage_id
@[simp] lemma cat_preimage_comp {c d e : Type u} (f : c ⟶ d) (g : d ⟶ e) (x : Set e) :
  (f ≫ g)⁻¹' x = f⁻¹' (g⁻¹' x) := Set.preimage_comp

@[simp] lemma cancel_inv_left'' {c d : Type u}
  (f : c ⟶ d) [IsIso f] : inv f ∘ f = id := by ext x; simp
@[simp] lemma cancel_inv_right'' {c d : Type u}
  (f : c ⟶ d) [IsIso f] : f ∘ inv f = id := by ext x; simp
lemma iso_cancel_comp {a b c : Type u} (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) (x : b)
  [IsIso f] [IsIso h] (hc : f ≫ g = h) : inv h (g x) = inv f x := by
  have := IsIso.of_isIso_fac_left hc
  subst hc; simp

instance : Mono (TypeCat.ofHom (Option.some : α → Option α)) :=
  (mono_iff_injective _).mpr (Option.some_injective α)
instance {J} [Category J] {F} :
    Nonempty (Limits.IsColimit (Limits.Types.colimitCocone (J := J) F)) :=
  ⟨Limits.Types.colimitCoconeIsColimit F⟩

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def coproductColimitCocone {J : Type u1} (F : Discrete J ⥤ Type _) :
    Limits.ColimitCocone F where
  cocone :=
    { pt := Σj, F.obj j
      ι := Discrete.natTrans (fun j => TypeCat.ofHom fun x => ⟨j, x⟩)}
  isColimit :=
    { desc := fun s => TypeCat.ofHom fun x => s.ι.app x.1 x.2
      uniq := fun s m w => by
        ext ⟨j, x⟩
        exact ConcreteCategory.congr_hom (w j) x }
lemma isCoprod_type_iff {J : Type u1} {F : Discrete J ⥤ Type (max u1 v1)} (t : Limits.Cocone F) :
    Nonempty (Limits.IsColimit t)
    ↔ (∀ i, Mono (t.ι.app i)) ∧ Set.univ.PairwiseDisjoint (fun i ↦ Set.range (t.ι.app i))
    ∧ ∀ y, ∃ i x, t.ι.app i x = y := by
  classical
  constructor
  · intro ⟨h⟩; constructor
    · intro i
      let s : Limits.Cocone F := {
        pt := Option (F.obj i)
        ι := Discrete.natTrans (fun j ↦
          if h : i = j then by
            subst h
            exact TypeCat.ofHom Option.some
          else TypeCat.ofHom fun _ ↦ Option.none)
      }
      suffices Mono (t.ι.app i ≫ h.desc s) by apply mono_of_mono (t.ι.app i) (h.desc s)
      rw [h.fac s i]
      conv => simp [s]
      exact (mono_iff_injective _).mpr (Option.some_injective _)
    · constructor
      · apply (pairwiseDisjoint_iff _).mpr; intros i x j y he
        let s : Limits.Cocone F := {
          pt := Option (F.obj i ⊕ F.obj j)
          ι := Discrete.natTrans (fun k ↦
            if h : i = k then by
              subst h
              exact TypeCat.ofHom (Option.some ∘ Sum.inl)
            else if h : j = k then by
              subst h
              exact TypeCat.ofHom (Option.some ∘ Sum.inr)
            else TypeCat.ofHom fun _ ↦ Option.none)
        }
        replace he : (t.ι.app i ≫ h.desc s) x = (t.ι.app j ≫ h.desc s) y := congr_arg (h.desc s) he
        rw [h.fac, h.fac] at he
        by_contra h
        simp only [Discrete.natTrans_app, ↓reduceDIte, h, s] at he
        exact Sum.inl_ne_inr (Option.some_injective _ he)
      exact Limits.Types.jointly_surjective F h
  · rintro ⟨h1, h2, h3⟩
    let s := coproductColimitCocone F
    have := Nonempty.intro s.2
    suffices s.1 ≅ t by exact (Limits.IsColimit.equivIsoColimit this.symm).nonempty
    let f : s.1.pt ⟶ t.pt := TypeCat.ofHom fun ⟨i, x⟩ ↦ t.ι.app i x
    have : IsIso f := by
      rw [isIso_iff_bijective]; constructor
      · intro ⟨i, x⟩ ⟨j, y⟩ h; have he := ((pairwiseDisjoint_iff _).mp h2) h
        subst he; suffices x = y by simp [this]
        simp only [TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, f] at h
        exact (mono_iff_injective _).mp (h1 i) h
      · intro y
        obtain ⟨i, x, h⟩ := h3 y
        use ⟨i, x⟩
        exact h
    refine Limits.Cocone.ext (asIso f) ?_
    intro j
    ext x
    rfl
lemma colim_isIso --exists?
  {F G : C ⥤ D} {s : Limits.Cocone F} {t : Limits.Cocone G}
  (hs : Limits.IsColimit s) (ht : Limits.IsColimit t) (f : F ≅ G) : IsIso (hs.map t f.hom) := by
  change IsIso (Limits.IsColimit.coconePointsIsoOfNatIso hs ht f).hom
  infer_instance
lemma coprod_type_isIso_iff {J : Type u1} {F G : Discrete J ⥤ Type (max u1 v1)}
  {s : Limits.Cocone F} {t : Limits.Cocone G} (hs : Limits.IsColimit s) (ht : Limits.IsColimit t)
  (f : ∀ j, F.obj ⟨j⟩ ⟶ G.obj ⟨j⟩) :
    IsIso (hs.map t (Discrete.natTrans (fun ⟨j⟩ ↦ f j))) ↔ ∀ j, IsIso (f j) := by
  let df := Discrete.natTrans (fun ⟨j⟩ ↦ f j)
  let ⟨h1, _, h3⟩ := (isCoprod_type_iff s).mp (Nonempty.intro hs)
  let ⟨_, h2, _⟩ := (isCoprod_type_iff t).mp (Nonempty.intro ht)
  constructor <;> intro hi; swap
  · have : ∀ j, IsIso (df.app j) := fun ⟨j⟩ ↦ hi j
    have := NatIso.isIso_of_isIso_app df
    exact colim_isIso hs ht (asIso df)
  · intro j
    apply (isIso_iff_bijective (f j)).mpr
    constructor
    · suffices Mono (f j) by exact injective_of_mono (f j)
      haveI : Mono (s.ι.app ⟨j⟩) := h1 ⟨j⟩
      haveI : IsIso (hs.map t df) := by simpa [df] using hi
      have hMap : Mono (hs.map t df) := by infer_instance
      have h : Mono (s.ι.app ⟨j⟩ ≫ hs.map t df) :=
        mono_comp' (h1 ⟨j⟩) hMap
      have hEq : s.ι.app ⟨j⟩ ≫ hs.map t df = f j ≫ t.ι.app ⟨j⟩ := by
        exact hs.ι_map t df ⟨j⟩
      haveI : Mono (f j ≫ t.ι.app ⟨j⟩) := by
        rw [← hEq]
        exact h
      exact mono_of_mono _ (t.ι.app ⟨j⟩)
    · intro y
      obtain ⟨i, x, h⟩ := h3 (inv (hs.map t df) (t.ι.app ⟨j⟩ y))
      have h' : (t.ι.app i) (df.app i x) = (t.ι.app ⟨j⟩) y := by
        have hmap : (s.ι.app i ≫ hs.map t df) x =
            (inv (hs.map t df) ≫ hs.map t df) (t.ι.app ⟨j⟩ y) :=
          congr_arg (hs.map t df) h
        rw [hs.ι_map] at hmap
        simp only [Discrete.natTrans_app, IsIso.inv_hom_id, id_apply, df] at hmap
        exact hmap
      have heq : i = ⟨j⟩ := (pairwiseDisjoint_iff _).mp h2 h'
      subst i
      exact ⟨x, injective_of_mono (t.ι.app ⟨j⟩) h'⟩

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Tree.LenTreeHom. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Tree.LenTreeHom

Auxiliary declarations for the Borel determinacy formalization.
-/


open CategoryTheory

namespace Descriptive.Tree
noncomputable section «Section1»

/-- The objects of the category of trees -/
def Trees := Σ A, tree A
instance : CoeSort Trees (Type _) where
  coe S := S.2
variable {S T U : Trees}
/-- The morphisms in the category of trees, length-preserving order-preserving maps -/
@[ext] structure LenHom (S T : Trees) extends OrderHom S.2 T.2 where
  h_length : ∀ x : S.2, (toFun x).val.length = x.val.length

/-- The category of trees has as objects trees in some set of nodes and as morphisms
  length-preserving order-preserving maps. It is a topos (although this fact is not
  proved here). Namely, the map to Presheaves on ℕ such that evaluation becomes resEq
  and the transition maps are given by `List.take` induces an equivalence -/
instance : Category Trees where
  Hom := LenHom
  id S := ⟨OrderHom.id, fun _ ↦ rfl⟩
  comp f g := ⟨g.toOrderHom.comp f.toOrderHom, fun h ↦ by erw [g.h_length, f.h_length]⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def forgetPO : Trees ⥤ PartOrd where
  obj T := { carrier := T.2 }
  map f := PartOrd.ofHom f.toOrderHom
instance : forgetPO.Faithful where
  map_injective {_ _} _ _ h := LenHom.ext (congr_arg (OrderHom.toFun ∘ PartOrd.Hom.hom) h)
instance : FunLike (S ⟶ T) S T where
  coe f := f.toFun
  coe_injective' f g h := by
    apply LenHom.ext
    exact h
instance : OrderHomClass (S ⟶ T) S.2 T.2 where
  map_rel f _ _ h := f.toOrderHom.monotone' h
instance : ConcreteCategory Trees (fun S T ↦ S ⟶ T) (CC := fun S ↦ S.2) where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

@[simp] lemma rem_lenHom : LenHom S T = (S ⟶ T) := rfl
@[ext] lemma tree_ext {x y : S} (h : x.val = y.val) : x = y := Subtype.ext h
instance instPartialOrderTreeElement : PartialOrder S := inferInstance
@[simp] lemma le_def_trees (x y : T) : x ≤ y ↔ x.val <+: y.val := Iff.rfl
@[simp] lemma rem_toOrderHom (f : S ⟶ T) :
  DFunLike.coe (F := S →o T) f.toOrderHom = f := rfl
lemma rem_toFun (f : S ⟶ T) (x : S) : f.toFun x = f x := by
  change f.toFun x = f.toFun x
  rfl
@[simp] lemma forget_map (f : S ⟶ T) : (forget Trees).map f = TypeCat.ofHom f := rfl

namespace LenHom
lemma id_toFun (S : Trees) : (𝟙 S : S ⟶ S).toFun = _root_.id := rfl
lemma comp_toFun (f : S ⟶ T) (g : T ⟶ U) :
  (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl
instance {S T : Trees} (f : S ⟶ T) [IsIso f] : IsIso (TypeCat.ofHom f.toFun) := by
  simpa [forget_map] using inferInstanceAs (IsIso ((forget Trees).map f))
lemma inv_toFun {S T : Trees} (f : S ⟶ T) [IsIso f] :
  (inv f).toFun = inv (TypeCat.ofHom f.toFun) := by
  have h := congrArg TypeCat.Fun.toFun <|
    congrArg TypeCat.Hom.hom (IsIso.Iso.inv_hom ((forget Trees).mapIso (asIso f))).symm
  exact h

@[simp, mfld_simps] lemma h_length_simp (f : S ⟶ T) (x : S) :
  (f x).val.length (α := no_index _) = x.val.length (α := no_index _) := f.h_length x
lemma h_length_inv (f : S ⟶ T) [IsIso (TypeCat.ofHom f.toFun)] (x : T) :
  (inv (TypeCat.ofHom f.toFun) x).val.length = x.val.length := by
  have hlen :
      ((TypeCat.ofHom f.toFun) (inv (TypeCat.ofHom f.toFun) x)).val.length =
        (inv (TypeCat.ofHom f.toFun) x).val.length := by
    exact h_length_simp f (inv (TypeCat.ofHom f.toFun) x)
  have hcancel :
      ((TypeCat.ofHom f.toFun) (inv (TypeCat.ofHom f.toFun) x)).val.length = x.val.length :=
    congrArg (fun y : T ↦ y.val.length) (cancel_inv_right_types (TypeCat.ofHom f.toFun) x)
  exact hlen.symm.trans hcancel
@[simp] lemma map_nil (f : S ⟶ T) (h : [] ∈ S.2) : (f ⟨[], h⟩).val = [] := by
  apply List.eq_nil_of_length_eq_zero; simp
lemma map_ne_nil (f : S ⟶ T) {x : S} (h : x.val ≠ []) : (f x).val ≠ [] := by
  intro h'; apply_fun List.length at h'
  exact h <| List.length_eq_zero_iff.mp <| by simpa using h'

lemma mk_eval (S T : Trees) (f : S → T) hf1 hf2 (x : S) :
  DFunLike.coe (F := S ⟶ T) (no_index ⟨⟨f, hf1⟩, hf2⟩) x = f x := rfl
end LenHom

lemma take_apply (f : S ⟶ T) (n : ℕ) (x : S) :
  f (take n x) = take n (f x) := by
  ext1; apply List.IsPrefix.eq_of_length
  · simpa [List.prefix_take_iff] using f.monotone' (List.take_prefix n x.val)
  · simp only [LenHom.h_length_simp, take_coe, List.length_take]
lemma take_apply_val (f : S ⟶ T) (n : ℕ) (x : S) :
  (f (take n x)).val = (f x).val.take n :=
  congr_arg Subtype.val (take_apply f n x)
lemma prefix_iff (f : S ⟶ T) x y (hf : Function.Injective f) :
  f x ≤ f y ↔ x ≤ y := by
  constructor <;> intro h
  · conv at h => simp [List.prefix_iff_eq_take, ← take_apply_val, Subtype.val_inj]
    exact List.prefix_iff_eq_take.mpr <| congr_arg Subtype.val (hf h)
  · exact f.monotone' h

instance : (forget Trees).ReflectsIsomorphisms where
  reflects := by
    intro S T f _
    constructor
    have hIso : IsIso (TypeCat.ofHom f.toFun) := by
      simpa [forget_map] using inferInstanceAs (IsIso ((forget Trees).map f))
    haveI := hIso
    have hinj : Function.Injective f := by
      intro x y h
      exact ((isIso_iff_bijective (TypeCat.ofHom f.toFun)).mp inferInstance).1 h
    let g : T ⟶ S := {
      toFun := inv (TypeCat.ofHom f.toFun)
      monotone' := by
        intro x y h
        apply (prefix_iff f _ _ hinj).mp
        have hx : f (inv (TypeCat.ofHom f.toFun) x) = x :=
          cancel_inv_right_types (TypeCat.ofHom f.toFun) x
        have hy : f (inv (TypeCat.ofHom f.toFun) y) = y :=
          cancel_inv_right_types (TypeCat.ofHom f.toFun) y
        simpa [hx, hy] using h
      h_length := LenHom.h_length_inv _
    }
    use g
    constructor
    · apply LenHom.ext
      funext x
      exact cancel_inv_left_types (TypeCat.ofHom f.toFun) x
    · apply LenHom.ext
      funext x
      exact cancel_inv_right_types (TypeCat.ofHom f.toFun) x

end «Section1»

end Descriptive.Tree

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Tree.RestrictTree. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Tree.RestrictTree

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace Descriptive.Tree
open CategoryTheory

noncomputable section «Section1»
variable {S T U : Trees} {k m n : ℕ}

/-- Remove all nodes of a tree beyond level k -/
@[simps! obj_fst] def res (k : ℕ) : Trees ⥤ Trees where
  obj S := @id Trees ⟨S.1, {
    val := {x | x ∈ S.2 ∧ x.length ≤ k}
    property := by as_aux_lemma =>
      intro x a ⟨h1, h2⟩; use mem_of_append h1
      simp_rw [List.length_append, List.length_singleton] at h2; omega }⟩
  map f := {
    toFun := fun x ↦ ⟨(f ⟨x.val, x.prop.1⟩).val, by
      constructor <;> simp only [SetLike.coe_mem, LenHom.h_length_simp, x.prop.2]⟩
    monotone' := fun _ _ h ↦ f.monotone' h
    h_length := fun x ↦ by exact f.h_length ⟨Subtype.val x, (Subtype.prop x).1⟩
  }
  map_id _ := rfl
  map_comp _ _ := rfl

@[ext] lemma res_ext (x y : (res k).obj S) (h : x.val = y.val) : x = y := Subtype.ext h
@[simp] lemma mem_res_obj (x : List T.1) :
  Membership.mem (γ := tree T.1) ((Tree.res k).obj T).2 x ↔ x ∈ T.2 ∧ x.length ≤ k :=
  Iff.rfl
/-- Remove all nodes of a tree not on level exactly k -/
@[simps map] def resEq (k : ℕ) : Trees ⥤ Type* where
  obj := fun S ↦ {x | x ∈ S.2 ∧ x.length = k}
  map := fun f ↦ TypeCat.ofHom fun x ↦ ⟨(f ⟨x.val, x.prop.1⟩).val, by simp [x.prop.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl
@[ext] lemma resEq_ext (x y : (resEq k).obj S) (h : x.val = y.val) : x = y := Subtype.ext h
lemma resEq_ext_hEq (x : (resEq k).obj T) (y : (resEq m).obj T) (h' : x.val = y.val) :
  HEq x y := by
  have hkm : k = m := by
    rw [← x.prop.2, ← y.prop.2, h']
  cases hkm
  exact heq_of_eq (Subtype.ext h')

/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simp] lemma res_mem (x : (res k).obj S) : x.val ∈ S.2 := x.prop.1
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def res.val' (x : (res k).obj S) : S := ⟨_, res_mem x⟩
lemma res.ext_val' {x y : (res k).obj S} (h : res.val' x = res.val' y) : x = y := by
  apply_fun Subtype.val at h; ext1; exact h
@[simp] lemma res_val (f : S ⟶ T) (k : ℕ) x :
  ((res k).map f x).val = (f (res.val' x)).val := rfl
@[simp] lemma res_val'_val (x : S) h :
  res.val' (k := k) (Subtype.mk (α := no_index _) x.val h) = x := by rfl
@[simp] lemma res_len_le (x : (res k).obj S) : x.val.length (α := S.1) ≤ k := x.prop.2

/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simp] lemma resEq_mem (x : (resEq k).obj S) : x.val ∈ S.2 := x.prop.1
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def resEq.val' (x : (resEq k).obj S) : S := ⟨_, resEq_mem x⟩
lemma resEq.ext_val' {x y : (resEq k).obj S} (h : resEq.val' x = resEq.val' y) : x = y := by
  apply_fun Subtype.val at h; ext1; exact h
lemma resEq_val (f : S ⟶ T) (k : ℕ) x :
  ((resEq k).map f x).val = (f (resEq.val' x)).val := rfl
@[simp] lemma resEq_val'_val (x : S) h :
  resEq.val' (k := k) (Subtype.mk (α := no_index _) x.val h) = x := by rfl
@[simp] lemma resEq_len (k : ℕ) (x : (resEq k).obj T) :
  x.val.length (α := no_index _) = k := x.prop.2

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def resIncl {k m} (h : k ≤ m) : resEq k ⟶ res m ⋙ forget Trees where
  app := fun _ ↦ TypeCat.ofHom fun x ↦ ⟨x.val, ⟨x.prop.1, by linarith [x.prop.2]⟩⟩
  naturality _ _ _ := rfl
lemma resIncl_len (h : k ≤ m) x :
  ((resIncl h).app S x).val.length (α := S.1) = k := x.prop.2
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def resCocone (k : ℕ) : Limits.Cocone (J := Discrete (Fin (k + 1)))
  (Discrete.functor (fun i ↦ resEq i)) where
  pt := res k ⋙ forget Trees
  ι := Discrete.natTrans (fun _ ↦ resIncl (by omega))
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def resIsColimit (k : ℕ) : Limits.IsColimit (resCocone k) := by
  apply Limits.evaluationJointlyReflectsColimits; intro _
  simp_rw [evaluation, Functor.mapCocone, Limits.Cocone.functoriality, resCocone]
  apply Classical.choice; apply (isCoprod_type_iff _).mpr; constructor
  · intros i; apply (mono_iff_injective _).mpr
    intros _ _ h; injection h with h; exact Subtype.coe_injective h
  constructor
  · apply (pairwiseDisjoint_iff _).mpr
    rintro ⟨i⟩ x ⟨j⟩ y he
    ext
    have hlen := congrArg (fun x ↦ x.val.length) he
    change x.val.length = y.val.length at hlen
    simpa [x.prop.2, y.prop.2] using hlen
  · rintro ⟨x, ⟨h1, h2⟩⟩
    use ⟨x.length, Nat.lt_succ_of_le h2⟩, ⟨x, ⟨h1, rfl⟩⟩
    rfl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def evResCocone (k : ℕ) (S : Trees) : Limits.Cocone
  (Discrete.functor (fun (i : Fin (k + 1)) ↦ resEq i) ⋙ (evaluation _ _).obj S) where
  pt := (res k).obj S
  ι := Discrete.natTrans (fun ⟨n, h⟩ ↦ (resIncl (by omega)).app S)
universe u in --why necessary?
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def evResIsColimit (k : ℕ) (S : Trees) : Limits.IsColimit (evResCocone.{u} k S) :=
  Limits.isColimitOfPreserves ((evaluation _ _).obj S) (resIsColimit k)

/-- A morphism is k-fixing if it is a bijection on the first k levels -/
class Fixing (k : outParam ℕ) (f : S ⟶ T) : Prop where prop : IsIso ((res k).map f)
instance (f : S ⟶ T) [h : Fixing k f] : IsIso ((res k).map f) := h.prop
/-- Whether a morphism is a bijection on level k -/
class FixingEq (k : outParam ℕ) (f : S ⟶ T) : Prop where prop : IsIso ((resEq k).map f)
instance (f : S ⟶ T) [h : FixingEq k f] : IsIso ((resEq k).map f) := h.prop
lemma fixing_iff_forget_isIso k (f : S ⟶ T) :
  Fixing k f ↔ IsIso ((res k ⋙ forget Trees).map f) := by
  constructor
  · intro _; exact Functor.map_isIso (forget Trees) ((res k).map f)
  · intro h
    haveI : IsIso ((forget Trees).map ((res k).map f)) := by
      exact h
    constructor
    exact isIso_of_reflects_iso ((res k).map f) (forget Trees)
lemma Fixing.bijective {k} {f : S ⟶ T} (h : Fixing k f) :
  Function.Bijective ((res k).map f) := by
  rw [fixing_iff_forget_isIso] at h; exact (isIso_iff_bijective _).mp h
lemma fixing_iff_fixingEq k (f : S ⟶ T) :
  Fixing k f ↔ ∀ n ≤ k, FixingEq n f := by
  rw [fixing_iff_forget_isIso]
  let hs := evResIsColimit k S; let ht := evResIsColimit k T
  have hres := coprod_type_isIso_iff hs ht (fun i ↦ (resEq i).map f)
  have eq2: (∀ n ≤ k, FixingEq n f) ↔ ∀ (j : Fin (k + 1)), IsIso ((resEq j).map f) := by
    constructor
    · intro h _; refine (h _ ?_).prop; apply Fin.is_le
    · intro h n _; exact ⟨h ⟨n, by omega⟩⟩
  rw [eq2]
  have hmap : (res k ⋙ forget Trees).map f = hs.map (evResCocone k T)
      (Discrete.natTrans fun x ↦ match x with | { as := j } => (resEq ↑j).map f) := by
    apply hs.hom_ext
    intro j
    exact (hs.ι_map (evResCocone k T)
      (Discrete.natTrans fun x ↦ match x with | { as := j } => (resEq ↑j).map f) j).symm
  rw [hmap]
  exact hres
lemma Fixing.mon {f : S ⟶ T} (h : Fixing k f) (hn : n ≤ k) :
  Fixing n f := by rw [fixing_iff_fixingEq] at *; intro m _; apply h m; omega
lemma fixing_iso {f : S ⟶ T} [IsIso f] {k : ℕ} : Fixing k f := by constructor; infer_instance
instance fixing_comp {f : S ⟶ T} {g : T ⟶ U} [h : Fixing k f] [h' : Fixing k g] :
  Fixing k (f ≫ g) := by constructor; rw [Functor.map_comp]; infer_instance

attribute [mfld_simps] res.val'_coe resEq.val'_coe res_len_le resEq_len
instance fixingEq_of_fixing {f : S ⟶ T} [h : Fixing k f] : FixingEq k f :=
  (fixing_iff_fixingEq k f).mp h k le_rfl

variable {S T U : Trees} (f : S ⟶ T) (g : T ⟶ U)
lemma Fixing.inj (x y : S) (ht : Fixing x.val.length f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
  (he : f x = f y) : x = y := by
  have hl : x.val.length = y.val.length := by
    apply_fun (List.length ∘ Subtype.val) at he; simpa using he
  have he' : (res x.val.length).map f ⟨x.val, ⟨x.prop, le_rfl⟩⟩
    = (res x.val.length).map f ⟨y.val, ⟨y.prop, by rw [hl]⟩⟩ := by
    ext1; apply_fun Subtype.val at he; exact he
  ext1; replace he' := ht.bijective.1 he'; apply_fun Subtype.val at he'; exact he'
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def pInv (y : T) (h : Fixing y.val.length f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) : S :=
  let x := inv ((res y.val.length).map f) ⟨y.val, ⟨y.prop, le_rfl⟩⟩; res.val' x
@[simp, mfld_simps] lemma h_length_pInv (y : T) (h : Fixing y.val.length f) :
  (pInv f y h).val.length (α := no_index _) = y.val.length (α := no_index _) :=
  by
  change (inv ((res y.val.length).map f) ⟨y.val, ⟨y.prop, le_rfl⟩⟩).val.length =
    y.val.length
  exact (inv ((res y.val.length).map f)).h_length ⟨y.val, ⟨y.prop, le_rfl⟩⟩
@[simp] lemma cancel_pInv_left (x : S) (h : Fixing (f x).val.length f) :
  pInv f (f x) h = x := by
  ext1; change ((inv ((res (f x).val.length).map f))
    ((res (f x).val.length).map f ⟨x.val, ⟨x.prop, by simp⟩⟩)).val = _
  rw [cancel_inv_left]
@[simp] lemma cancel_pInv_right (y : T) (h : Fixing y.val.length f) :
  f (pInv f y h) = y := by
  ext1; change ((res y.val.length).map f (inv ((res y.val.length).map f) _)).val = _
  rw [cancel_inv_right]
@[simp] lemma pInv_id (x : S) : pInv (𝟙 S) x = x := by
  ext1
  change (inv ((res x.val.length).map (𝟙 S)) ⟨x.val, ⟨x.prop, le_rfl⟩⟩).val = x.val
  simp
  rfl
@[simp] lemma pInv_comp y (hg : Fixing y.val.length g := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
  (hf : Fixing y.val.length f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) :
  pInv (f ≫ g) y = pInv f (pInv g y hg) := by
  apply Fixing.inj f _; apply Fixing.inj g _
  change (f ≫ g) _ = _; simp_rw [cancel_pInv_right]
lemma pInv_comp' y (hg : Fixing y.val.length g) (hf : Fixing (pInv g y hg).val.length f) :
  pInv (f ≫ g) y = pInv f (pInv g y hg) hf := pInv_comp f g y
lemma take_apply_pInv x (h : Fixing x.val.length f) :
  pInv f (take n x) = take n (pInv f x h) := by
  apply Fixing.inj f _; simp [take_apply]
lemma take_apply_pInv_val x (h : Fixing x.val.length f) :
  (pInv f (take n x)).val = (pInv f x h).val.take n :=
  congr_arg Subtype.val (take_apply_pInv f x h)
@[simp] lemma inv_val'_eq_pInv x (h : Fixing k f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) :
  res.val' (inv ((res k).map f) x) = pInv f (res.val' x) := by
  apply Fixing.inj f _
  rw [cancel_pInv_right]
  ext1
  change ((res k).map f (inv ((res k).map f) x)).val = x.val
  rw [cancel_inv_right]
lemma inv_val'_eq_pInv' x (h : Fixing k f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) :
  resEq.val' (inv ((resEq k).map f) x) = pInv f (resEq.val' x) := by
  apply Fixing.inj f _
  rw [cancel_pInv_right]
  ext1
  change ((resEq k).map f (inv ((resEq k).map f) x)).val = x.val
  rw [cancel_inv_right]
@[simp] lemma inv_val_eq_pInv_val x (h : Fixing k f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) :
  (inv ((res k).map f) x).val = (pInv f (res.val' x)).val :=
  congr_arg Subtype.val (inv_val'_eq_pInv f x)
lemma inv_val_eq_pInv_val' x (h : Fixing k f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) :
  (inv ((resEq k).map f) x).val = (pInv f (resEq.val' x)).val :=
  congr_arg Subtype.val (inv_val'_eq_pInv' f x)
end «Section1»
end Descriptive.Tree

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Basic.InvLimitNat. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Basic.InvLimitNat

Auxiliary declarations for the Borel determinacy formalization.
-/


open CategoryTheory

universe u u1 u2
section «Preorder»
variable {X Y : Type u} [Preorder X] [Preorder Y] {x y : X}
lemma eq_homOfLE (f : x ⟶ y) : f = homOfLE (leOfHom f) := by apply Subsingleton.elim
@[simp] lemma map_eq_homOfLE (F : X ⥤ Y) (f : x ⟶ y) :
  F.map f = homOfLE (leOfHom (F.map f)) := by apply Subsingleton.elim
end «Preorder»

variable {C : Type u2} [Category.{u1, u2} C]
lemma heq_eqToHom {a b c d : C} (ab : a = b) (bc : b = c) (cd : c = d) :
  HEq (eqToHom ab) (eqToHom cd) := by
  subst ab bc cd; rfl
lemma left_eqToHom_iff_heq {W X Y : C} (f : W ⟶ X) (g : Y ⟶ X) (h : W = Y) :
  f = eqToHom h ≫ g ↔ HEq f g := by cases h; simp
lemma congr_comp {a b b' c d : C} (f : c ⟶ d) {g : b ⟶ c} {g' : b' ⟶ c} {h : a ⟶ b} {h' : a ⟶ b'}
  (H : h ≫ g = h' ≫ g') : h ≫ g ≫ f = h' ≫ g' ≫ f := by
  replace H := congr_fun (congr_arg CategoryStruct.comp H) f
  conv at H => simp
  exact H
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def recComp m n {F : ℕ → C} (f : ∀ n, F (n + 1) ⟶ F n) : F (m + n) ⟶ F m := by
  induction n with
  | zero => exact 𝟙 (F m)
  | succ n ih => exact f (m + n) ≫ ih
lemma recComp_induction (p : ∀ ⦃c d⦄, (c ⟶ d) → Prop) (pid : ∀ c, p (𝟙 c))
  (pcomp : ∀ {c d e} (f : c ⟶ d) (g : d ⟶ e), p f → p g → p (f ≫ g)) m n {F : ℕ → C}
  (f : ∀ n, F (n + 1) ⟶ F n) (h : ∀ n, p (f (m + n))) : p (recComp m n f) := by
  induction n with
  | zero => exact pid _
  | succ n ih => exact pcomp _ _ (h _) ih
lemma recComp_iso m n {F : ℕ → C} (f : ∀ n, F (n + 1) ⟶ F n) (h : ∀ n, IsIso (f (m + n))) :
  IsIso (recComp m n f) := by
  apply recComp_induction <;> (intros; infer_instance)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def recCompOfLE {m n} (h : m ≤ n) {F : ℕ → C} (f : ∀ n, F (n + 1) ⟶ F n) : F n ⟶ F m :=
  eqToHom (by simp [h]) ≫ recComp m (n - m) f
@[simp] lemma recComp.eq_zero m n {F : ℕ → C} (f : ∀ n, F (n + 1) ⟶ F n) (h : n = 0) :
  recComp m n f = eqToHom (by subst h; rfl) := by subst h; rfl
@[simp] lemma recCompOfLE.refl n {F : ℕ → C} (f : ∀ n, F (n + 1) ⟶ F n) :
  recCompOfLE (le_refl n) f = 𝟙 (F n) := by simp [recCompOfLE]
@[simp] lemma recComp.sum m n p {F : ℕ → C} (f : ∀ n, F (n + 1) ⟶ F n) :
  recComp (m + n) p f ≫ recComp m n f
  = eqToHom (by simp [Nat.add_assoc]) ≫ recComp m (n + p) f := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [recComp, Nat.recAux, Category.assoc] at *
    rw [ih]
    apply congr_comp
    symm
    apply (IsIso.eq_inv_comp _).mp
    simp only [Nat.add_eq, inv_eqToHom]
    apply (conj_eqToHom_iff_heq _ _ _ _).mpr
    all_goals
      congr 1
      simp [Nat.add_assoc]
@[simp] lemma recComp.eq_sum m n p q {F : ℕ → C} (f : ∀ n, F (n + 1) ⟶ F n)
  (h : p = m + n) :
  recComp p q f ≫ eqToHom (by rw [h]) ≫ recComp m n f
  = eqToHom (by rw [h]; congr 1; simp [Nat.add_assoc]) ≫ (recComp m (n + q) f) := by subst h; simp
@[simp] lemma recCompOfLE.trans m n p {F : ℕ → C} (f : ∀ n, F (n + 1) ⟶ F n)
  (h1 : m ≤ n) (h2 : n ≤ p) :
  recCompOfLE h2 f ≫ recCompOfLE h1 f = recCompOfLE (le_trans h1 h2) f := by
  conv => simp [recCompOfLE]
  rw [recComp.eq_sum]
  · simp only [eqToHom_trans_assoc]
    apply (IsIso.eq_inv_comp _).mp
    · simp only [inv_eqToHom, eqToHom_trans_assoc]
      apply (left_eqToHom_iff_heq _ _ _).mpr
      · congr
        omega
      · omega
@[simp] lemma recComp.eq_one m n {F : ℕ → C} (f : ∀ n, F (n + 1) ⟶ F n) (h : n = 1) :
  eqToHom (by rw [h]) ≫ recComp m n f = f m := by subst h; simp [recComp]
@[simp] lemma recComp.functor m n (F : ℕᵒᵖ ⥤ C) :
  recComp m n (F := F.obj ∘ Opposite.op) (fun n ↦ F.map (homOfLE (Nat.le_succ n)).op)
  = F.map (homOfLE (Nat.le_add_right m n)).op := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [recComp, Nat.recAux, Function.comp_apply, Nat.succ_eq_add_one,
      homOfLE_leOfHom] at *
    rw [ih, ← F.map_comp]
    congr 1
/-- Auxiliary declaration for the Borel determinacy formalization. -/
noncomputable def natFreeCat : (ℕᵒᵖ ⥤ C) ≃ ((O : ℕ → C) × (∀ n, O (n + 1) ⟶ O n)) where
  toFun F := ⟨F.obj ∘ Opposite.op, fun n ↦ F.map (homOfLE (Nat.le_succ n)).op⟩
  invFun := fun ⟨O, F⟩ ↦ {
    obj := O ∘ Opposite.unop
    map := @fun m n ↦ fun h ↦
      eqToHom (by simp [leOfHom h.unop]) ≫ (recComp n.unop (m.unop-n.unop) F)
    map_comp := by
      intros m n k h1 h2; conv => simp [leOfHom h2.unop]
      congr 1
      · simp [Nat.add_sub_sub_of_le, leOfHom h1.unop, leOfHom h2.unop,
          leOfHom (h1 ≫ h2).unop]
      · apply heq_eqToHom
        all_goals
          simp [leOfHom (h1 ≫ h2).unop]
      · congr
        simp [Nat.add_sub_sub_of_le, leOfHom h1.unop, leOfHom h2.unop]
  }
  left_inv F := by
    apply CategoryTheory.Functor.ext
    · intros m n h
      conv => simp
      symm
      apply (left_eqToHom_iff_heq _ _ _).mpr
      congr 1
      · simp [leOfHom h.unop]
      · apply Subsingleton.helim
        congr
        all_goals simp [leOfHom h.unop]
    · intro _
      rfl
  right_inv _ := by ext <;> simp
@[simp] lemma natFreeCat_apply_symm_apply (x : (O : ℕ → C) × (∀ n, O (n + 1) ⟶ O n)) :
  (natFreeCat (natFreeCat.symm x)).2 = x.2 := by
  congr; rw [Equiv.apply_symm_apply]

variable {C : Type u2} [Category.{u1, u2} C]
lemma isIso_map_nat (F : ℕᵒᵖ ⥤ C) {m}
  (hF : ∀ n ≥ m, IsIso (F.map (homOfLE (Nat.le_succ n)).op)) :
  ∀ {c d : ℕᵒᵖ} (f : c ⟶ d), d.1 ≥ m → IsIso (F.map f) := by
  rintro ⟨c⟩ ⟨d⟩ ⟨f⟩ h; obtain ⟨k, rfl⟩ := le_iff_exists_add.mp (leOfHom f)
  erw [← recComp.functor]; have hf : ∃ h, f = homOfLE h := ⟨_, eq_homOfLE f⟩
  obtain ⟨hf, rfl⟩ := hf; apply recComp_iso; intro _; apply hF; omega
lemma nat_add_initial {F : ℕᵒᵖ ⥤ C} {s : Limits.Cone F} (hs : Limits.IsLimit s)
  n (hn : ∀ k ≥ n, IsIso (F.map (homOfLE (Nat.le_succ k)).op)) k (hk : n ≤ k) :
  IsIso (s.π.app (Opposite.op k)) := by
  apply Functor.IsEventuallyConstantTo.isIso_π_of_isLimit _ hs
  intro c f
  apply isIso_map_nat
  · exact hn
  · exact hk

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Tree.TreeLim. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Tree.TreeLim

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace Descriptive.Tree
open CategoryTheory

noncomputable section «Section1»
variable {A B : Type*} {m k n : ℕ}
/-- Object function of adjoint of `res k` -/
def constTreeObj (k : ℕ) (A : Type*) : tree A where
  val := {x | ∃ m ≤ k, x ∈ Set.range (List.replicate m)}
  property := by
    rintro x a ⟨m, hm, ⟨b, h⟩⟩; rcases m with _ | m
    · simp at h
    · rw [List.replicate_succ'] at h
      exact ⟨m, ⟨by omega, ⟨b, List.append_inj_left' h rfl⟩⟩⟩
@[simp] lemma mem_constTree (a : A) (h : m ≤ k) :
  List.replicate m a ∈ constTreeObj k A := by
  use m; simp [h]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def headD (x : constTreeObj k A) : A := x.prop.choose_spec.2.choose
@[simp] lemma eq_replicate_headD (x : constTreeObj k A) :
  List.replicate x.val.length (headD x) = x := by
  nth_rw 2 [← x.prop.choose_spec.2.choose_spec]
  nth_rw 1 [← x.prop.choose_spec.2.choose_spec]
  symm; apply List.eq_replicate_of_mem; intro _; apply List.eq_of_mem_replicate
lemma headD_nonempty (x : constTreeObj k A) (h : x.val ≠ []) : headD x = x.val.head h := by
  rw [← eq_replicate_headD] at h; rw [← List.head_replicate h]; simp
@[simp] lemma constTree_length (x : constTreeObj k A) : x.val.length ≤ k := by
  obtain ⟨_, ⟨_, h, ⟨_, rfl⟩⟩⟩ := x; simp [h]
@[simp] lemma constTree_zero (x : constTreeObj 0 A) : x.val = [] := by
  apply List.eq_nil_of_length_eq_zero; linarith [constTree_length x]
/-- Adjoint of `res k` -/
def constTree (k : ℕ) : Type* ⥤ Trees where
  obj A := ⟨A, constTreeObj k A⟩
  map f := {
    toFun := fun ⟨x, h⟩ ↦ ⟨List.map (ConcreteCategory.hom f) x, by
      obtain ⟨n, hn, ⟨a, rfl⟩⟩ := h
      exact ⟨n, hn, ConcreteCategory.hom f a, by rw [List.map_replicate]⟩⟩
    monotone' := fun _ _ h ↦ List.IsPrefix.map _ h
    h_length := by simp
  }
  map_id X := by
    apply LenHom.ext
    funext x
    apply tree_ext
    change List.map (fun a : X ↦ a) x.val = x.val
    exact List.map_id x.val
  map_comp f g := by
    apply LenHom.ext
    funext x
    apply tree_ext
    change List.map (ConcreteCategory.hom g ∘ ConcreteCategory.hom f) x.val =
      List.map (ConcreteCategory.hom g) (List.map (ConcreteCategory.hom f) x.val)
    exact (List.map_map (f := ConcreteCategory.hom f) (g := ConcreteCategory.hom g)
      (l := x.val)).symm
@[simp] lemma head_constTree_map {B} (k : ℕ) (f : A ⟶ B)
  {x : constTreeObj k A} (h : x.val ≠ []) :
  List.head (((constTree k).map f) x).val (LenHom.map_ne_nil _ h)
  = ConcreteCategory.hom f (List.head x.val h) := by
  change (List.map (ConcreteCategory.hom f) x.val).head _ =
    ConcreteCategory.hom f (List.head x.val h)
  simp
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def resEqUnit k : 𝟭 _ ⟶ constTree k ⋙ resEq k where
  app _ := TypeCat.ofHom fun a ↦ ⟨List.replicate k a, by
    constructor
    · exact mem_constTree a le_rfl
    · simp⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact resEq_ext _ _ List.map_replicate.symm
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def resEqCounitComp k T : (constTree k).obj ((resEq k).obj T) ⟶ T where
  toFun := fun x ↦ take x.val.length ⟨(headD x).val, by simp⟩
  monotone' := by
    intro x y h; by_cases hx : x.val = []
    · change List.take x.val.length (headD x).val <+: List.take y.val.length (headD y).val
      rw [hx]
      exact List.nil_prefix
    · have h' : headD x = headD y := by simpa only [← headD_nonempty] using h.head hx
      change List.take x.val.length (headD x).val <+: List.take y.val.length (headD y).val
      rw [h']
      exact List.take_isPrefix_take.mpr (Or.inl (List.IsPrefix.length_le h))
  h_length _ := by simp only [take_coe, List.length_take, resEq_len, constTree_length, min_eq_left]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def resEqCounit k : resEq k ⋙ constTree k ⟶ 𝟭 _ where
  app := resEqCounitComp k
  naturality := by
    intro X Y f
    apply ConcreteCategory.hom_ext
    intro x
    apply tree_ext
    change
      (take (((constTree k).map ((resEq k).map f)) x).val.length
        ⟨(headD (((constTree k).map ((resEq k).map f)) x)).val,
          (headD (((constTree k).map ((resEq k).map f)) x)).prop.1⟩).val =
      (f (take x.val.length ⟨(headD x).val, (headD x).prop.1⟩)).val
    rw [LenHom.h_length_simp, take_apply f x.val.length]
    by_cases hxl : x.val = []
    · rw [hxl]
      rfl
    · rw [headD_nonempty]
      · simp_rw [headD_nonempty _ hxl]
        rw [head_constTree_map]
        rfl
      · exact LenHom.map_ne_nil _ hxl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def resEqAdj (k : ℕ) : constTree k ⊣ resEq k := Adjunction.mkOfUnitCounit {
  unit := resEqUnit k
  counit := resEqCounit k
  left_triangle := by
    apply NatTrans.ext
    funext A
    apply ConcreteCategory.hom_ext
    intro x
    apply tree_ext
    change
      (take (((constTree k).map ((resEqUnit k).app A)) x).val.length
        ⟨(headD (((constTree k).map ((resEqUnit k).app A)) x)).val,
          (headD (((constTree k).map ((resEqUnit k).app A)) x)).prop.1⟩).val =
      x.val
    rw [take_coe]
    by_cases hxl : x.val = []
    · rw [LenHom.h_length_simp, hxl]
      rfl
    · have hmapne :
          (((constTree k).map ((resEqUnit k).app A)) x).val ≠ [] :=
        LenHom.map_ne_nil _ hxl
      have hhead :
          (headD (((constTree k).map ((resEqUnit k).app A)) x)).val =
            List.replicate k (headD x) := by
        calc
          (headD (((constTree k).map ((resEqUnit k).app A)) x)).val =
              (List.head (((constTree k).map ((resEqUnit k).app A)) x).val hmapne).val :=
            congrArg Subtype.val (headD_nonempty _ hmapne)
          _ = (ConcreteCategory.hom ((resEqUnit k).app A) (List.head x.val hxl)).val :=
            congrArg Subtype.val (head_constTree_map k ((resEqUnit k).app A) hxl)
          _ = List.replicate k (List.head x.val hxl) := rfl
          _ = List.replicate k (headD x) := by
            rw [← headD_nonempty x hxl]
      rw [LenHom.h_length_simp, hhead]
      have htake :
          List.take x.val.length (List.replicate k (headD x)) =
            List.replicate (min x.val.length k) (headD x) :=
        List.take_replicate
      calc
        List.take x.val.length (List.replicate k (headD x)) =
            List.replicate (min x.val.length k) (headD x) := htake
        _ = List.replicate x.val.length (headD x) := by
          rw [min_eq_left (constTree_length x)]
        _ = x.val := eq_replicate_headD x
  right_triangle := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    apply resEq_ext
    change
      (take (resEq.val' ((resEqUnit k).app ((resEq k).obj T) x)).val.length
        ⟨(headD (resEq.val' ((resEqUnit k).app ((resEq k).obj T) x))).val,
          (headD (resEq.val' ((resEqUnit k).app ((resEq k).obj T) x))).prop.1⟩).val =
      x.val
    rw [take_coe]
    have hxl : x.val.length = k := x.prop.2
    rcases k with _ | k
    · change List.take (List.replicate 0 x).length (headD (resEq.val'
        ((resEqUnit 0).app ((resEq 0).obj T) x))).val = x.val
      rw [List.replicate_zero, List.length_nil, List.take_zero]
      exact (List.eq_nil_of_length_eq_zero hxl).symm
    · let u := resEq.val' ((resEqUnit (k + 1)).app ((resEq (k + 1)).obj T) x)
      have hu : u.val ≠ [] := by
        change (List.replicate (k + 1) x) ≠ []
        exact List.replicate_succ_ne_nil
      have hhead : (headD u).val = x.val := by
        rw [headD_nonempty u hu]
        change ((List.replicate (k + 1) x).head _).val = x.val
        exact congrArg Subtype.val (List.head_replicate _)
      have hlen : u.val.length = k + 1 := by
        change (List.replicate (k + 1) x).length = k + 1
        exact List.length_replicate
      rw [show resEq.val' ((resEqUnit (k + 1)).app ((resEq (k + 1)).obj T) x) = u from rfl]
      rw [hlen, hhead]
      exact List.take_of_length_le (by omega)
}
instance (k : ℕ) : Functor.IsRightAdjoint (Tree.resEq k) :=
  ⟨Tree.constTree k, ⟨Tree.resEqAdj k⟩⟩
instance (k : ℕ) : Limits.PreservesLimitsOfSize (Tree.resEq k) :=
  (Tree.resEqAdj k).rightAdjoint_preservesLimits

section «TreeLimits»
variable {J : Type} [Category J] (F : J ⥤ Trees)
/-- Object function of limit functor in `Trees` -/
def limObj : tree (∀ j, (F.obj j).1) where
  val := { x | ∃ (h : ∀ j, x.mapEval j ∈ (F.obj j).2),
    ∀ ⦃i j⦄ (f : i ⟶ j), (F.map f ⟨_, h i⟩).val = x.mapEval j }
  property := by
    intro x a ⟨h1, h2⟩; use fun j ↦ mem_of_append (y := [a j]) (by
      simpa only [List.map_append, List.map_cons, List.map_nil] using h1 j)
    intro _ _ f; specialize h2 f; apply_fun List.take x.length at h2
    simp_rw [List.map_append, List.map_cons, List.map_nil, ← take_apply_val] at h2
    convert h2 <;> first
      | rfl
      | simp only [List.length_map, le_refl, List.take_append_of_le_length,
          ← List.map_take, List.take_length, take_coe]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def limCone : Limits.Cone F where
  pt := ⟨_, limObj F⟩
  π := {
    app := fun j ↦ {
      toFun := fun x ↦ ⟨x.val.mapEval j, x.prop.1 j⟩
      monotone' := fun _ _ h ↦ h.map _
      h_length := by
        intro x
        exact List.length_map (f := fun y ↦ y j) (as := x.val)
    }
    naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ tree_ext (x.prop.2 f).symm
  }
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def coneZip (s : Limits.Cone F) (x : s.pt) : List (∀ j, (F.obj j).1) :=
  List.zipFun (n := x.val.length) (fun j ↦ ((s.π.app j) x).val)
    (fun _ ↦ LenHom.h_length_simp _ x)
@[simp] lemma coneZip_mapEval (s : Limits.Cone F) (x : s.pt) (j : J) :
  (coneZip F s x).mapEval j = ((s.π.app j) x).val :=
  List.mapEval_zip (fun j ↦ ((s.π.app j) x).val) (fun _ ↦ LenHom.h_length_simp _ x)
@[simp, mfld_simps] lemma coneZip_length (s : Limits.Cone F) (x : s.pt) :
  (coneZip F s x).length = x.val.length :=
  List.zipFun_len (fun j ↦ ((s.π.app j) x).val) (fun _ ↦ LenHom.h_length_simp _ x)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def isLimitLift (s : Limits.Cone F) : s.pt ⟶ (limCone F).pt where
  toFun x := ⟨coneZip F s x, by
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [coneZip_mapEval]
      exact ((s.π.app j) x).prop
    · intro i j f
      have hi :
          (⟨(coneZip F s x).mapEval i, by
            rw [coneZip_mapEval]
            exact ((s.π.app i) x).prop⟩ : (F.obj i).2) = (s.π.app i) x := by
        apply tree_ext
        exact coneZip_mapEval F s x i
      rw [hi, coneZip_mapEval]
      rw [← s.w f]
      rfl⟩
  monotone' x y h :=
    List.zipFun_mono _ _ _ _ h.length_le (fun j ↦ (s.π.app j).monotone' h)
  h_length x := coneZip_length F s x

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def isLimit : Limits.IsLimit (limCone F) where
  lift := isLimitLift F
  fac := by
    intro s j
    apply LenHom.ext
    funext x
    apply tree_ext
    exact coneZip_mapEval F s x j
  uniq := by
    intro s f h
    apply LenHom.ext
    funext x
    apply tree_ext
    apply List.mapEval_joint_epi
    · exact (LenHom.h_length_simp f x).trans (LenHom.h_length_simp (isLimitLift F s) x).symm
    · intro j
      have hπ := congrArg (fun g : s.pt ⟶ F.obj j ↦ (g x).val) (h j)
      have hright :
          List.mapEval j ((isLimitLift F s).toFun x).val = ((s.π.app j) x).val :=
        coneZip_mapEval F s x j
      rw [hright]
      exact hπ
end «TreeLimits»

lemma proj_fixing (F : ℕᵒᵖ ⥤ Trees) (k : ℕ)
  (hF : ∀ n, Tree.Fixing (k + n) (F.map (homOfLE (Nat.le_succ n)).op)) n :
  Fixing (k + n) ((limCone F).π.app (Opposite.op n)) :=
  (fixing_iff_fixingEq (k + n) _).mpr (fun m hm ↦
    ⟨nat_add_initial (Limits.isLimitOfPreserves (resEq m) (isLimit F)) n (fun p hp ↦
      ((fixing_iff_fixingEq (k + n) _).mp (by (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) m hm).prop) n le_rfl⟩)

end «Section1»
end Descriptive.Tree

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Tree.PointedTrees. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Tree.PointedTrees

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace Descriptive.Tree
open CategoryTheory Descriptive

noncomputable section «Section1»
/-- A tree with a chosen base node -/
def PointedTrees := Σ (T : Trees), T

/-- a base node preserving morphism of trees -/
@[ext (flat := false)] structure PointedLenHom (S T : PointedTrees)
  extends Tree.LenHom S.1 T.1 where
  hp : toFun S.2 = T.2
variable {S T : PointedTrees} {n : ℕ}
namespace PointedLenHom
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def toHom (f : PointedLenHom S T) : S.1 ⟶ T.1 := f.toLenHom
instance : FunLike (PointedLenHom S T) S.1 T.1 where
  coe f := f.toHom
  coe_injective' _ _ h := PointedLenHom.ext <| LenHom.ext h
instance : OrderHomClass (PointedLenHom S T) S.1 T.1 where
  map_rel f _ _ h := f.toOrderHom.monotone' h
@[simp] lemma add_toHom (f : PointedLenHom S T) (x : S.1) :
  f x = f.toHom x := rfl

/-- The category of trees with a chosen base node -/
instance : Category PointedTrees where
  Hom S T := PointedLenHom S T
  id S := ⟨𝟙 S.1, rfl⟩
  comp f g := ⟨f.toHom ≫ g.toHom, by change g.toFun (f.toFun _) = _; rw [f.hp, g.hp]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
variable {S T : PointedTrees}
@[ext] lemma ext' {f g : S ⟶ T} (h : f.toLenHom = g.toLenHom) : f = g :=
  PointedLenHom.ext h
@[simp] lemma rem_pointedLenHom : PointedLenHom S T = (S ⟶ T) := rfl
@[simp] lemma rem_toLenHom' (f : S ⟶ T) x :
  DFunLike.coe (F := S.1 ⟶ T.1) f.toLenHom x = f.toHom x := rfl
@[simp] lemma pair_toHom (f : S.1 ⟶ T.1) hf :
  PointedLenHom.toHom ⟨f, hf⟩ = f := rfl
@[simp] lemma hp_simp (f : S ⟶ T) : f.toHom S.2 = T.2 := f.hp
@[simp] lemma id_toLenHom (S : PointedTrees) : (𝟙 S : S ⟶ S).toHom = 𝟙 S.1 := rfl
@[simp] lemma comp_toLenHom {S T U : PointedTrees} (f : S ⟶ T) (g : T ⟶ U) :
  (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl
end PointedLenHom
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev forgetPoint : PointedTrees ⥤ Trees where
  obj A := A.1
  map f := f.toHom
instance : forgetPoint.ReflectsIsomorphisms where
  reflects := by
    intro _ _ f _
    use ⟨inv (forgetPoint.map f), by rw [← f.hp]; apply cancel_inv_left (C := Trees)⟩
    constructor
    · apply PointedLenHom.ext'
      exact IsIso.hom_inv_id (forgetPoint.map f)
    · apply PointedLenHom.ext'
      exact IsIso.inv_hom_id (forgetPoint.map f)

@[simp] lemma pointed_isIso_iff {S T : PointedTrees} (f : S ⟶ T) :
  IsIso f ↔ IsIso (forgetPoint.map f) := (isIso_iff_of_reflects_iso f _).symm

section «Section2»
variable {S T : Trees} {x : List S.1} {a : S.1} (f : S ⟶ T) (hx : x ++ [a] ∈ S.2)
lemma apply_concat :
  ∃ b, (f ⟨_, hx⟩).val = (f ⟨x, mem_of_append hx⟩).val ++ [b] := by
  let ⟨lb, (hlb : (f _).val = (f _).val ++ _)⟩ := apply_append f.toOrderHom hx
  replace hbl := congr_arg List.length hlb
  simp only [LenHom.h_length_simp, List.length_append, List.length_singleton,
    add_right_inj] at hbl
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hbl.symm; use b
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def concat : T.1 := (apply_concat f hx).choose
lemma concat_spec :
  (f ⟨_, hx⟩).val = (f ⟨x, mem_of_append hx⟩).val ++ [concat f hx] :=
  (apply_concat f hx).choose_spec
lemma concat_elem :
  (f ⟨x, mem_of_append hx⟩).val ++ [concat f hx] ∈ T.2 := by
  rw [← concat_spec]; apply SetLike.coe_mem
lemma concat_spec' :
  f ⟨_, hx⟩ = ⟨(f ⟨x, mem_of_append hx⟩).val ++ [concat f hx], concat_elem f hx⟩ := by
  ext1; apply concat_spec
lemma concat_uniq b (hb : (f ⟨x, mem_of_append hx⟩).val ++ [b] = (f ⟨_, hx⟩).val) :
  concat f hx = b := by
  symm; rwa [← List.singleton_inj, ← List.append_right_inj, ← concat_spec]
end «Section2»

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extensions : PointedTrees ⥤ Type* where
  obj T := { a : T.1.1 | T.2.val ++ [a] ∈ T.1.2 }
  map f := TypeCat.ofHom fun a ↦ ⟨concat (forgetPoint.map f) a.prop, by
    dsimp only [Set.mem_setOf_eq]; erw [← f.hp, ← concat_spec]; apply SetLike.coe_mem⟩
  map_id _ := by
    ext a
    change concat (𝟙 _) a.prop = a.val
    apply concat_uniq
    simp
  map_comp _ _ := by
    ext a
    change concat (_ ≫ _) a.prop = concat _ _
    apply concat_uniq
    simp_rw [CategoryTheory.comp_apply, concat_spec']
    congr!
    rw [← PointedLenHom.hp]
    rfl

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extensions.val' {T : PointedTrees} (a : extensions.obj T) : List T.1.1 :=
  T.2.val ++ [a.val]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def extensions.valT' {T : PointedTrees} (a : extensions.obj T) : T.1 :=
  ⟨extensions.val' a, a.prop⟩
@[simp] lemma extensions_map_val' {S T : PointedTrees}
  (f : S ⟶ T) (a : extensions.obj S) :
  extensions.val' (extensions.map f a) = (f.toHom ⟨extensions.val' a, a.prop⟩).val := by
  change T.2.val ++ [concat f.toHom a.prop] = (f.toHom ⟨S.2.val ++ [a.val], a.prop⟩).val
  rw [← f.hp, concat_spec]
  rfl
@[simp] lemma extensions_map_valT' {S T : PointedTrees}
  (f : S ⟶ T) (a : extensions.obj S) :
  extensions.valT' (extensions.map f a) = f.toHom ⟨extensions.val' a, a.prop⟩ :=
  tree_ext (extensions_map_val' f a)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev mkPointed {T : Trees} (x : T) : PointedTrees := ⟨T, x⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def mkPointedMor {S T : Trees} (f : S ⟶ T) (x : S) :
  mkPointed x ⟶ mkPointed (f x) := ⟨f, rfl⟩

namespace ExtensionsAt
variable {S T : Trees} (f : S ⟶ T) {x : T}
lemma eq_obj (x : T) : ExtensionsAt x = extensions.obj (mkPointed x) := rfl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev map ⦃x : S⦄ ⦃y : T⦄ (h : f x = y) (a : ExtensionsAt x) : ExtensionsAt y :=
  extensions.map (X := mkPointed x) (Y := mkPointed y) ⟨f, h⟩ a
@[simp] lemma map_val' ⦃x : S⦄ ⦃y : T⦄
  (h : f x = y) (a : ExtensionsAt x) : (map f h a).val' (A := no_index _) = (f a.valT').val :=
  extensions_map_val' (S := mkPointed x) (T := mkPointed y) ⟨f, h⟩ a
@[simp] lemma map_valT' ⦃x : S⦄ ⦃y : T⦄ (h : f x = y) (a : ExtensionsAt x) :
  (map f h a).valT' (A := no_index _) = f a.valT' :=
  extensions_map_valT' (S := mkPointed x) (T := mkPointed y) ⟨f, h⟩ a
end ExtensionsAt

end «Section1»
end Descriptive.Tree

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Tree.TreeExtensions. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Tree.TreeExtensions

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace Descriptive.Tree
open CategoryTheory Descriptive

noncomputable section «Section1»
variable {k m n : ℕ}
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev mkPointedMor' {S T : Trees} (f : S ⟶ T) (y : T)
  -- TODO: `as_aux_lemma` fails on zero goals.
  (h : Fixing y.val.length f := by all_goals as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) :
  mkPointed (Tree.pInv f y) ⟶ mkPointed y := ⟨f, cancel_pInv_right f y h⟩

/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev pointedResObj (k : ℕ) (T : PointedTrees) : PointedTrees where
  fst := (Tree.res k).obj T.1
  snd := ⟨T.2.val.take k, Tree.take_mem T.2, List.length_take_le k T.2.val⟩
/-- restriction of a pointed tree, obtained by replacing
  the base node by an ancestor if necessary -/
def pointedRes (k : ℕ) : PointedTrees ⥤ PointedTrees where
  obj := pointedResObj k
  map {S T} f := ⟨(forgetPoint ⋙ res k).map f, by
    ext1; change (f.toHom (Tree.take k S.2)).val = _
    change (f.toHom (Tree.take k S.2)).val = (Tree.take k T.2).val
    rw [take_apply_val f.toHom k S.snd]
    exact congrArg (fun x ↦ x.val.take k) f.hp⟩
  map_id _ := rfl
  map_comp _ _ := PointedLenHom.ext rfl
lemma pointedRes_isIso_iff_fixing k {S T : PointedTrees} (f : S ⟶ T) :
  IsIso ((pointedRes k).map f) ↔ Fixing k f.toHom := by
    simp only [pointed_isIso_iff]; use Fixing.mk, fun h ↦ h.prop
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extensionsRes T :
  extensions.obj T ≃ extensions.obj ((pointedRes (T.2.val.length + 1)).obj T) where
  toFun a := ⟨a.val, by
    constructor
    · change T.2.val.take (T.2.val.length + 1) ++ [a.val] ∈ T.1.2
      rw [List.take_of_length_le (Nat.le_succ T.2.val.length)]
      exact a.prop
    · change (T.2.val.take (T.2.val.length + 1) ++ [a.val]).length ≤ T.2.val.length + 1
      rw [List.take_of_length_le (Nat.le_succ T.2.val.length)]
      simp only [List.length_append, List.length_singleton, le_refl]⟩
  invFun a := ⟨a.val, by
    let z : T.1.1 := a.val
    have hp : T.2.val.take (T.2.val.length + 1) ++ [z] ∈ T.1.2 := a.prop.1
    have htake : T.2.val.take (T.2.val.length + 1) = T.2.val :=
      List.take_of_length_le (Nat.le_succ T.2.val.length)
    exact Eq.mp (congrArg (fun ys : List T.1.1 => ys ++ [z] ∈ T.1.2) htake) hp⟩
  left_inv _ := rfl
  right_inv _ := rfl
@[simp] lemma extensionsRes_val' {T : Trees} {x : T} (a : ExtensionsAt x) :
  extensions.val' (extensionsRes (mkPointed x) a) = a.val' := by
  change x.val.take (x.val.length + 1) ++ [a.val] = x.val ++ [a.val]
  rw [List.take_of_length_le (Nat.le_succ x.val.length)]
@[simp] lemma extensionsRes_res_valT' {T : Trees} {x : T} (a : ExtensionsAt x) :
  res.val' (extensions.valT' (extensionsRes (mkPointed x) a)) = a.valT' :=
  tree_ext (extensionsRes_val' a)
@[simp] lemma extensionsRes_symm_val' {T : Trees} {x : T} a :
  ExtensionsAt.val' (A := no_index _) ((extensionsRes (mkPointed x)).symm a)
  = extensions.val' a := by
  have hbase : ((pointedRes (x.val.length + 1)).obj (mkPointed x)).2.val = x.val := by
    change x.val.take (x.val.length + 1) = x.val
    exact List.take_of_length_le (Nat.le_succ x.val.length)
  exact congrArg (fun u ↦ u ++ [a.val]) hbase.symm
@[simp] lemma cast_val' {S : PointedTrees} (h : k = m)
  (a : extensions.obj ((pointedRes k).obj S)) :
  extensions.val' (cast (by rw [h]) a : extensions.obj ((pointedRes m).obj S))
  = extensions.val' a := by subst h; rfl

variable {S T : Trees} (f : S ⟶ T) (x : S) (y : T)
/-- if f is (|x|+1)-fixing, then it induces a bijection on extensions of x -/
def pointedResIso (hx : Fixing (x.val.length + 1) f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) :
  (pointedRes (x.val.length + 1)).obj (mkPointed x)
  ≅ (pointedRes (x.val.length + 1)).obj (mkPointed (f x)) :=
  have _: IsIso ((pointedRes (x.val.length + 1)).map (mkPointedMor f x)) :=
    (pointedRes_isIso_iff_fixing _ _).mpr hx
  asIso ((pointedRes (x.val.length + 1)).map (mkPointedMor f x))
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extensionsEquiv (hx : Fixing (x.val.length + 1) f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) :
  ExtensionsAt x ≃ ExtensionsAt (f x) := by
  have hlen : x.val.length + 1 = (f x).val.length + 1 := by simp
  exact (extensionsRes (mkPointed x)).trans (
    (Iso.toEquiv (extensions.mapIso (pointedResIso f x))).trans (
    (Equiv.cast (by rw [hlen])).trans (
    extensionsRes (mkPointed (f x))).symm))
@[simp] lemma extensionsEquiv_val' (a : ExtensionsAt x) hx :
  (extensionsEquiv f x hx a).valT' = f a.valT' := by
  have hlen : x.val.length + 1 = (f x).val.length + 1 := by simp
  ext1
  change ExtensionsAt.val' ((extensionsRes (mkPointed (f x))).symm
      (cast (by rw [hlen])
        (extensions.map (pointedResIso f x hx).hom (extensionsRes (mkPointed x) a)))) =
    (f a.valT').val
  rw [extensionsRes_symm_val']
  rw [cast_val' hlen]
  rw [extensions_map_val']
  change (f (res.val' (extensions.valT' (extensionsRes (mkPointed x) a)))).val =
    (f a.valT').val
  rw [extensionsRes_res_valT']
@[simp] lemma extensionsEquiv_symm_val'
  (hx : Fixing (x.val.length + 1) f) (a : ExtensionsAt (f x)) :
  ((extensionsEquiv f x hx).symm a).valT' = pInv f a.valT' := by
  obtain ⟨a, rfl⟩ := (extensionsEquiv f x).surjective a
  simp only [Equiv.symm_apply_apply, extensionsEquiv_val', cancel_pInv_left]
@[simp] lemma ExtensionsAt.cast_valT' {A : Type*} {T : tree A} {x y : T}
  (h : x = y) (a : ExtensionsAt x) :
  (cast (congrArg ExtensionsAt h) a).valT' = a.valT' := by
  cases h
  rfl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def pointedResIso' (hy : Fixing (y.val.length + 1) f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) :
  (pointedRes (y.val.length + 1)).obj (mkPointed y)
  ≅ (pointedRes (y.val.length + 1)).obj (mkPointed (pInv f y)) :=
  have _: IsIso ((pointedRes (y.val.length + 1)).map (mkPointedMor' f y)) :=
    (pointedRes_isIso_iff_fixing _ _).mpr hy
  (asIso ((pointedRes (y.val.length + 1)).map (mkPointedMor' f y))).symm
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extensionsEquiv' (hy : Fixing (y.val.length + 1) f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) :
  ExtensionsAt y ≃ ExtensionsAt (pInv f y) := by
  have hy' : Fixing ((pInv f y).val.length + 1) f := by
    simpa [h_length_pInv] using hy
  have hnode : f (pInv f y) = y := cancel_pInv_right f y (hy.mon (by simp))
  exact ((extensionsEquiv f (pInv f y) hy').trans
    (Equiv.cast (congrArg ExtensionsAt hnode))).symm
@[simp] lemma extensionsEquiv'_symm_val'
  (hy : Fixing (y.val.length + 1) f) (a : ExtensionsAt (pInv f y)) :
  ((extensionsEquiv' f y hy).symm a).valT' = f a.valT' := by
  have hy' : Fixing ((pInv f y).val.length + 1) f := by
    simpa [h_length_pInv] using hy
  have hnode : f (pInv f y) = y := cancel_pInv_right f y (hy.mon (by simp))
  change (cast (congrArg ExtensionsAt hnode) (extensionsEquiv f (pInv f y) hy' a)).valT' =
    f a.valT'
  exact (ExtensionsAt.cast_valT' hnode (extensionsEquiv f (pInv f y) hy' a)).trans
    (extensionsEquiv_val' f (pInv f y) a hy')
@[simp] lemma extensionsEquiv'_val' (a : ExtensionsAt y) (hy : Fixing (y.val.length + 1) f) :
  (extensionsEquiv' f y hy a).valT' = pInv f a.valT' := by
  obtain ⟨a, rfl⟩ := (extensionsEquiv' f y).symm.surjective a
  simp only [Equiv.apply_symm_apply, extensionsEquiv'_symm_val', cancel_pInv_left]

@[simp] lemma val_res_zero (x : (res 0).obj S) : x.val = [] :=
  List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (res_len_le x))
lemma zero_fixing : Fixing 0 f ↔ ([] ∈ S.2 ↔ [] ∈ T.2) := by
  rw [fixing_iff_forget_isIso]; constructor
  · intro h; constructor <;> intro hn
    · rw [← LenHom.map_nil f hn]
      exact (SetLike.coe_mem _)
    · obtain ⟨x, _⟩ := surjective_of_epi ((res 0 ⋙ forget Trees).map f) ⟨[], hn, by rfl⟩
      have hx : x.val = [] := val_res_zero x
      have hxmem := x.prop.1
      rw [hx] at hxmem
      exact hxmem
  intro ⟨_, h⟩; apply (isIso_iff_bijective _).mpr; constructor
  · intro x y _
    apply res_ext
    rw [val_res_zero x, val_res_zero y]
  · intro y
    have hy : [] ∈ T.2 := by
      have hymem := y.prop.1
      rw [val_res_zero y] at hymem
      exact hymem
    refine ⟨⟨[], h hy, by rfl⟩, ?_⟩
    apply res_ext
    exact (LenHom.map_nil f (h hy)).trans (val_res_zero y).symm

lemma lim_isPruned (F : ℕᵒᵖ ⥤ Trees)
  (hF : ∀ n, Tree.Fixing n (F.map (homOfLE (Nat.le_succ n)).op))
  (h : ∀ n, IsPruned (F.obj (Opposite.op n)).2) :
  IsPruned (limCone F).pt.2 := by
  intro x
  have hp :
      Fixing (x.val.length + 1) ((limCone F).π.app (Opposite.op (x.val.length + 1))) := by
    simpa only [Nat.zero_add] using proj_fixing F 0 (by simpa) (x.val.length + 1)
  exact (extensionsEquiv
    ((limCone F).π.app (Opposite.op (x.val.length + 1))) x hp).nonempty_congr.mpr
    (h (x.val.length + 1)
      (((limCone F).π.app (Opposite.op (x.val.length + 1))) x))
lemma lim_ne (F : ℕᵒᵖ ⥤ Trees) (hF : ∀ n, Tree.Fixing n (F.map (homOfLE (Nat.le_succ n)).op))
  (h : ∀ n, [] ∈ (F.obj (Opposite.op n)).2) : [] ∈ (limCone F).pt.2 :=
  ((zero_fixing _).mp ((proj_fixing F 0 (by simpa) 0).mon (by simp))).mpr (h 0)
end «Section1»
end Descriptive.Tree

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Tree.BodyFunctor. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Tree.BodyFunctor

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace Descriptive.Tree
open CategoryTheory
open Stream'.Discrete

variable {A A' : Type*} {n : ℕ}

noncomputable section «Section1»
variable {S : tree A} {T : tree A'}
/-- The set of points in `body S` where the body map of f is defined -/
def bodyDom (f : OrderHom S T) : Set (Stream' A) := { a | a ∈ body S ∧
  Set.Unbounded Nat.le ((fun (x : S) ↦ (f x).val.length) '' { x | a ∈ principalOpen x }) }
lemma bodyMap_uniq (f : OrderHom S T) {a : Stream' A} {x y : List A}
  {ha : a ∈ body S} (hx : a ∈ principalOpen x) (hy : a ∈ principalOpen y)
  (hlx : n < (f ⟨x, ha x hx⟩).val.length) (hly : n < (f ⟨y, ha y hy⟩).val.length) :
  (f ⟨x, ha x hx⟩).val[n] = (f ⟨y, ha y hy⟩).val[n] := by
  wlog h : x.length ≤ y.length
  · exact (this f hy hx hly hlx <| Nat.le_of_lt (by simpa using h)).symm
  · have hpr : (f ⟨x, ha x hx⟩).val <+: f ⟨y, ha y hy⟩ := by
      apply f.monotone'; change x <+: y
      rw [principalOpen_iff_restrict] at *
      rw [hx, hy]; simp [h]
    simp_rw (config := {singlePass := true}) [List.prefix_iff_eq_take.mp hpr]
    apply List.getElem_take
lemma bodyMap_exists (f : OrderHom S T) (a : bodyDom f) (n : ℕ) :
  ∃ (x : S), (a : Stream' A) ∈ principalOpen x ∧ n < (f x).val.length := by
  obtain ⟨b, ⟨⟨x, hx, rfl⟩, h''⟩⟩ := a.prop.2 n; use x, hx; simpa using h''
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def bodyMapChooseSpec (f : OrderHom S T) (a : bodyDom f) (n : ℕ) : T :=
  let t := bodyMap_exists f a n; f ⟨t.choose, a.prop.1 t.choose t.choose_spec.1⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def bodyMapVal (f : OrderHom S T) (a : bodyDom f) : Stream' A' :=
  fun n ↦ let t := bodyMap_exists f a n; (f t.choose).val[n]
lemma bodyMap_pspec (f : OrderHom S T) (a : bodyDom f) {x}
  (hx : (a : Stream' A) ∈ principalOpen x) (hlx : n < (f ⟨x, a.prop.1 x hx⟩).val.length) :
  (bodyMapVal f a).get n = (f ⟨x, a.prop.1 x hx⟩).val[n] := by
  simp_rw [Stream'.get, bodyMapVal]
  rw [bodyMap_uniq _ _ (bodyMap_exists f a n).choose_spec.1]
  rfl

/-- The induced map on branches -/
def bodyMap (f : OrderHom S T) (a : bodyDom f) : body T :=
  ⟨bodyMapVal f a, by
    intro y hy; apply mem_of_prefix (y := bodyMapChooseSpec f a y.length) _ (SetLike.coe_mem _)
    rw [principalOpen_iff_restrict] at hy; nth_rw 1 [hy]; apply List.prefix_iff_eq_take.mpr
    have ⟨hx, hl⟩ := (bodyMap_exists f a y.length).choose_spec
    apply List.ext_getElem
    · simp [bodyMapChooseSpec, hl.le]
    · intro n hn _; simp only [Stream'.take_get, Stream'.length_take, List.getElem_take]
      rw [(bodyMap_pspec f a hx (lt_trans (by simpa using hn) hl))]; rfl⟩
lemma bodyMap_spec (f : OrderHom S T) (a : bodyDom f) {x}
  (hx : (a : Stream' A) ∈ principalOpen x) (hlx : n < (f ⟨x, a.prop.1 x hx⟩).val.length) :
  (bodyMap f a).val.get n = (f ⟨x, a.prop.1 x hx⟩).val[n] := bodyMap_pspec f a hx hlx
lemma bodyMap_continuous (f : OrderHom S T) : Continuous (bodyMap f) := by
  apply continuous_iff_continuousAt.mpr; intro a
  have h := hasBasis_principalOpen (bodyMap f a : Stream' A')
  have hc := h.comap (fun (x : body T) ↦ x.val)
  rw [← nhds_subtype] at hc; apply hc.tendsto_right_iff.mpr; intro y hy
  have ⟨x, hxa, hxl⟩ := bodyMap_exists f a y.length
  apply Filter.eventually_of_mem (U :=_root_.Subtype.val⁻¹' (principalOpen x))
  · rw [mem_nhds_iff]; use _root_.Subtype.val⁻¹' (principalOpen x)
    constructor
    · exact subset_rfl
    · constructor
      · apply continuous_subtype_val.isOpen_preimage
        apply principalOpen_isOpen
      · exact hxa
  · intro b hb
    simp_rw [Set.mem_preimage, principalOpen_index]; intro n hn
    rw [← ((principalOpen_index _ y).mp hy) n hn,
      bodyMap_spec f b hb (lt_trans hn hxl), bodyMap_spec f a hxa (lt_trans hn hxl)]

variable {S T : Trees}
--also make functor to TopCat?
/-- if f is length-preserving, then its body map is defined everywhere -/
@[simp] lemma bodyDom_univ (f : S ⟶ T) : bodyDom f.toOrderHom = body S.2 := by
  simp only [bodyDom, Set.sep_eq_self_iff_mem_true]
  intro x hx n
  refine ⟨n + 1, ?_, Nat.not_succ_le_self n⟩
  refine ⟨⟨x.take (n + 1), hx _ (extend_sub _ _)⟩, extend_sub _ _, ?_⟩
  simp
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps obj] def bodyPre : Prefunctor Trees (Type*) where
  obj S := body S.2
  map f := TypeCat.ofHom fun a ↦ bodyMap f.toOrderHom ⟨a, by simp⟩
@[ext] lemma bodyPre_obj_ext {x y : bodyPre.obj S} (h : x.val = y.val) : x = y := by
  exact Subtype.ext h
lemma LenHom.bodyMap_spec (f : S ⟶ T) (a : body S.2)
  x (hx : (a : Stream' S.1) ∈ principalOpen x) n (hlx : n < x.length) :
  (bodyPre.map f a).val.get n = (f ⟨x, a.prop x hx⟩).val[n]'(by simpa) := by
  apply Tree.bodyMap_spec f.toOrderHom _ hx
lemma LenHom.bodyMap_spec_res_lt (f : S ⟶ T) (a : body S.2) {m n} (h : m < n) :
  (bodyPre.map f a).val.get m = (f (body.take n a)).val[m]'(by simpa)  :=
  Descriptive.Tree.LenHom.bodyMap_spec f a (a.val.take n) (by simp) m (by simp [h])
lemma LenHom.bodyMap_spec_res (f : S ⟶ T) (a : body S.2) n :
  (bodyPre.map f a).val.get n = (f (body.take (n + 1) a)).val[n]  :=
  Descriptive.Tree.LenHom.bodyMap_spec_res_lt f a (Nat.lt_succ_self n)
lemma LenHom.bodyPre_map_restrict (f : S ⟶ T) (a : body S.2) n :
  (bodyPre.map f a).val.take n = (f (body.take n a)).val := by
  apply List.ext_getElem
  · simp [bodyPre]
  · intro m hm _
    simpa [bodyPre] using LenHom.bodyMap_spec_res_lt f a hm
/-- the body of a tree is functorial -/
@[simps! obj] def bodyFunctor : Trees ⥤ Type* where
  obj S := body S.2
  map f := bodyPre.map f
  map_id _ := by
    ext a n
    change (bodyPre.map (𝟙 _) a).val.get n = a.val.get n
    rw [LenHom.bodyMap_spec_res]
    simp
  map_comp f g := by
    ext x n
    change (bodyPre.map (f ≫ g) x).val.get n =
      (bodyPre.map g (bodyPre.map f x)).val.get n
    rw [LenHom.bodyMap_spec_res, LenHom.bodyMap_spec_res]
    have htake : body.take (n + 1) (bodyPre.map f x) = f (body.take (n + 1) x) := by
      apply tree_ext
      exact LenHom.bodyPre_map_restrict f x (n + 1)
    have htree : g (f (body.take (n + 1) x)) = g (body.take (n + 1) (bodyPre.map f x)) :=
      (congrArg (fun y ↦ g y) htake).symm
    simp [CategoryTheory.comp_apply]
    have hval := congrArg Subtype.val htree
    simp [hval]
instance bodySpace : TopologicalSpace (Tree.bodyFunctor.obj S) :=
  inferInstanceAs (TopologicalSpace (body S.2))
lemma bodyMap_spec' (f : S ⟶ T) (a : body S.2)
  x (hx : (a : Stream' S.1) ∈ principalOpen x) n (hlx : n < x.length) :
  (bodyFunctor.map f a).val.get n = (f ⟨x, a.prop x hx⟩).val[n]'(by simpa) :=
  LenHom.bodyMap_spec f a x hx n hlx
lemma bodyMap_spec_res_lt' (f : S ⟶ T) (a : body S.2) {m n} (h : m < n) :
  (bodyFunctor.map f a).val.get m = (f (body.take n a)).val[m]'(by simpa)  :=
  LenHom.bodyMap_spec_res_lt f a h
lemma bodyMap_spec_res' (f : S ⟶ T) (a : body S.2) n :
  (bodyFunctor.map f a).val.get n = (f ⟨a.val.take (n + 1), a.prop _ (by simp)⟩).val[n]  :=
  LenHom.bodyMap_spec_res f a n
lemma bodyMap_restrict {S T : Trees} (f : S ⟶ T) a n :
  (bodyFunctor.map f a).val.take n = (f (body.take n a)).val :=
  LenHom.bodyPre_map_restrict f a n
lemma LenHom.bodyMap_continuous {S T : Trees} (f : S ⟶ T) :
  Continuous (bodyFunctor.map f) := by
  change Continuous (fun a : body S.2 => bodyMap f.toOrderHom ⟨a.val, by simp [bodyDom_univ]⟩)
  convert Tree.bodyMap_continuous f.toOrderHom <;> simp [bodyDom_univ]

end «Section1»
end Descriptive.Tree

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.BuildLevelwise. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.BuildLevelwise

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame
open CategoryTheory Descriptive Tree
open Stream'.Discrete

noncomputable section «Section1»
variable {k m n : ℕ} {S T : Trees} {p : Player}
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[ext] structure BodySystemObj (T : Trees) where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  res : ∀ k, (resEq k).obj T
  con : ∀ k, (res k).val <+: (res (k + 1)).val
@[simp] lemma bodySystem_con' (x : BodySystemObj T) :
  (x.res k).val <+: (x.res m).val ↔ k ≤ m := by
  constructor <;> intro h
  · simpa using h.length_le
  · obtain ⟨n, rfl⟩ := le_iff_exists_add.mp h
    induction n with
    | zero => rfl
    | succ n ih =>
      trans
      · apply ih; omega
      · apply x.con
@[simp] lemma bodySystem_take_val (x : BodySystemObj T) :
  (x.res k).val.take m = (x.res (k ⊓ m)).val := by
  rw [List.prefix_iff_eq_take.mp ((bodySystem_con' x).mpr (by simp : k ⊓ m ≤ k))]
  simp only [resEq_len, List.take_eq_take_iff, inf_le_left, min_eq_left, inf_comm]
@[simp] lemma bodySystem_take (x : BodySystemObj T) :
  Tree.take m (resEq.val' (x.res k)) = resEq.val' (x.res (k ⊓ m)) := by
  ext; simp_rw [take_coe, resEq.val'_coe, bodySystem_take_val]
lemma bodySystem_take' (x : BodySystemObj T) (h : m ≤ k) :
  (x.res k).val.take m = (x.res m).val := by
  rw [bodySystem_take_val]
  exact congrArg (fun j ↦ (x.res j).val) (inf_of_le_right h)
/-- an isomorph of `bodyFunctor` that is more convenient to build levelwise -/
@[simps obj] def bodySystem : Trees ⥤ Type* where
  obj T := BodySystemObj T
  map {S T} f := TypeCat.ofHom fun x : BodySystemObj S ↦ ({
    res := fun k ↦ (resEq k).map f (x.res k)
    con := by intro _; simp_rw [resEq_map]; apply f.monotone; apply x.con
  } : BodySystemObj T)
  map_id _ := rfl
  map_comp _ _ := rfl
namespace BodySystemObj
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev toObj (x : BodySystemObj T) : bodySystem.obj T :=
  cast (by dsimp [bodySystem] : BodySystemObj T = bodySystem.obj T) x
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev ofObj (x : bodySystem.obj T) : BodySystemObj T :=
  cast (by dsimp [bodySystem] : bodySystem.obj T = BodySystemObj T) x
@[ext] lemma obj_ext {x y : bodySystem.obj T}
  (h : BodySystemObj.ofObj x = BodySystemObj.ofObj y) : x = y :=
  (Equiv.cast (by dsimp [bodySystem] : bodySystem.obj T = BodySystemObj T)).injective h
end BodySystemObj
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def bodyEquivSystemApp (T : Trees) : body T.2 ≃ BodySystemObj T where
  toFun x := {
    res := fun k ↦ ⟨x.val.take k, by simp⟩
    con := by simp
  }
  invFun x := ⟨fun n ↦ (x.res (n + 1)).val.get ⟨n, by simp⟩, by
    intro y h; suffices y = (x.res y.length).val by simp only [this, resEq_mem]
    apply List.ext_getElem (by simp); intro n hn
    rw [principalOpen_index] at h
    conv => simp [hn]; rw [← h _ hn]
    apply List.IsPrefix.getElem; rw [bodySystem_con']; omega⟩
  left_inv x := by ext n; simp [Stream'.get]
  right_inv x := by
    ext1; ext1 n; ext1; apply List.ext_getElem (by simp); intro m hm
    simp only [Set.mem_setOf_eq, resEq_len, List.get_eq_getElem, Stream'.take_get] at *
    intro _; apply List.IsPrefix.getElem
    rw [bodySystem_con']; omega
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps! -isSimp] def bodyEquivSystem : bodyFunctor ≅ bodySystem := NatIso.ofComponents
  (fun T ↦ eqToIso (by rfl : bodyFunctor.obj T = body T.2) ≪≫
    (bodyEquivSystemApp T).toIso ≪≫
    eqToIso (by dsimp [bodySystem] : BodySystemObj T = bodySystem.obj T)) (by
    intro S T f
    apply ConcreteCategory.hom_ext
    intro x
    apply BodySystemObj.obj_ext
    apply BodySystemObj.ext
    funext n
    apply resEq_ext
    convert bodyMap_restrict f x n using 1 <;> rfl)
lemma bodyEquivSystem_hom_app_res_coe (x : bodyFunctor.obj T) :
  ((BodySystemObj.ofObj (bodyEquivSystem.hom.app T x)).res k).val = x.val.take k := by
  rfl

namespace BodySystemObj
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev contains (x : BodySystemObj T) (y : List T.1) :=
  y = (x.res y.length).val
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev containsTree (x : BodySystemObj T) (y : T) :=
  y = resEq.val' (x.res y.val.length)
lemma bodySystem_contains_iff (x : BodySystemObj T) y :
  x.contains y.val ↔ x.containsTree y := by
  constructor
  · intro h; ext1; exact h
  · apply congr_arg
lemma bodySystem_contains_iff' (x : BodySystemObj T) {z} (y : ExtensionsAt z) :
  x.contains y.val' ↔ x.containsTree y.valT' := bodySystem_contains_iff x y.valT'

@[congr] --simp needs this
lemma res_val_congr (x y : BodySystemObj T) (h : x = y)
  (h' : m = n) : (x.res m).val = (y.res n).val := by
  cases h
  cases h'
  rfl
@[congr] --how can this help if it is proven with congr?
lemma res_val'_congr (x y : BodySystemObj T) (h : x = y)
  (h' : m = n) : resEq.val' (x.res m) = resEq.val' (y.res n) := by
  cases h
  cases h'
  rfl
lemma containsTree.map {x : BodySystemObj S} {y}
  (h : x.containsTree y) (f : S ⟶ T) :
  (BodySystemObj.ofObj (bodySystem.map f x.toObj)).containsTree (f y) := by
  rw [h]
  unfold BodySystemObj.containsTree BodySystemObj.ofObj BodySystemObj.toObj bodySystem
  simp [LenHom.h_length_simp]
  rfl
end BodySystemObj

@[simp] lemma IsPosition.iff_lenHom
    (p : Player) {S T : Trees} (f : S ⟶ T) x :
  IsPosition (A := no_index _) (f x).val p ↔ IsPosition x.val p := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma iff_pInv_lenHom
    (p : Player) {S T : Trees} (f : S ⟶ T) x (h : Fixing x.val.length f) :
  IsPosition (A := no_index _) (Tree.pInv f x h).val p ↔ IsPosition x.val p := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))

/-- a strategy defined only on positions up to length k -/
def ResStrategy (T : Trees) (p : Player) (k : ℕ) :=
  ∀ x : T, IsPosition x.val p → x.val.length ≤ k → ExtensionsAt x
namespace ResStrategy
@[ext] lemma ext {S S' : ResStrategy T p k} (h : ∀ x hp hl, S x hp hl = S' x hp hl) : S = S' :=
  funext (fun x ↦ funext (fun hp ↦ funext (h x hp)))
@[congr] --simp needs this
lemma eval_val'_congr' (S S' : ResStrategy T p k) (h : S = S')
  (x x' : T) (h' : x = x') hp hl :
  (S x hp hl).val' = (S' x' (by subst h'; exact hp) (by subst h'; exact hl)).val' := by
  congr!
@[congr]
lemma eval_valT'_congr' (S S' : ResStrategy T p k) (h : S = S')
  (x x' : T) (h' : x = x') hp hl :
  (S x hp hl).valT' = (S' x' (by subst h'; exact hp) (by subst h'; exact hl)).valT' := by
  congr!
@[congr]
lemma eval_val_congr' (S S' : ResStrategy T p k) (h : S = S')
  (x x' : T) (h' : x = x') hp hl :
  (S x hp hl).val = (S' x' (by subst h'; exact hp) (by subst h'; exact hl)).val := by
  cases h
  cases h'
  rfl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def res (h : m ≤ k) (S : ResStrategy T p k) : ResStrategy T p m :=
  fun x hp hl ↦ S x hp (by omega)
@[simp] lemma res_refl (S : ResStrategy T p k) : S.res le_rfl = S := rfl
@[simp] lemma res_trans (m n k) (S : ResStrategy T p k) (mn : m ≤ n) (nk : n ≤ k) :
  (S.res nk).res mn = S.res (mn.trans nk) := rfl

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def fromMap (f : S ⟶ T) (h : Tree.Fixing k f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
  (S' : ResStrategy S p k) : ResStrategy T p k := fun x hx hl ↦
    ExtensionsAt.map f (x := pInv f x) (y := x) (by simp_rw [cancel_pInv_right])
      (S' _ (by simpa only [iff_pInv_lenHom]) (by simpa only [h_length_pInv]))
@[congr] --simp needs this
lemma fromMap_congr {f g : S ⟶ T}
  (heq : f = g) (hh : Tree.Fixing k f) :
  ResStrategy.fromMap f hh =
    ResStrategy.fromMap (p := p) (f := g) (h := by subst heq; exact hh) := by
  congr! --could be generated automatically, propositional extensionality
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def fromMapInv (f : S ⟶ T) (h : Tree.Fixing (k + 1) f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
  (S' : ResStrategy T p k) : ResStrategy S p k := fun y hy hl ↦
    (@Tree.extensionsEquiv _ _ f y (h.mon (by simpa))).symm
    (S' _ (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) (by simpa only [LenHom.h_length_simp]))
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def fromMapEquiv p k (f : S ⟶ T) (h : Tree.Fixing (k + 1) f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) :
  ResStrategy S p k ≃ ResStrategy T p k where
  toFun := fromMap f
  invFun := fromMapInv f
  left_inv S' := by
    ext1 x _ hl; apply ExtensionsAt.ext_valT'
    simp_rw [fromMapInv, fromMap, extensionsEquiv_symm_val', ExtensionsAt.map_valT',
      cancel_pInv_left]
  right_inv S' := by
    ext1; apply ExtensionsAt.ext_valT'
    simp_rw [fromMap, fromMapInv, ExtensionsAt.map_valT', extensionsEquiv_symm_val',
      cancel_pInv_right]
@[simp] lemma res_fromMap {k m} (h : m ≤ k) (f : S ⟶ T) (hf : Fixing k f)
  (S' : ResStrategy S p k) : (fromMap f hf S').res h = (fromMap f) (S'.res h) := by
  ext1; apply ExtensionsAt.ext_valT'; simp [fromMap, res]
@[simp] lemma fromMap_id k (S' : ResStrategy T p k) :
  (fromMap (𝟙 T)) S' = S' := by
  ext1; apply ExtensionsAt.ext_valT'; simp [fromMap]

@[simp] lemma fromMap_comp k {S T U : Trees} (f : S ⟶ T) (g : T ⟶ U)
  (hf : Tree.Fixing k f := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
  (hg : Tree.Fixing k g := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
  (S' : ResStrategy S p k) :
  (fromMap (f ≫ g)) S' = (fromMap g hg) ((fromMap f hf) S') := by
  ext1 x _ hl; apply ExtensionsAt.ext_valT'
  simp_rw [fromMap, ExtensionsAt.map_valT', CategoryTheory.comp_apply, ← pInv_comp']
lemma fromMap_comp' k {S T U : Trees} (f : S ⟶ T) (g : T ⟶ U) --regression need
  (hf : Tree.Fixing k f) (hg : Tree.Fixing k g) (S' : ResStrategy S p k) :
  (fromMap (f ≫ g)) S' = (fromMap g hg) ((fromMap f hf) S') := fromMap_comp k f g hf hg S'
@[simp] lemma fromMap_valT' {S T : Trees}
  (f : S ⟶ T) (hf : Tree.Fixing k f) (S' : ResStrategy S p k) x hx hl :
  (fromMap f hf S' (f x) (by simp [hx]) (by simp [hl])).valT' = f (S' x hx hl).valT' := by
  ext; simp_rw [fromMap, ExtensionsAt.map_valT', cancel_pInv_left]
end ResStrategy

/-- a strategy as an inverse limit of a sequence of `ResStrategy` -/
@[ext] structure StrategySystem (T : Trees) (p : Player) where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  str : ∀ k, ResStrategy T p k
  con : ∀ k, (str (k + 1)).res (Nat.le_succ k) = str k
@[simp] lemma StrategySystem.con' (S : StrategySystem T p) (h : k ≤ m) :
  (S.str m).res h = S.str k := by
  obtain ⟨n, rfl⟩ := le_iff_exists_add.mp h
  induction n with
  | zero => rfl
  | succ n ih =>
    simp_rw [← ih (by simp), Nat.add_succ, ← (S.str (k + n + 1)).res_trans k
      (k + n) (k + n + 1) (by omega) (by omega), S.con]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def strategyEquivSystem : Strategy T.2 p ≃ StrategySystem T p where
  toFun S := {
    str := fun _ x h _ ↦ S x h
    con := fun _ ↦ rfl
  }
  invFun S x hp := S.str x.val.length x hp (by omega)
  left_inv _ := rfl
  right_inv S := by
    ext1; ext1; ext1 _ _ hl; simp_rw [← S.con' hl]; rfl

section «Section2»
variable {A : Type*} {T : tree A} {y : Stream' A}
lemma preStrategy_body (f : PreStrategy T p) : y ∈ body f.subtree
  ↔ ∃ (hy : y ∈ body T), ∀ (x : T), (hp : IsPosition x.val p) → (hb : y ∈ principalOpen x.val) →
    ⟨y.get x.val.length, by apply hy; simp [principalOpen_concat, hb]⟩ ∈ f x hp := by
  constructor <;> intro h
  · use body_mono f.subtree_sub h
    intro x _ hy; specialize h (x ++ [y.get x.val.length]) (by simp [principalOpen_concat, hy])
    apply h.2 List.prefix_rfl
  · intro x hx; have hxT := h.1 _ hx
    use hxT; intro z a hpr hpo
    replace h := h.2 ⟨_, mem_of_append (mem_of_prefix hpr hxT)⟩ hpo
    replace hx := principalOpen_mono hpr hx; rw [principalOpen_concat] at hx
    obtain ⟨hx, rfl⟩ := hx; exact h hx
lemma strategy_body (f : Strategy T p) : y ∈ body f.pre.subtree ↔ y ∈ body T ∧
  ∀ (x : T), (hp : IsPosition x.val p) → y ∈ principalOpen x.val →
  y.get x.val.length = (f x hp).val := by
  rw [preStrategy_body]
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, ?_⟩
    intro x hp hx
    exact congrArg Subtype.val (h x hp hx)
  · rintro ⟨hy, h⟩
    refine ⟨hy, ?_⟩
    intro x hp hx
    apply Subtype.ext
    exact h x hp hx
end «Section2»
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def consistent (x : bodySystem.obj T) (S : StrategySystem T p) :=
  ∀ (y : T), (hp : IsPosition y.val p) → (BodySystemObj.ofObj x).contains y.val
  → (BodySystemObj.ofObj x).contains (S.str y.val.length y hp le_rfl).val'
lemma mem_principalOpen_iff_bodySystem_contains {T : Trees} (x : List T.1) (y : body T.2) :
  y.val ∈ principalOpen x ↔
    (BodySystemObj.ofObj (bodyEquivSystem.hom.app _ y)).contains x := by
  constructor <;> intro h
  · apply List.ext_getElem?; intro n; rw [principalOpen_iff_restrict] at h
    simp_rw [bodyEquivSystem_hom_app_res_coe, ← h]
  · rw [h]; simp_rw [bodyEquivSystem_hom_app_res_coe, extend_sub]
lemma bodyEquivSystem_strat {x} (S : StrategySystem T p) :
  x.val ∈ body (strategyEquivSystem.symm S).pre.subtree
  ↔ consistent (bodyEquivSystem.hom.app _ x) S := by
  simp only [strategy_body, Subtype.coe_prop, true_and, consistent]
  -- `congr!` needs the quantified form exposed here.
  change (∀ x : T, _) ↔ _
  congr! with y _ hc
  · apply mem_principalOpen_iff_bodySystem_contains
  · rw [← mem_principalOpen_iff_bodySystem_contains, ExtensionsAt.val', principalOpen_concat]
    simp only [(mem_principalOpen_iff_bodySystem_contains y.val x).mpr hc, true_and]
    rfl
lemma bodyEquivSystem_strat' {x} (S : StrategySystem T p) :
  (bodyEquivSystem.inv.app _ x).val ∈ body (strategyEquivSystem.symm S).pre.subtree
  ↔ consistent x S := by
  rw [bodyEquivSystem_strat]
  have hpoint : (bodyEquivSystem.hom.app T) ((bodyEquivSystem.inv.app T) x) = x := by
    change ((bodyEquivSystem.inv.app T ≫ bodyEquivSystem.hom.app T) x) = x
    rw [← NatTrans.comp_app]
    rw [bodyEquivSystem.inv_hom_id]
    rfl
  rw [hpoint]
lemma bodyEquivSystem_strat'' {x} (S : Strategy T.2 p) :
  x.val ∈ body S.pre.subtree
  ↔ consistent (bodyEquivSystem.hom.app T x) (strategyEquivSystem S) := by
  exact bodyEquivSystem_strat (x := x) (strategyEquivSystem S)
end «Section1»
end GaleStewartGame

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.Covering. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.Covering

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame
open CategoryTheory
open Descriptive Tree Stream'.Discrete

noncomputable section «Section1»
variable {k m n : ℕ} {p : Player}
namespace Covering
/-- a tree that is pruned and nonempty as required for determinacy -/
def PTrees := Σ' (T : Trees), IsPruned T.2 ∧ [] ∈ T.2
@[simp] lemma pTrees_isPruned (T : PTrees) : IsPruned T.1.2 := T.2.1
@[simp] lemma pTrees_ne (T : PTrees) : [] ∈ T.1.2 := T.2.2
end Covering
namespace ResStrategy
variable {T : Covering.PTrees} (S : ResStrategy T.1 p k)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def chooseSucc : ResStrategy T.1 p m :=
  fun x hp _ ↦ if h' : x.val.length ≤ k then S x hp h' else Classical.choice (T.2.1 x)
@[simp] lemma res_chooseSucc (h : k ≤ m) : S.chooseSucc.res h = S := by
  ext _ _ hl; simp [chooseSucc, res, hl]
lemma res_surjective (h : m ≤ k) : (res h (T := T.1) (p := p)).Surjective :=
  fun S ↦ ⟨_, S.res_chooseSucc h⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def chooseSystem : StrategySystem T.1 p where
  str k := S.chooseSucc
  con k := by ext x; simp [chooseSucc, res]
lemma chooseSystem_self : S.chooseSystem.str k = S := by ext _ _ hl; simp [chooseSucc, hl]
lemma str_surjective : (fun (S : StrategySystem T.1 p) ↦ S.str k).Surjective :=
  fun S ↦ ⟨_, S.chooseSystem_self⟩
end ResStrategy
namespace Covering
/-- Auxiliary declaration for the Borel determinacy formalization. -/
structure PTreesS where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  tree : PTrees
/-- a map of strategies whose output on the first k levels only depends on
  the input on the first k levels -/
@[ext] structure LvlStratHom (T U : PTreesS) where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  toFun : ∀ p k, ResStrategy T.tree.1 p k → ResStrategy U.tree.1 p k
  con : ∀ p {k m} (h : m ≤ k) S, (toFun p k S).res h = toFun p m (S.res h)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def LvlStratHom.id (T : PTreesS) : LvlStratHom T T where
  toFun p k := _root_.id
  con := by simp
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def LvlStratHom.comp {T U V : PTreesS} (g : LvlStratHom U V) (f : LvlStratHom T U) :
  LvlStratHom T V where
  toFun p k := g.toFun p k ∘ f.toFun p k
  con := by simp [g.con, f.con]
instance : Category PTreesS where
  Hom := LvlStratHom
  id := LvlStratHom.id
  comp f g := LvlStratHom.comp g f
@[simp] lemma LvlStratHom.id_toFun (T : PTreesS) :
  LvlStratHom.toFun (𝟙 T) p k = _root_.id := rfl
@[simp] lemma LvlStratHom.comp_toFun {T U V : PTreesS} (f : T ⟶ U) (g : U ⟶ V) :
  LvlStratHom.toFun (f ≫ g) p k = LvlStratHom.toFun g p k ∘ LvlStratHom.toFun f p k := rfl
@[ext] lemma LvlStratHom.ext' {T U : PTreesS} {f g : T ⟶ U} (h : f.toFun = g.toFun) : f = g :=
  LvlStratHom.ext h
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def LvlStratHom.system (p : Player) : PTreesS ⥤ Type where
  obj T := StrategySystem T.tree.1 p
  map {T U} f := TypeCat.ofHom fun S : StrategySystem T.tree.1 p ↦ ({
    str := fun k ↦ f.toFun p k (S.str k),
    con := by simp [f.con]
  } : StrategySystem U.tree.1 p)
  map_id _ := rfl
  map_comp _ _ := rfl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev LvlStratHom.systemToObj {T : PTreesS} (S : StrategySystem T.tree.1 p) :
    (LvlStratHom.system p).obj T :=
  cast (by dsimp [LvlStratHom.system] :
    StrategySystem T.tree.1 p = (LvlStratHom.system p).obj T) S
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev LvlStratHom.systemOfObj {T : PTreesS} (S : (LvlStratHom.system p).obj T) :
    StrategySystem T.tree.1 p :=
  cast (by dsimp [LvlStratHom.system] :
    (LvlStratHom.system p).obj T = StrategySystem T.tree.1 p) S
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def LvlStratHom.global (p : Player) : PTreesS ⥤ Type where
  obj T := Strategy T.tree.1.2 p
  map {T U} f := TypeCat.ofHom fun S : Strategy T.tree.1.2 p ↦
    strategyEquivSystem.symm
      (LvlStratHom.systemOfObj
        (ConcreteCategory.hom ((system p).map f)
          (LvlStratHom.systemToObj (strategyEquivSystem S))))
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro S
    apply strategyEquivSystem.injective
    simp [LvlStratHom.systemToObj, LvlStratHom.systemOfObj]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev LvlStratHom.globalToObj {T : PTreesS} (S : Strategy T.tree.1.2 p) :
    (LvlStratHom.global p).obj T :=
  cast (by dsimp [LvlStratHom.global] :
    Strategy T.tree.1.2 p = (LvlStratHom.global p).obj T) S
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev LvlStratHom.globalOfObj {T : PTreesS} (S : (LvlStratHom.global p).obj T) :
    Strategy T.tree.1.2 p :=
  cast (by dsimp [LvlStratHom.global] :
    (LvlStratHom.global p).obj T = Strategy T.tree.1.2 p) S

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def bodyLiftExists {T U : PTrees} (toHom : T.1 ⟶ U.1) (str : PTreesS.mk T ⟶ PTreesS.mk U) :=
  ∀ {p : Player} {S : Strategy T.1.2 p}
  (y : body (LvlStratHom.globalOfObj
    (ConcreteCategory.hom ((LvlStratHom.global p).map str)
      (LvlStratHom.globalToObj S))).pre.subtree),
  ∃ x : body S.pre.subtree,
    (Tree.bodyFunctor.map toHom ⟨x, body_mono S.pre.subtree_sub x.prop⟩).val
    = y.val
lemma bodyLiftExists_iff_system
  {T U : PTrees} (toHom : T.1 ⟶ U.1) (str : PTreesS.mk T ⟶ PTreesS.mk U) :
  bodyLiftExists toHom str ↔ ∀ {p : Player} {S : StrategySystem T.1 p}
  (y : bodySystem.obj U.1),
  consistent y (LvlStratHom.systemOfObj
    (ConcreteCategory.hom ((LvlStratHom.system p).map str)
      (LvlStratHom.systemToObj S))) →
  ∃ x : bodySystem.obj T.1, consistent x S ∧ bodySystem.map toHom x = y := by
  constructor <;> intro h p S y
  · intro yc; obtain ⟨S, rfl⟩ := strategyEquivSystem.surjective S
    rw [← bodyEquivSystem_strat'] at yc; obtain ⟨x, hx⟩ := h ⟨_, yc⟩
    use bodyEquivSystem.hom.app _ ⟨x.val, body_mono S.pre.subtree_sub x.prop⟩
    constructor
    · exact (bodyEquivSystem_strat _).mp x.prop
    apply ((isIso_iff_bijective (bodyEquivSystem.inv.app _)).mp inferInstance).1
    rw [← naturality_apply_types]
    rw [Iso.hom_inv_id_app_apply]
    apply Subtype.ext
    exact hx
  · let y' : Tree.bodyFunctor.obj U.1 := ⟨y.val, body_mono (PreStrategy.subtree_sub _) y.prop⟩
    obtain ⟨x, ⟨hxc, hxe⟩⟩ := h
      (bodyEquivSystem.hom.app _ y') <| (bodyEquivSystem_strat _).mp y.prop
    have hmem : (bodyEquivSystem.inv.app T.1 x).val ∈ body S.pre.subtree := by
      simpa [LvlStratHom.globalToObj] using
        (bodyEquivSystem_strat' (T := T.1) (S := strategyEquivSystem S)).mpr hxc
    use ⟨(bodyEquivSystem.inv.app T.1 x).val, hmem⟩
    have hmap : (bodyFunctor.map toHom) (bodyEquivSystem.inv.app T.1 x) = y' := by
      apply ((isIso_iff_bijective (bodyEquivSystem.hom.app U.1)).mp inferInstance).1
      rw [naturality_apply_types]
      have hpoint : (bodyEquivSystem.hom.app T.1) ((bodyEquivSystem.inv.app T.1) x) = x := by
        change ((bodyEquivSystem.inv.app T.1 ≫ bodyEquivSystem.hom.app T.1) x) = x
        rw [← NatTrans.comp_app]
        rw [bodyEquivSystem.inv_hom_id]
        rfl
      rw [hpoint]
      exact hxe
    simpa [y'] using congrArg Subtype.val hmap

end Covering
/-- a covering used in the proof of Borel determinacy, given by a length preserving map of nodes
and a map of strategies and satisfying a lifting condition on plays consistent with the
strategy -/
@[ext (flat := false)] structure Covering (T U : Covering.PTrees) where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  toHom : T.1 ⟶ U.1
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  str : Covering.PTreesS.mk T ⟶ Covering.PTreesS.mk U
  h_body : Covering.bodyLiftExists toHom str
namespace Covering
instance : Category PTrees where
  Hom := Covering
  id T := ⟨𝟙 T.1, LvlStratHom.id _, fun {p} {S} y ↦ ⟨y, by
    exact congrArg Subtype.val
      (bodyFunctor.map_id_apply T.1 ⟨y.val, body_mono S.pre.subtree_sub y.prop⟩)⟩⟩
  comp f g := ⟨f.toHom ≫ g.toHom, f.str ≫ g.str, fun {p} {S} x ↦ by as_aux_lemma =>
    obtain ⟨y, hy⟩ := g.h_body (S :=
      LvlStratHom.globalOfObj
        (ConcreteCategory.hom ((LvlStratHom.global p).map f.str)
          (LvlStratHom.globalToObj S))) (cast (by simp) x)
    obtain ⟨z, hz⟩ := f.h_body y
    use z
    have hy' :
        ((ConcreteCategory.hom (bodyFunctor.map g.toHom))
          ⟨↑y, body_mono (PreStrategy.subtree_sub _) y.prop⟩).val = x.val := by
      simpa using hy
    rw [← hy']
    have hybody :
        (bodyFunctor.map f.toHom) ⟨↑z, body_mono S.pre.subtree_sub z.prop⟩ =
          ⟨↑y, body_mono (PreStrategy.subtree_sub _) y.prop⟩ :=
      Subtype.ext hz
    rw [← hybody]
    rw [Functor.map_comp_apply]⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def PTreeForget : PTrees ⥤ Trees where
  obj T := T.1
  map f := f.toHom
@[simp, mfld_simps] lemma id_covering_toHom (T : PTrees) :
  Covering.toHom (𝟙 T) = 𝟙 _ := rfl
@[simp] lemma id_covering_str (T : PTrees) :
  Covering.str (𝟙 T) = 𝟙 _ := rfl
@[simp, mfld_simps] lemma comp_covering_toHom {T U V : PTrees} (f : T ⟶ U) (g : U ⟶ V) :
  (f ≫ g).toHom = f.toHom ≫ g.toHom := rfl
@[simp] lemma comp_covering_str {T U V : PTrees} (f : T ⟶ U) (g : U ⟶ V) :
  (f ≫ g).str = f.str ≫ g.str := rfl
lemma comp_covering_str_apply (S T U : PTrees) (f : S ⟶ T) (g : T ⟶ U) A :
  (f ≫ g).str.toFun p k A = g.str.toFun p k (f.str.toFun p k A) := by dsimp
@[ext] lemma ext' {T U : PTrees} {f g : T ⟶ U} (h1 : f.toHom = g.toHom)
  (h2 : f.str = g.str) : f = g := Covering.ext h1 h2

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Fixing k {T U : PTrees} (f : T ⟶ U) :=
  ∃ _ : Tree.Fixing k f.toHom, ∀ p, f.str.toFun p k = ResStrategy.fromMap f.toHom
@[simp] lemma fixing_id k T : Fixing k (𝟙 T) := by
  use (by (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))); intros; ext; simp
lemma fixing_comp k {T U V : PTrees} (f : T ⟶ U) (g : U ⟶ V)
  (hf : Fixing k f) (hg : Fixing k g) : Fixing k (f ≫ g) := by
  have _ := hf.1; have _ := hg.1
  use (by simp_rw [comp_covering_toHom]; infer_instance)
  intros; ext; simp [hf.2, hg.2]
lemma fixing_snd_mon {k m} (hm : k ≤ m) {T U : PTrees} (f : T ⟶ U)
  (h : Fixing m f) (p : Player) :
  f.str.toFun p k = ResStrategy.fromMap (f := f.toHom) (h := h.1.mon hm) := by
  ext S'; obtain ⟨S', rfl⟩ := ResStrategy.res_surjective hm S'
  have hs := by simpa using congr_arg (ResStrategy.res hm) (congr_fun (h.2 p) S')
  rw [← hs, f.str.con]
lemma fixing_mon {S T} (f : S ⟶ T) (h : Fixing k f) (hn : n ≤ k) :
  Fixing n f := ⟨h.1.mon hn, fun _ ↦ fixing_snd_mon hn _ h _⟩

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Games := Σ' (A : Type*) (G : Game A), IsPruned G.tree ∧ [] ∈ G.tree
@[simp] lemma games_isPruned (G : Games) : IsPruned G.2.1.tree := G.2.2.1
@[simp] lemma games_ne (G : Games) : [] ∈ G.2.1.tree := G.2.2.2
instance (G : Games) : TopologicalSpace G.1 := ⊥
instance (G : Games) : DiscreteTopology G.1 where eq_bot := rfl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev Games.tree (G : Games) : PTrees := ⟨⟨G.1, G.2.1.tree⟩, G.2.2⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[ext] structure Games.Covering (G' : Games) (G : Games) extends
  GaleStewartGame.Covering G'.tree G.tree where
  hpre : (Tree.bodyFunctor.map toHom)⁻¹' (G.2.1.payoff) = G'.2.1.payoff
lemma covering_hpre_pl {G' G} (f : Games.Covering G' G) (p : Player) :
  (Tree.bodyFunctor.map f.toHom)⁻¹' (p.payoff G.2.1) = p.payoff G'.2.1 := by
  cases p
  · simpa using f.hpre
  · exact congrArg (fun s => sᶜ) f.hpre
lemma covering_winning {G' G} (f : Games.Covering G' G) {p : Player}
  {S : Strategy G'.tree.1.2 p} (h : S.pre.IsWinning) :
  (LvlStratHom.globalOfObj
    (ConcreteCategory.hom ((LvlStratHom.global p).map f.str)
      (LvlStratHom.globalToObj S))).pre.IsWinning := by
  intro y hy; obtain ⟨x, rfl⟩ := f.h_body ⟨y, hy⟩
  obtain ⟨xg, hxg, hxval⟩ := h x.prop
  have hxg' : ⟨x.val, body_mono S.pre.subtree_sub x.prop⟩ ∈ p.payoff G'.2.1 := by
    have hxeq : xg = ⟨x.val, body_mono S.pre.subtree_sub x.prop⟩ := Subtype.ext hxval
    rwa [← hxeq]
  have hxpre :
      (Tree.bodyFunctor.map f.toHom) ⟨x.val, body_mono S.pre.subtree_sub x.prop⟩ ∈
        p.payoff G.2.1 := by
    change ⟨x.val, body_mono S.pre.subtree_sub x.prop⟩ ∈
      (Tree.bodyFunctor.map f.toHom)⁻¹' p.payoff G.2.1
    rw [covering_hpre_pl f p]
    exact hxg'
  exact ⟨(Tree.bodyFunctor.map f.toHom) ⟨x.val, body_mono S.pre.subtree_sub x.prop⟩,
    hxpre, rfl⟩

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Games.IsUnravelable G := ∀ k, ∃ (G' : Games) (f : Games.Covering G' G),
  Fixing k f.toCovering ∧ IsClopen G'.2.1.payoff
lemma Games.IsUnravelable.isDetermined {G : Games} (h : G.IsUnravelable) :
  G.2.1.IsDetermined :=
  let ⟨_, f, _, h⟩ := h 0
  let ⟨p, s, hw⟩ := Game.gale_stewart h.1 (games_isPruned _)
  ⟨p, ⟨LvlStratHom.globalOfObj
    (ConcreteCategory.hom ((LvlStratHom.global p).map f.str)
      (LvlStratHom.globalToObj s)), covering_winning f hw⟩⟩

end Covering
end «Section1»
end GaleStewartGame

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.CoveringClosedGame. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.CoveringClosedGame

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame.BorelDet
open Stream'.Discrete Descriptive Tree
open CategoryTheory
noncomputable section «Section1»

variable {A : Type*}
/-- Auxiliary declaration for the Borel determinacy formalization. -/
structure Hyp (G : Game A) (k : ℕ) where
  closed : IsClosed G.payoff
  pruned : IsPruned G.tree
  nonempty : [] ∈ G.tree
variable {G : Game A} {k : ℕ} (hyp : Hyp G k)
--the second component is the residual tree of valid extensions
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def upA (hyp : Hyp G k) :=
  let _ : IsClosed G.payoff := hyp.closed
  A × tree A
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev A' {A : Type*} {G : Game A} {k : ℕ} {hyp : Hyp G k} := upA hyp
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def getTree' (hyp : Hyp G k) (x : List (upA hyp)) := match x.getLast? with
  | none => G.tree
  | some a => a.2
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev getTree {A : Type*} {G : Game A} {k : ℕ} {hyp : Hyp G k} (x : List A') :=
  getTree' hyp x
variable {hyp}
@[simp] lemma getTree_nil : getTree' hyp ([] : List (upA hyp)) = G.tree := rfl
@[simp] lemma getTree_concat x (a : upA hyp) : getTree' hyp (x ++ [a]) = a.2 := by
  simp [getTree']

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def LosingCondition (x : List (upA hyp)) (h : x.length = 2 * k + 2) :=
  body (pullSub (getTree' hyp x) (x.map Prod.fst)) ∩ G.payoff = ∅ ∧
  ∃ y : subAt (getTree' hyp (x.take (2 * k + 1))) [x[2 * k + 1].1],
    getTree' hyp x = pullSub (subAt G.tree (x.map Prod.fst ++ y)) y
lemma LosingCondition.concat {x : List (upA hyp)} {a h} :
  LosingCondition (x ++ [a]) h ↔
  body (pullSub a.2 (x.map Prod.fst ++ [a.1])) ∩ G.payoff = ∅ ∧
  ∃ y : subAt (getTree' hyp x) [a.1], a.2
  = pullSub (subAt G.tree (x.map Prod.fst ++ a.1 :: y)) y := by
  have hxlen : x.length = 2 * k + 1 := by simpa using h
  have hmap : List.map Prod.fst (x ++ [a]) = x.map Prod.fst ++ [a.1] := by
    exact List.map_append (f := Prod.fst) (l₁ := x) (l₂ := [a])
  unfold LosingCondition
  simp [hxlen, hmap, Stream'.cons_append_stream, List.append_assoc]
lemma LosingCondition.of_concat {x : List (upA hyp)} {a h} (H : LosingCondition (x ++ [a]) h) :
  ∃ y : subAt (getTree' hyp x) [a.1], a.2
  = pullSub (subAt G.tree (x.map Prod.fst ++ a.1 :: y)) y := (concat.mp H).2
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def WinningCondition (x : List (upA hyp)) (h : x.length = 2 * k + 2) :=
  body (pullSub (getTree' hyp x) (x.map Prod.fst)) ⊆ G.payoff ∧
  ∃ S' : QuasiStrategy (subAt (getTree' hyp (x.take (2 * k + 1))) [x[2 * k + 1].1])
    Player.one, getTree' hyp x = S'.1.subtree
lemma cast_subtree {A} {T T' : tree A} {p p'} (hT : T = T') (hp : p = p') (S : QuasiStrategy T p) :
  (cast (by rw [hT, hp]) S : QuasiStrategy T' p').1.subtree = S.1.subtree := by subst hT hp; rfl
lemma WinningCondition.concat {x : List (upA hyp)} {a h} :
  WinningCondition (x ++ [a]) h ↔
  body (pullSub a.2 (x.map Prod.fst ++ [a.1])) ⊆ G.payoff ∧
  ∃ S' : QuasiStrategy (subAt (getTree' hyp x) [a.1]) Player.one, a.2
  = S'.1.subtree := by
  have hxlen : x.length = 2 * k + 1 := by simpa using h
  have hmap : List.map Prod.fst (x ++ [a]) = x.map Prod.fst ++ [a.1] := by
    exact List.map_append (f := Prod.fst) (l₁ := x) (l₂ := [a])
  unfold WinningCondition
  conv => simp [hmap, Stream'.cons_append_stream]
  intro _
  constructor <;> (
    intro ⟨S, he⟩; use cast (by simp [hxlen]) S
    rw [cast_subtree (by simp [hxlen]) rfl]; simpa)
lemma WinningCondition.of_concat {x : List (upA hyp)} {a h} (H : WinningCondition (x ++ [a]) h) :
  ∃ S' : QuasiStrategy (subAt (getTree' hyp x) [a.1]) Player.one, a.2
  = S'.1.subtree := (concat.mp H).2

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def ValidExt (x : List (upA hyp)) (a : upA hyp) := [a.1] ∈ getTree' hyp x ∧
  if x.length = 2 * k then
    ∃ S : QuasiStrategy (subAt (getTree' hyp x) [a.1]) Player.one, a.2 = S.1.subtree
  else if h : x.length = 2 * k + 1 then
    LosingCondition (x ++ [a]) (by simpa) ∨ WinningCondition (x ++ [a]) (by simpa)
  else a.2 = subAt (getTree' hyp x) [a.1]
@[simp] lemma validExt_zero {x : List (upA hyp)} {a : upA hyp} (h : x.length = 2 * k) :
  ValidExt x a ↔ [a.1] ∈ getTree' hyp x ∧
  ∃ S : QuasiStrategy (subAt (getTree' hyp x) [a.1]) Player.one, a.2 = S.1.subtree := by
  simp [ValidExt, h]
@[simp] lemma validExt_one {x : List (upA hyp)} {a : upA hyp} (h : x.length = 2 * k + 1) :
  ValidExt x a ↔ [a.1] ∈ getTree' hyp x ∧
 (LosingCondition (x ++ [a]) (by simpa) ∨ WinningCondition (x ++ [a]) (by simpa)) := by
  simp [ValidExt, h]
@[simp] lemma validExt_short {x : List (upA hyp)} {a : upA hyp} (h : x.length < 2 * k) :
  ValidExt x a ↔ [a.1] ∈ getTree' hyp x ∧ a.2 = subAt (getTree' hyp x) [a.1] := by
  unfold ValidExt; split_ifs <;> (try omega); simp
@[simp] lemma validExt_long {x : List (upA hyp)} {a : upA hyp} (h : 2 * k + 2 ≤ x.length) :
  ValidExt x a ↔ [a.1] ∈ getTree' hyp x ∧ a.2 = subAt (getTree' hyp x) [a.1] := by
  unfold ValidExt; split_ifs <;> (try omega); simp

variable (hyp)
/-- the tree of the unraveled game of a closed game -/
def gameTree : tree (upA hyp) where
  val := {x | List.reverseRecOn x True (fun x a hx ↦ hx ∧ ValidExt x a)}
  property _ := by simp; tauto
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def oldAsTrees (hyp : Hyp G k) : Trees :=
  let _ : IsClosed G.payoff := hyp.closed
  ⟨A, G.tree⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def gameAsTrees (hyp : Hyp G k) : Trees := ⟨upA hyp, gameTree hyp⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev T {A : Type*} {G : Game A} : tree A := G.tree
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev T' {A : Type*} {G : Game A} {k : ℕ} {hyp : Hyp G k} : tree (upA hyp) := gameTree hyp
variable {hyp}
lemma gameTree_ne : [] ∈ gameTree hyp := by simp [gameTree]
@[simp] lemma gameTree_concat (x : List (upA hyp)) (a : upA hyp) :
  x ++ [a] ∈ gameTree hyp ↔ x ∈ gameTree hyp ∧ ValidExt x a := by simp [gameTree]
lemma getTree_sub (x : gameTree hyp) :
  getTree' hyp x.val ≤ subAt G.tree (x.val.map Prod.fst) := by
  have ⟨x, h⟩ := x
  induction x using List.reverseRecOn with
  | nil =>
    intro y hy
    exact hy
  | append_singleton x a ih =>
    conv at h => simp
    conv => simp
    have hmap : List.map Prod.fst (x ++ [a]) = x.map Prod.fst ++ [a.1] := by
      exact List.map_append (f := Prod.fst) (l₁ := x) (l₂ := [a])
    obtain ⟨h, ⟨_, h2⟩⟩ := h; split_ifs at h2
    · obtain ⟨S, h2⟩ := h2; rw [hmap, h2, ← subAt_append]; apply le_trans S.1.subtree_sub
      gcongr; exact ih h
    · rcases h2 with h2 | h2
      · obtain ⟨y, h2⟩ := h2.of_concat; rw [hmap, h2, List.append_cons, ← subAt_append]
        apply pullSub_subAt
      · obtain ⟨S', h2⟩ := h2.of_concat; rw [hmap, h2, ← subAt_append]
        apply le_trans S'.1.subtree_sub
        gcongr; exact ih h
    · rw [hmap, h2, ← subAt_append]; gcongr; exact ih h
lemma getTree_ne_and_pruned (x : gameTree hyp) :
  [] ∈ getTree' hyp x.val ∧ IsPruned (getTree' hyp x.val) := by
  have ⟨x, h⟩ := x
  induction x using List.reverseRecOn with
  | nil => exact ⟨hyp.nonempty, hyp.pruned⟩
  | append_singleton x a ih =>
    conv at h => simp
    conv => simp
    obtain ⟨h, ⟨h1, h2⟩⟩ := h; split_ifs at h2
    · obtain ⟨S, h2⟩ := h2; simpa [h2, h1] using S.subtree_isPruned ((ih h).2.sub _)
    · rcases h2 with h2 | h2
      · obtain ⟨⟨y, hy⟩, h2⟩ := h2.of_concat
        simpa [h2] using ⟨getTree_sub ⟨x, h⟩ hy, (hyp.pruned.sub _).pullSub y⟩
      · obtain ⟨S', h2⟩ := h2.of_concat; simpa [h2, h1] using S'.subtree_isPruned ((ih h).2.sub _)
    · simp [h2, h1, IsPruned.sub, ih h]

section «Section2»
variable {x : gameTree hyp} {h : x.val.length = 2 * k + 2}
namespace LosingCondition
variable (H : LosingCondition x.val h)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def y : getTree' hyp x.val where
  val := H.2.choose.val
  property := by
    obtain ⟨x, hx⟩ := x
    rcases x.eq_nil_or_concat' with rfl | ⟨xs, a, rfl⟩
    · change 0 = 2 * k + 2 at h
      have hzero : 0 = 2 * k + 2 := h
      omega
    · conv at h => simp
      conv => lhs; rw [H.2.choose_spec]
      rw [mem_pullSub_self]
      have hmap : List.map Prod.fst (xs ++ [a]) = xs.map Prod.fst ++ [a.1] := by
        exact List.map_append (f := Prod.fst) (l₁ := xs) (l₂ := [a])
      have hy : a.1 :: H.2.choose.val ∈ getTree' hyp xs := by
        simpa [h] using H.2.choose.prop
      simpa [subAt, hmap, List.append_assoc] using getTree_sub ⟨xs, mem_of_append hx⟩ hy
lemma y_spec : getTree' hyp x.val
  = pullSub (subAt G.tree (x.val.map Prod.fst ++ H.y.val)) H.y.val := H.2.choose_spec
end LosingCondition
namespace WinningCondition
variable (H : WinningCondition x.val h)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def S : QuasiStrategy (subAt (getTree' hyp (x.val.take (2 * k + 1)))
  [x.val[2 * k + 1].1]) Player.one := H.2.choose
lemma S_spec : getTree' hyp x.val = H.S.1.subtree := H.2.choose_spec
end WinningCondition

variable (x h) in
lemma lose_or_win : LosingCondition x.val h ∨ WinningCondition x.val h := by
  let ⟨x, hx⟩ := x; rcases x.eq_nil_or_concat' with rfl | ⟨_, _, rfl⟩ <;> simp at h
  simp [gameTree, h] at hx; tauto
@[simp] lemma not_winning : ¬ WinningCondition x.val h ↔ LosingCondition x.val h := by
  constructor
  · have := lose_or_win x h; tauto
  · intro ⟨H, _⟩ ⟨H', _⟩
    rw [← Set.inter_eq_left, H, Eq.comm, ← Set.not_nonempty_iff_eq_empty,
      IsPruned.body_ne_iff_ne] at H'
    · apply H'; simp only [pullSub_ne]; exact (getTree_ne_and_pruned x).1
    · apply IsPruned.pullSub; exact (getTree_ne_and_pruned x).2
@[simp] lemma not_losing : ¬ LosingCondition x.val h ↔ WinningCondition x.val h := by
  rw [← not_iff_not, not_not, not_winning]
end «Section2»

variable (hyp)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def treeHom : gameAsTrees hyp ⟶ oldAsTrees hyp where
  toFun x := ⟨x.val.map Prod.fst, by
    have h : [] ∈ subAt _ _ := getTree_sub x (getTree_ne_and_pruned x).1
    change x.val.map Prod.fst ∈ G.tree
    simpa [subAt] using h⟩
  monotone' _ _ h := h.map Prod.fst
  h_length := fun x ↦ by
    exact List.length_map (f := Prod.fst) (as := x.val)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev π {A : Type*} {G : Game A} {k : ℕ} {hyp : Hyp G k} :
    gameAsTrees hyp ⟶ oldAsTrees hyp :=
  treeHom hyp
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def pInvTreeHomMap (hyp : Hyp G k) (x : List A) : List (upA hyp) :=
  x.zipInitsMap (fun a y ↦ (a, (G.residual y).tree))
variable {hyp}
lemma treeHom_val x : (treeHom hyp x).val = x.val.map Prod.fst := by
  change (⟨x.val.map Prod.fst, _⟩ : G.tree).val = x.val.map Prod.fst
  rfl
lemma treeHom_body (x : body (gameTree hyp)) :
  ((bodyFunctor.map (treeHom hyp)) x).val = x.val.map Prod.fst := by
  ext n
  rw [bodyMap_spec_res']
  change (List.map Prod.fst (Stream'.take (n + 1) (x : Stream' (upA hyp))))[n] =
    (Stream'.map Prod.fst (x : Stream' (upA hyp))).get n
  simp
lemma T'_snd_small' (x : gameTree hyp) (h : x.val.length ≤ 2 * k) :
  getTree' hyp x.val = subAt G.tree (x.val.map Prod.fst) := by
  have ⟨x, hx⟩ := x
  induction x using List.reverseRecOn with
  | nil => ext y; rfl
  | append_singleton x a ih =>
    conv at h => simp
    conv at hx => simp
    conv => simp
    rw [validExt_short h] at hx
    have hmap : List.map Prod.fst (x ++ [a]) = x.map Prod.fst ++ [a.1] := by
      exact List.map_append (f := Prod.fst) (l₁ := x) (l₂ := [a])
    rw [hmap, hx.2.2, ih hx.1 h.le, subAt_append]
lemma T'_snd_small {x a} (h : x ++ [a] ∈ gameTree hyp) (h' : x.length < 2 * k) :
  a.2 = (G.residual (x.map Prod.fst ++ [a.1])).tree := by
  have hmap : List.map Prod.fst (x ++ [a]) = x.map Prod.fst ++ [a.1] := by
    exact List.map_append (f := Prod.fst) (l₁ := x) (l₂ := [a])
  simpa [Game.residual_tree, hmap] using T'_snd_small' ⟨_, h⟩ (by simpa using h')
@[simp] lemma pInvTreeHomMap_nil : pInvTreeHomMap hyp [] = [] := by simp [pInvTreeHomMap]
@[simp] lemma pInvTreeHomMap_concat (x : List A) (a : A) :
  pInvTreeHomMap hyp (x ++ [a])
  = pInvTreeHomMap hyp x ++ [⟨a, (G.residual (x ++ [a])).tree⟩] := by simp [pInvTreeHomMap]
@[simp, mfld_simps] lemma pInvTreeHomMap_len (x : List A) :
  (pInvTreeHomMap hyp x).length = x.length := by simp [pInvTreeHomMap]
@[simp] lemma getTree_pInvTreeHomMap (x : List A) :
  getTree' hyp (pInvTreeHomMap hyp x) = (G.residual x).tree := by
  rcases x.eq_nil_or_concat with rfl | ⟨_, _, rfl⟩ <;> simp
variable (hyp)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def pInvTreeHom : (Tree.res (2 * k)).obj ⟨_, G.tree⟩ ⟶
    (Tree.res (2 * k)).obj ⟨_, gameTree hyp⟩ where
  toFun x := ⟨pInvTreeHomMap hyp x.val, by
    have ⟨x, h⟩ := x
    induction x using List.reverseRecOn with
    | nil =>
      change pInvTreeHomMap hyp ([] : List A) ∈ ↑((res (2 * k)).obj ⟨upA hyp, gameTree hyp⟩).snd
      rw [pInvTreeHomMap_nil]
      exact ⟨gameTree_ne, by simp⟩
    | append_singleton x a ih =>
      specialize ih (mem_of_append h)
      simp only at ih ⊢
      have hxlt : x.length < 2 * k := by
        have hxlen : (x ++ [a]).length = x.length + 1 := by
          simp only [List.length_append, List.length_singleton]
        have hxle : x.length + 1 ≤ 2 * k := by
          rw [← hxlen]
          exact h.2
        exact Nat.lt_of_succ_le hxle
      constructor
      · have hconcat := pInvTreeHomMap_concat (hyp := hyp) (x := x) (a := a)
        have hvalid : ValidExt (pInvTreeHomMap hyp x) ⟨a, (G.residual (x ++ [a])).tree⟩ := by
          have hplen : (pInvTreeHomMap hyp x).length < 2 * k := by
            rw [pInvTreeHomMap_len]
            exact hxlt
          rw [validExt_short hplen]
          constructor
          · rw [getTree_pInvTreeHomMap, Game.residual_tree]
            change x ++ [a] ∈ G.tree
            exact h.1
          · simp [getTree_pInvTreeHomMap, Game.residual_tree, subAt_append]
            rfl
        have hmem : pInvTreeHomMap hyp x ++ [⟨a, (G.residual (x ++ [a])).tree⟩] ∈
            gameTree hyp :=
          (gameTree_concat (pInvTreeHomMap hyp x)
            ⟨a, (G.residual (x ++ [a])).tree⟩).mpr ⟨ih.1, hvalid⟩
        exact hconcat.symm ▸ hmem
      · have hlen := h.2
        simpa [pInvTreeHomMap_len] using hlen⟩
  monotone' x y h := h.zipInitsMap _ _ _
  h_length := fun x ↦ pInvTreeHomMap_len (hyp := hyp) x.val
@[simp] lemma pInvTreeHom_val (x : (Tree.res (2 * k)).obj ⟨_, G.tree⟩) :
  (pInvTreeHom hyp x).val = pInvTreeHomMap hyp x.val := rfl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def treeHomRes : (Tree.res (2 * k)).obj ⟨_, gameTree hyp⟩ ≅
    (Tree.res (2 * k)).obj ⟨_, G.tree⟩ where
  hom := (Tree.res (2 * k)).map (treeHom hyp)
  inv := pInvTreeHom hyp
  hom_inv_id := by
    apply LenHom.ext
    funext x
    apply Subtype.ext
    rcases x with ⟨x, h⟩
    change pInvTreeHomMap hyp (List.map Prod.fst x) = x
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton x a ih =>
      have hx : x ++ [a] ∈ gameTree hyp := h.1
      have hxprev : x ∈ gameTree hyp := mem_of_append hx
      have hsmall : x.length < 2 * k := by
        have hxlen : (x ++ [a]).length = x.length + 1 := by
          simp only [List.length_append, List.length_singleton]
        have hxle : x.length + 1 ≤ 2 * k := by
          rw [← hxlen]
          exact h.2
        exact Nat.lt_of_succ_le hxle
      have hmap : List.map Prod.fst (x ++ [a]) = List.map Prod.fst x ++ [a.1] := by
        exact List.map_append (f := Prod.fst) (l₁ := x) (l₂ := [a])
      rw [hmap, pInvTreeHomMap_concat, ih ⟨hxprev, hsmall.le⟩]
      cases a
      congr
      exact (T'_snd_small hx hsmall).symm
  inv_hom_id := by
    apply LenHom.ext
    funext x
    apply Subtype.ext
    rcases x with ⟨x, h⟩
    change List.map Prod.fst (pInvTreeHomMap hyp x) = x
    change List.map Prod.fst (x.zipInitsMap fun a y ↦ (a, subAt G.tree y)) = x
    rw [← List.zipInitsMap_map]
    simp
instance treeHom_fixing : Tree.Fixing (2 * k) (treeHom hyp) := ⟨Iso.isIso_hom (treeHomRes hyp)⟩
@[simp] lemma pInv_treeHom_val x (h : x.val.length ≤ 2 * k) :
  (pInv (treeHom hyp) x).val = pInvTreeHomMap hyp x.val := by
  change _ = (res.val' (pInvTreeHom hyp ⟨x.val, ⟨x.prop, h⟩⟩)).val
  congr 1
  have hf : Fixing (pInv (treeHom hyp) x).val.length (treeHom hyp) := by
    rw [h_length_pInv]
    exact (treeHom_fixing hyp).mon h
  apply Fixing.inj (treeHom hyp) _ _ hf
  rw [cancel_pInv_right]
  ext1
  change x.val = List.map Prod.fst (pInvTreeHomMap hyp x.val)
  rw [pInvTreeHomMap]
  have hmap : ∀ xs : List A,
      xs = List.map Prod.fst (xs.zipInitsMap fun a y => (a, (G.residual y).tree)) := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs a ih =>
      rw [List.zipInitsMap_concat, List.map_append, ← ih]
      rfl
  exact hmap x.val

variable {hyp}
lemma gameTree_isPruned : IsPruned <| gameTree hyp := by
  intro ⟨x, hx⟩; obtain ⟨hne, hPr⟩ := (getTree_ne_and_pruned ⟨x, hx⟩)
  obtain ⟨a, ha⟩ := hPr ⟨[], hne⟩; dsimp at ha
  by_cases hlen : x.length = 2 * k + 1
  · simp only [ExtensionsAt, upA, nonempty_subtype, Prod.exists]
    use a
    by_cases h : ∃ y : body (subAt (getTree' hyp x) [a]),
      x.map Prod.fst ++ [a] ++ₛ y.val ∉ Subtype.val '' G.payoff
    · have ⟨y, hy⟩ := h
      rw [← (Game.isClosed_image_payoff.mp hyp.closed).closure_eq,
        mem_closure_iff_nhds_basis (hasBasis_principalOpen' (2 * k + 1 + 1) _)] at hy
      conv at hy => simp
      obtain ⟨n, hn, hy⟩ := hy; obtain ⟨n, rfl⟩ := le_iff_exists_add.mp (Nat.add_one_le_iff.mpr hn)
      let u : subAt (getTree' hyp x) [a] := body.take n y
      let b : tree A := pullSub (subAt G.tree (x.map Prod.fst ++ a :: u.val)) u.val
      refine ⟨b, ?_⟩
      change x ++ ([⟨a, b⟩] : List (upA hyp)) ∈ gameTree hyp
      rw [gameTree_concat, validExt_one hlen]
      refine ⟨hx, ha, Or.inl ?_⟩
      rw [LosingCondition.concat]
      constructor
      · change body (pullSub b (x.map Prod.fst ++ [a])) ∩ G.payoff = ∅
        dsimp [b]
        simp_rw [pullSub_body, Set.image_image, ← Set.subset_empty_iff]
        rintro x ⟨⟨z, _, rfl⟩, ⟨⟨x', hx'⟩, hxp, rfl⟩⟩; apply hy _ hx' hxp; use z
        have ht :
            Stream'.take ((x.map Prod.fst).length + (1 + n))
                (x.map Prod.fst ++ₛ Stream'.cons a y.val) = x.map Prod.fst ++ [a] ++ u.val := by
          rw [← Stream'.append_take (x := x.map Prod.fst) (a := Stream'.cons a y.val)
            (n := 1 + n)]
          rw [show 1 + n = n + 1 by omega, Stream'.take_succ_cons]
          simp [u]
        rw [← hlen, ← x.length_map Prod.fst, Nat.add_assoc]
        change Stream'.take ((x.map Prod.fst).length + (1 + n))
            (x.map Prod.fst ++ₛ Stream'.cons a y.val) ++ₛ z =
          x.map Prod.fst ++ [a] ++ₛ (u.val ++ₛ z)
        rw [ht]
        simp [← Stream'.append_append_stream, List.append_assoc]
      · exact ⟨u, rfl⟩
    · let S : QuasiStrategy (subAt (getTree' hyp x) [a]) Player.one :=
        ⟨⊤, PreStrategy.top_isQuasi (hPr.sub _)⟩
      let b : tree A := S.1.subtree
      refine ⟨b, ?_⟩
      change x ++ ([⟨a, b⟩] : List (upA hyp)) ∈ gameTree hyp
      rw [gameTree_concat, validExt_one hlen]
      refine ⟨hx, ha, Or.inr ?_⟩
      rw [WinningCondition.concat]
      constructor
      · simpa [Set.subset_def, S, b] using h
      · exact ⟨S, rfl⟩
  · use (a, subAt (getTree' hyp x) [a])
    by_cases hlen' : x.length = 2 * k
    · conv => simp [hx, ValidExt, hlen', ha]
      use ⟨⊤, PreStrategy.top_isQuasi (hPr.sub _)⟩, PreStrategy.top_subtree.symm
    · simpa [hx, ValidExt, hlen, hlen']

variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def game : Game (upA hyp) where
  tree := gameTree hyp
  payoff := (bodyFunctor.map (treeHom hyp))⁻¹' G.payoff
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev G' {A : Type*} {G : Game A} {k : ℕ} {hyp : Hyp G k} : Game (upA hyp) := game hyp
lemma getTree_eq' (x : List (upA hyp)) (h : x ∈ gameTree hyp) : getTree' hyp x
  = subAt (getTree' hyp (x.take (2 * k + 2))) ((x.drop (2 * k + 2)).map Prod.fst) := by
  rcases le_or_gt x.length (2 * k + 2) with h | h
  · ext y
    simp_rw [List.take_of_length_le h, List.drop_eq_nil_iff.mpr h, subAt]
    change y ∈ getTree' hyp x ↔ y ∈ getTree' hyp x
    rfl
  · have hex : ∃ y z, x = y ++ z ∧ y.length = 2 * k + 2 :=
      ⟨x.take (2 * k + 2), x.drop (2 * k + 2), by simpa using h.le⟩
    obtain ⟨x, y, rfl, hxl⟩ := hex; clear h
    induction y using List.reverseRecOn with
    | nil =>
      ext z
      conv => simp [← hxl, subAt]
      change z ∈ getTree' hyp x ↔ z ∈ getTree' hyp x
      rfl
    | append_singleton y a ih =>
      specialize ih (mem_of_append (by simpa))
      conv at ih => simp [hxl]
      have hvalid : ValidExt (x ++ y) a := by
        exact (gameTree_concat (hyp := hyp) (x ++ y) a).mp
          (by simpa [List.append_assoc] using h) |>.2
      rw [validExt_long (by simp [hxl])] at hvalid
      conv => simp [hxl]
      have hmap : List.map Prod.fst (y ++ [a]) = List.map Prod.fst y ++ [a.1] := by
        exact List.map_append (f := Prod.fst) (l₁ := y) (l₂ := [a])
      rw [← List.append_assoc, getTree_concat, hvalid.2, ih,
        hmap, ← subAt_append]
lemma getTree_eq (x : gameTree hyp) : getTree' hyp x.val
  = subAt (getTree' hyp (x.val.take (2 * k + 2))) ((x.val.drop (2 * k + 2)).map Prod.fst) :=
  getTree_eq' x.val x.prop
lemma mem_getTree (x : gameTree hyp) : x.val.map Prod.fst ∈
  pullSub (getTree' hyp (x.val.take (2 * k + 2))) ((x.val.take (2 * k + 2)).map Prod.fst) := by
  have h := by simpa [getTree_eq] using (getTree_ne_and_pruned x).1
  constructor
  · have ht : List.take (List.map Prod.fst (List.take (2 * k + 2) x.val)).length
          (List.map Prod.fst x.val)
        = List.map Prod.fst (List.take (2 * k + 2) x.val) := by
      rw [List.length_map]
      simp [List.map_take]
    exact ht.symm ▸ (List.prefix_refl (List.map Prod.fst (List.take (2 * k + 2) x.val)))
  · have hd : List.drop (List.map Prod.fst (List.take (2 * k + 2) x.val)).length
          (List.map Prod.fst x.val)
        = List.map Prod.fst (List.drop (2 * k + 2) x.val) := by
      rw [List.length_map, List.length_take]
      rcases le_or_gt x.val.length (2 * k + 2) with hl | hl
      · simp
      · simp [List.map_drop]
    exact hd.symm ▸ h

lemma wins_iff_answer (x : body (game hyp).tree) :
  x ∈ (game hyp).payoff ↔ WinningCondition (x.val.take (2 * k + 2)) (by simp) := by
  have hmem : (bodyFunctor.map (treeHom hyp) x).val ∈
      ((x.val.take (2 * k + 2)).map Prod.fst ++ₛ ·)
    '' body (getTree' hyp (x.val.take (2 * k + 2))) := by
    use (x.val.drop (2 * k + 2)).map Prod.fst
    constructor
    · apply mem_body_of_take 0; intro n _
      rw [← Stream'.map_take]
      have htd : Stream'.take n (Stream'.drop (2 * k + 2) x.val)
          = List.drop (2 * k + 2) (Stream'.take (2 * k + 2 + n) x.val) :=
        Stream'.take_drop (m := 2 * k + 2) (n := n) (a := x.val)
      have hmtd := congrArg (List.map Prod.fst) htd
      exact hmtd.symm ▸ by
        have hm := (mem_getTree (body.take (2 * k + 2 + n) x)).2
        have hdrop : List.drop (Stream'.take (2 * k + 2) x.val).length
              (List.map Prod.fst (Stream'.take (2 * k + 2 + n) x.val))
            = List.map Prod.fst (List.drop (2 * k + 2) (Stream'.take (2 * k + 2 + n) x.val)) := by
          rw [← List.map_drop]
          congr
          exact Stream'.length_take (2 * k + 2) x.val
        exact hdrop ▸ by
          convert hm using 1
          · conv => simp [body.take_coe, Stream'.take_take, Nat.add_comm]
            trivial
          · conv => simp [body.take_coe, Stream'.take_take, Nat.add_comm]
            congr
            exact (Stream'.length_take (2 + 2 * k) x.val).symm
    · change List.map Prod.fst (Stream'.take (2 * k + 2) x.val) ++ₛ
          Stream'.map Prod.fst (Stream'.drop (2 * k + 2) x.val) =
        (bodyFunctor.map (treeHom hyp) x).val
      rw [← Stream'.map_append_stream, Stream'.append_take_drop]
      exact (treeHom_body (hyp := hyp) x).symm
  constructor <;> intro h
  · apply (not_losing (x := body.take (2 * k + 2) x)).mp
    intro ⟨h', _⟩; rw [← Set.subset_empty_iff] at h'
    have hbody :
        ((ConcreteCategory.hom (bodyFunctor.map (treeHom hyp))) x).val ∈
          body (pullSub (getTree' hyp (Stream'.take (2 * k + 2) x.val))
            (List.map Prod.fst (Stream'.take (2 * k + 2) x.val))) := by
      rw [pullSub_body]
      exact hmem
    exact h' (a := (bodyFunctor.map (treeHom hyp) x).val)
      ⟨hbody, by simpa⟩
  · change (bodyFunctor.map (treeHom hyp) x) ∈ G.payoff
    have hbody :
        ((ConcreteCategory.hom (bodyFunctor.map (treeHom hyp))) x).val ∈
          body (pullSub (getTree' hyp (Stream'.take (2 * k + 2) x.val))
            (List.map Prod.fst (Stream'.take (2 * k + 2) x.val))) := by
      rw [pullSub_body]
      exact hmem
    exact Subtype.val_injective.mem_set_image.mp (h.1 hbody)
instance : TopologicalSpace (upA hyp) := ⊥
instance : DiscreteTopology (upA hyp) where eq_bot := rfl
lemma payoff_clopen : IsClopen (game hyp).payoff := by
  classical
  let f : (Stream' (upA hyp)) → Bool :=
    (fun x ↦ ∃ h, WinningCondition x h) ∘ Stream'.take (2 * k + 2)
  suffices Continuous f by
    constructor
    · convert IsClosed.preimage continuous_subtype_val
        (IsClosed.preimage this (isClosed_discrete ({true} : Set Bool)))
      ext; simp [- game_payoff, - game_tree, wins_iff_answer, f]
    · convert IsOpen.preimage continuous_subtype_val
        (IsOpen.preimage this (isOpen_discrete ({true} : Set Bool)))
      ext; simp [- game_payoff, - game_tree, wins_iff_answer, f]
  --TODO generalize, how to phrase?
  let _ : TopologicalSpace (List (upA hyp)) := ⊥
  have : DiscreteTopology (List (upA hyp)) := ⟨rfl⟩
  apply continuous_bot.comp
  rw [(isTopologicalBasis_singletons _).continuous_iff]
  simp only [Set.mem_setOf_eq, forall_exists_index, forall_eq_apply_imp_iff]
  intro x
  by_cases h : x.length = 2 * k + 2
  · convert principalOpen_isOpen x
    ext
    simp [principalOpen_iff_restrict, h, Eq.comm]
  · convert isOpen_empty; rw [← Set.subset_empty_iff]; intro x hx
    apply h; simpa using congr_arg List.length hx.symm


lemma T'_snd_medium' (x : gameTree hyp) (h : x.val.length = 2 * k + 1) :
  ∃ S : QuasiStrategy (G.residual (x.val.map Prod.fst)).tree Player.one,
  getTree' hyp x.val = S.1.subtree := by
  have ⟨x, hx⟩ := x
  rcases x.eq_nil_or_concat' with rfl | ⟨x, a, rfl⟩
  · change 0 = 2 * k + 1 at h
    have hzero : 0 = 2 * k + 1 := h
    omega
  · conv at h => simp
    conv at hx => simp [ValidExt, h]
    rw [getTree_concat]
    convert hx.2.2 using 1
    rw [Game.residual_tree]
    have hmap : List.map Prod.fst (x ++ [a]) = x.map Prod.fst ++ [a.1] := by
      exact List.map_append (f := Prod.fst) (l₁ := x) (l₂ := [a])
    rw [hmap, ← subAt_append, ← T'_snd_small' ⟨x, hx.1⟩ (by simp [h])]
@[simp] lemma treeHom_extensions_val {x} (a : ExtensionsAt x) {y} (h : treeHom hyp x = y) :
  (ExtensionsAt.map (treeHom hyp) h a).val = a.val.1 := by
  have hval' : (ExtensionsAt.map (treeHom hyp) h a).val' = a.val'.map Prod.fst := by
    rw [ExtensionsAt.map_val']
    rfl
  have hlast := congrArg List.getLast? hval'
  have hleft : (ExtensionsAt.map (treeHom hyp) h a).val'.getLast? =
      some (ExtensionsAt.map (treeHom hyp) h a).val := by
    exact List.getLast?_append_of_ne_nil _ (by simp)
  have hright : (a.val'.map Prod.fst).getLast? = some a.val.1 := by
    change (List.map Prod.fst (x.val ++ [a.val])).getLast? = some a.val.1
    have hmap : List.map Prod.fst (x.val ++ [a.val]) = x.val.map Prod.fst ++ [a.val.1] := by
      exact List.map_append (f := Prod.fst) (l₁ := x.val) (l₂ := [a.val])
    rw [hmap]
    exact List.getLast?_append_of_ne_nil _ (by simp)
  exact Option.some.inj (hleft.symm.trans (hlast.trans hright))
lemma extensionsAt_ext_fst {x : (game hyp).tree} (a b : ExtensionsAt x)
  (hx : 2 * k + 2 ≤ x.val.length) (h : a.val.1 = b.val.1) : a = b := by
  ext; apply Prod.ext h
  have ha := a.prop; have hb := b.prop
  conv at ha => simp [hx]
  conv at hb => simp [hx]
  rw [ha.2, hb.2, h]

lemma getTree_lost
  {x : (game hyp).tree} (y : (game hyp).tree) (h : x.val <+: y.val)
  (hxl : x.val.length = 2 * k + 2) --TODO synth le fails since update
  (hL : G.WonPosition (y.val.map Prod.fst) (Player.one.residual y.val)) :
  LosingCondition (hyp := hyp) x hxl := by
  apply not_winning.mp; intro hW
  conv at hL =>
    simp (config := {contextual := true}) [Game.wonPosition_iff_disjoint, Player.residual]
  rw [← Set.subset_empty_iff] at hL
  obtain ⟨a, ha1, ha2⟩ := isPruned_iff_principalOpen_ne.mp gameTree_isPruned y
  refine hL (a := (bodyFunctor.map (treeHom hyp) ⟨a, ha2⟩).val) ⟨?_, ?_⟩
  · rw [principalOpen_iff_restrict, treeHom_body, ← Stream'.map_take]
    rw [List.length_map]
    exact congrArg (List.map Prod.fst) ((principalOpen_iff_restrict _ _).mp ha1)
  · have hp :
        (if (y.val.length % 2 = 0) then
            (if (y.val.length % 2 = 0) then Player.one else Player.zero).swap
          else
            (if (y.val.length % 2 = 0) then Player.one else Player.zero).swap.swap).payoff G =
          G.payoff := by
      by_cases hy : y.val.length % 2 = 0 <;> simp [hy]
    have hbody : (bodyFunctor.map (treeHom hyp) ⟨a, ha2⟩).val ∈
        body (pullSub (getTree' hyp x.val) (x.val.map Prod.fst)) := by
      conv => simp
      use (a.map Prod.fst).drop (2 * k + 2)
      have hax : x.val = a.take (2 * k + 2) := by
        rw [(principalOpen_iff_restrict _ _).mp (principalOpen_mono h ha1)]; simp [hxl]
      constructor
      · apply mem_body_of_take 0; intro n _
        rw [Stream'.take_drop, ← Stream'.map_take]
        have hm := (mem_getTree ⟨a.take (2 * k + 2 + n), take_mem_body ha2 _⟩).2
        have hdrop : List.drop (Stream'.take (2 * k + 2) a).length
              (List.map Prod.fst (Stream'.take (2 * k + 2 + n) a)) =
            List.drop (2 * k + 2) (List.map Prod.fst (Stream'.take (2 * k + 2 + n) a)) := by
          congr
          exact Stream'.length_take (2 * k + 2) a
        exact hdrop ▸ by
          convert hm using 1
          · conv => simp [hax, Stream'.take_take, Nat.add_comm]
            trivial
          · conv => simp [hax, Stream'.take_take, Nat.add_comm]
            congr
            exact (Stream'.length_take (2 + 2 * k) a).symm
      · rw [hax]
        have htakeMap : List.map Prod.fst (Stream'.take (2 * k + 2) a) =
            Stream'.take (2 * k + 2) (Stream'.map Prod.fst a) :=
          Stream'.map_take (a := a) (n := 2 * k + 2) Prod.fst
        exact htakeMap.symm ▸ by
          change Stream'.take (2 * k + 2) (Stream'.map Prod.fst a) ++ₛ
              Stream'.drop (2 * k + 2) (Stream'.map Prod.fst a) =
            (bodyFunctor.map (treeHom hyp) ⟨a, ha2⟩).val
          rw [Stream'.append_take_drop]
          exact (treeHom_body (hyp := hyp) ⟨a, ha2⟩).symm
    have hpay : (bodyFunctor.map (treeHom hyp) ⟨a, ha2⟩) ∈ G.payoff :=
      Subtype.val_injective.mem_set_image.mp (hW.1 hbody)
    apply Subtype.val_injective.mem_set_image.mpr
    change (bodyFunctor.map (treeHom hyp) ⟨a, ha2⟩) ∈
      (if (y.val.length % 2 = 0) then
          (if (y.val.length % 2 = 0) then Player.one else Player.zero).swap
        else
          (if (y.val.length % 2 = 0) then Player.one else Player.zero).swap.swap).payoff G
    rw [hp]
    exact hpay
lemma LosingCondition.not_lost_short {x : (game hyp).tree} (hxl : 2 * k + 2 ≤ x.val.length)
  (H : LosingCondition (Tree.take (2 * k + 2) x).val (by simpa))
  (hnL : ¬ G.WonPosition (x.val.map Prod.fst) (Player.one.residual x.val)) :
  x.val.length + 1 ≤ 2 * k + 2 + H.y.val.length := by
  by_contra hlen; apply hnL
  have hx := mem_getTree x; erw [H.y_spec] at hx
  let u := List.map Prod.fst (List.take (2 * k + 2) x.val) ++ H.y.val
  rw [pullSub_append] at hx
  change List.map Prod.fst x.val ∈ pullSub (subAt G.tree u) u at hx
  have htakeLen : (List.take (2 * k + 2) x.val).length = 2 * k + 2 := by
    simp [hxl]
  have hlong : (List.take (2 * k + 2) x.val).length + H.y.val.length ≤ x.val.length := by
    omega
  have hlongMap : u.length ≤ (List.map Prod.fst x.val).length := by
    calc
      u.length = (List.take (2 * k + 2) x.val).length + H.y.val.length := by
        simp [u, List.length_map]
        rfl
      _ ≤ x.val.length := hlong
      _ = (List.map Prod.fst x.val).length := by
        rw [List.length_map]
        rfl
  rw [mem_pullSub_long (T := subAt G.tree u) (x := u) (y := List.map Prod.fst x.val)
    hlongMap] at hx
  obtain ⟨z, _, hze⟩ := hx; have hW := H.1
  simp_rw [H.y_spec, pullSub_append, pullSub_body, subAt_body] at hW
  have hU : G.WonPosition u (Player.one.residual u) := by
    rw [Game.wonPosition_iff_disjoint]
    simp_rw [Set.image_preimage_eq_range_inter, Set.inter_assoc, take_coe] at hW
    have hp : ((Player.one.residual u).swap).residual u = Player.zero := by
      rw [Player.residual_swap, Player.residual_residual]
      simp
    rw [hp]
    rw [Player.payoff_zero]
    rw [Set.eq_empty_iff_forall_notMem]
    intro s hs
    rw [Set.eq_empty_iff_forall_notMem] at hW
    apply hW s
    constructor
    · rcases hs.1 with ⟨t, rfl⟩
      exact ⟨t, rfl⟩
    · rcases hs.2 with ⟨b, hb, rfl⟩
      exact ⟨b.prop, ⟨b, hb, rfl⟩⟩
  have hUz := Game.WonPosition.extend z (G := G) (p := Player.one.residual u) (x := u) hU
  rw [Player.residual_residual] at hUz
  rw [← hze] at hUz
  convert hUz using 1
  simp [Player.residual, List.length_map]
  rfl
lemma extensionsAt_eq_of_lost
  {x : (game hyp).tree} (y : (game hyp).tree) (h : x.val <+: y.val)
  (hxl : 2 * k + 2 ≤ x.val.length)
  (hnL : ¬ G.WonPosition (x.val.map Prod.fst) (Player.one.residual x.val))
  (hL : G.WonPosition (y.val.map Prod.fst) (Player.one.residual y.val))
  {a b : ExtensionsAt x} : a = b := by
  let H := getTree_lost y (x := Tree.take (2 * k + 2) x)
    ((x.val.take_prefix _).trans h) (by simpa) hL
  have hlen := H.not_lost_short hxl hnL
  apply extensionsAt_ext_fst _ _ hxl
  have ha := mem_getTree a.valT'; have hb := mem_getTree b.valT'
  have Hys := H.y_spec; conv at Hys => simp
  conv at ha => simp (disch := omega) [ExtensionsAt.val', List.take_append_of_le_length, Hys]
  conv at hb => simp (disch := omega) [ExtensionsAt.val', List.take_append_of_le_length, Hys]
  let u := List.map Prod.fst (List.take (2 * k + 2) x.val) ++ H.y.val
  change List.map Prod.fst (x.val ++ [a.val]) ∈ pullSub (subAt G.tree u) u at ha
  change List.map Prod.fst (x.val ++ [b.val]) ∈ pullSub (subAt G.tree u) u at hb
  have htakeLen : (List.take (2 * k + 2) x.val).length = 2 * k + 2 := by
    simp [hxl]
  have hshortA :
      (List.map Prod.fst (x.val ++ [a.val])).length ≤ u.length := by
    calc
      (List.map Prod.fst (x.val ++ [a.val])).length = x.val.length + 1 := by
        change (List.map Prod.fst a.val').length = x.val.length + 1
        rw [List.length_map]
        exact ExtensionsAt.val'_length a
      _ ≤ 2 * k + 2 + H.y.val.length := hlen
      _ = u.length := by
        symm
        simp only [u, List.length_append, List.length_map]
        exact congrArg (fun n ↦ n + H.y.val.length) htakeLen
  have hshortB :
      (List.map Prod.fst (x.val ++ [b.val])).length ≤ u.length := by
    calc
      (List.map Prod.fst (x.val ++ [b.val])).length = x.val.length + 1 := by
        change (List.map Prod.fst b.val').length = x.val.length + 1
        rw [List.length_map]
        exact ExtensionsAt.val'_length b
      _ ≤ 2 * k + 2 + H.y.val.length := hlen
      _ = u.length := by
        symm
        simp only [u, List.length_append, List.length_map]
        exact congrArg (fun n ↦ n + H.y.val.length) htakeLen
  rw [mem_pullSub_short (T := subAt G.tree u) (x := u)
    (y := List.map Prod.fst (x.val ++ [a.val])) hshortA] at ha
  rw [mem_pullSub_short (T := subAt G.tree u) (x := u)
    (y := List.map Prod.fst (x.val ++ [b.val])) hshortB] at hb
  rcases List.prefix_or_prefix_of_prefix ha.1 hb.1 with h | h
  · have hlenEq :
        (List.map Prod.fst (x.val ++ [a.val])).length =
          (List.map Prod.fst (x.val ++ [b.val])).length := by
      change (List.map Prod.fst a.val').length = (List.map Prod.fst b.val').length
      rw [List.length_map, List.length_map]
      exact (ExtensionsAt.val'_length a).trans (ExtensionsAt.val'_length b).symm
    have hEq := h.eq_of_length hlenEq
    have hlast := congrArg List.getLast? hEq
    have hlastA : (List.map Prod.fst (x.val ++ [a.val])).getLast? = some a.val.1 := by
      have hmapA : List.map Prod.fst (x.val ++ [a.val]) =
          List.map Prod.fst x.val ++ List.map Prod.fst [a.val] :=
        List.map_append (f := Prod.fst) (l₁ := x.val) (l₂ := [a.val])
      rw [hmapA]
      change (List.map Prod.fst x.val ++ [a.val.1]).getLast? = some a.val.1
      exact List.getLast?_append_of_ne_nil _ (by simp)
    have hlastB : (List.map Prod.fst (x.val ++ [b.val])).getLast? = some b.val.1 := by
      have hmapB : List.map Prod.fst (x.val ++ [b.val]) =
          List.map Prod.fst x.val ++ List.map Prod.fst [b.val] :=
        List.map_append (f := Prod.fst) (l₁ := x.val) (l₂ := [b.val])
      rw [hmapB]
      change (List.map Prod.fst x.val ++ [b.val.1]).getLast? = some b.val.1
      exact List.getLast?_append_of_ne_nil _ (by simp)
    rw [hlastA, hlastB] at hlast
    exact Option.some.inj hlast
  · symm
    have hlenEq :
        (List.map Prod.fst (x.val ++ [b.val])).length =
          (List.map Prod.fst (x.val ++ [a.val])).length := by
      change (List.map Prod.fst b.val').length = (List.map Prod.fst a.val').length
      rw [List.length_map, List.length_map]
      exact (ExtensionsAt.val'_length b).trans (ExtensionsAt.val'_length a).symm
    have hEq := h.eq_of_length hlenEq
    have hlast := congrArg List.getLast? hEq
    have hlastB : (List.map Prod.fst (x.val ++ [b.val])).getLast? = some b.val.1 := by
      have hmapB : List.map Prod.fst (x.val ++ [b.val]) =
          List.map Prod.fst x.val ++ List.map Prod.fst [b.val] :=
        List.map_append (f := Prod.fst) (l₁ := x.val) (l₂ := [b.val])
      rw [hmapB]
      change (List.map Prod.fst x.val ++ [b.val.1]).getLast? = some b.val.1
      exact List.getLast?_append_of_ne_nil _ (by simp)
    have hlastA : (List.map Prod.fst (x.val ++ [a.val])).getLast? = some a.val.1 := by
      have hmapA : List.map Prod.fst (x.val ++ [a.val]) =
          List.map Prod.fst x.val ++ List.map Prod.fst [a.val] :=
        List.map_append (f := Prod.fst) (l₁ := x.val) (l₂ := [a.val])
      rw [hmapA]
      change (List.map Prod.fst x.val ++ [a.val.1]).getLast? = some a.val.1
      exact List.getLast?_append_of_ne_nil _ (by simp)
    rw [hlastB, hlastA] at hlast
    exact Option.some.inj hlast

end «Section1»
end GaleStewartGame.BorelDet

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.WinAsap. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.WinAsap

Auxiliary declarations for the Borel determinacy formalization.
-/


lemma choose_eq {α : Type*} {p q : α → Prop} (hpq : ∀ a, p a ↔ q a) (h : ∃ a, p a) :
  h.choose = (by simpa [hpq] using h : ∃ a, q a).choose := by
  have : p = q := funext fun x ↦ propext (hpq x)
  subst this; rfl
universe u in
lemma choose_eq' {α β : Type u} {p : α → Prop} {q : β → Prop} (hab : α = β)
  (hpq : ∀ a, p a ↔ q (cast hab a)) (h : ∃ a, p a) :
  HEq h.choose (by subst hab; simpa [hpq] using h : ∃ b, q b).choose := by
  subst hab; apply heq_of_eq; apply choose_eq hpq

namespace GaleStewartGame.PreStrategy
open Descriptive
open Stream'.Discrete Tree Game

noncomputable section «Section1»
variable {A : Type*} (G : Game A) (p : Player)
/-- whether there exists a prefix of `x` that is a winning position for `p` -/
def WinningPrefix (x : List A) := ∃ (n : ℕ),
  (G.residual (x.take n)).ExistsWinning (p.residual (x.take n))
lemma winningPrefix_of_notMem {x} (h : x ∉ G.tree) : WinningPrefix G p x := by
  use x.length; simpa [residual_notMem G x h] using existsWinning_empty
variable {G p}
lemma _root_.GaleStewartGame.Game.WinningPosition.winningPrefix {x} (h : WinningPosition G x p) :
  WinningPrefix G (p.residual x) x := ⟨x.length, by simpa⟩
namespace WinningPrefix
lemma mem_defensiveQuasi (x : G.tree) (h : ¬ WinningPrefix G p.swap x.val) hpr :
  x.val ∈ (defensiveQuasi G p hpr).1.subtree := by
  apply subtree_induction (S := ⊤) (by simp)
  intro n hn hx hp _
  conv => simp [defensiveQuasi, tryAndElse, defensivePre, preserveProp, ExtensionsAt.val']
  intro _ hW; apply h; use n + 1
  rw [show Player.residual (List.take (n + 1) x.val) p.swap = Player.zero by (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hpr hn hW h hx hp h_1 h_2 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
  exact hW
lemma winningPrefix_of_residual {x y : List A}
  (hW : WinningPrefix (G.residual x) p y) :
  WinningPrefix G (p.residual x) (x ++ y) := by
  obtain ⟨n, hW⟩ := hW; use x.length + n
  convert hW using 1
  · simp_rw [List.take_length_add_append, residual_append]
  · (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
section «Section2»
variable {x : List A} (h : WinningPrefix G p x)

/-- the length of the shortest prefix of `x` that is winning for `p` -/
noncomputable def num := by
  classical
  exact Nat.find h
lemma num_spec : (G.residual (x.take h.num)).ExistsWinning (p.residual (x.take h.num)) := by
  classical
  exact Nat.find_spec h
@[simp] lemma num_le_length : h.num ≤ x.length := by
  classical
  rw [← _root_.not_imp_self (a := _ ≤ _)] --change after update
  intro hn; apply Nat.find_le
  have h' := h.num_spec
  rwa [List.take_of_length_le] at * <;> omega
--the choices of Exists.choose here just depend on x|n, not x
lemma take_num {y} : (x ++ y).take h.num = x.take h.num := by simp
lemma extend (y : List A) (h : WinningPrefix G p x) : WinningPrefix G p (x ++ y) :=
  ⟨h.num, by simpa [take_num] using h.num_spec⟩
lemma of_take {n} (h : WinningPrefix G p (x.take n)) : WinningPrefix G p x := by
  simpa using h.extend (x.drop n)
lemma of_prefix {y} (xy : x <+: y) (h : WinningPrefix G p x) : WinningPrefix G p y := by
  obtain ⟨z, rfl⟩ := xy; exact h.extend z
lemma of_prefix' {G' p' y} (xy : x <+: y) (hG : G = G') (hp : p = p')
  (h : WinningPrefix G p x) : WinningPrefix G' p' y := by
  subst hG hp; exact h.of_prefix xy

lemma extend_num y : (h.extend y).num = h.num := by
  classical
  apply le_antisymm <| Nat.find_le <| by simpa [take_num] using h.num_spec
  by_contra h'; rw [Nat.le_find_iff] at h'; push Not at h'; obtain ⟨m, hmn, hm⟩ := h'
  rw [List.take_append_of_le_length (hmn.le.trans h.num_le_length)] at hm
  rw [num, Nat.lt_find_iff] at hmn; exact hmn m le_rfl hm
lemma prefix_num {G' p' y} (xy : x <+: y) (hG : G = G') (hp : p = p') :
  (h.of_prefix' xy hG hp).num = h.num := by
  subst hG hp; obtain ⟨z, rfl⟩ := xy; exact h.extend_num z
end «Section2»

variable {x : List A} (h : WinningPrefix G p x)
/-- the winning strategy chosen for the shortest winning prefix of `x` -/
def strat := h.num_spec.choose
lemma strat_winning : h.strat.pre.IsWinning := h.num_spec.choose_spec

lemma extracted_1 {G : Game A} {p : Player} {x : List A} (h : WinningPrefix G p x) {y : List A} :
  Strategy (G.residual ((x ++ y).take (h.extend y).num)).tree
    (p.residual ((x ++ y).take (h.extend y).num)) =
  Strategy (G.residual (x.take h.num)).tree
    (p.residual (x.take h.num)) := by
  rw [h.extend_num, h.take_num]
lemma extracted_2 {G : Game A} {p : Player} {x : List A} (h : WinningPrefix G p x) {y : List A}
  (a : Strategy (G.residual ((x ++ y).take (h.extend y).num)).tree
    (p.residual ((x ++ y).take (h.extend y).num))) :
  a.pre.IsWinning ↔ (cast h.extracted_1 a).pre.IsWinning := by
  congr! 1
  · rw [h.extend_num, h.take_num]
  · rw [h.extend_num, h.take_num]
  · congr!
    symm
    apply cast_heq
lemma extend_strat y : HEq (h.extend y).strat h.strat :=
  choose_eq' --even explicit arguments do not help with performance
    (α := Strategy (G.residual ((x ++ y).take (h.extend y).num)).tree
      (p.residual ((x ++ y).take (h.extend y).num)))
    (β := Strategy (G.residual (x.take h.num)).tree (p.residual (x.take h.num)))
    (@extracted_1 A G p x h y) (@extracted_2 A G p x h y)
    (@Nat.find_spec (fun n ↦ ExistsWinning (G.residual ((x ++ y).take n))
    (p.residual ((x ++ y).take n))) (fun _ ↦ Classical.propDecidable _) (extend y h))

lemma extend_strat_subtree y : (h.extend y).strat.pre.subtree = h.strat.pre.subtree := by
  congr! 2 <;> try rw [h.extend_num, h.take_num]
  apply extend_strat
lemma prefix_strat_subtree {G' p' y} (xy : x <+: y) (hG : G = G') (hp : p = p') :
  (h.of_prefix' xy hG hp).strat.pre.subtree = h.strat.pre.subtree := by
  subst hG hp; obtain ⟨z, rfl⟩ := xy; exact h.extend_strat_subtree z
lemma strat_eval_val_congr {p p'} (U U' : tree A) (hU : U = U') (hep : p = p')
  (S : Strategy U p) (S' : Strategy U' p')
  (h : HEq S S') (x : U) hp :
  (S x hp).val = (S' ⟨x.val, by subst hU; exact x.prop⟩ (by subst hU hep h; exact hp)).val := by
  subst hU hep h; rfl
--this lemma is new and could simplify things below
lemma prefix_strat_apply {G' p' y} (xy : x <+: y) (hG : G = G') (hp : p = p') {a}
  (hpa) :
  have xy' : y.take (h.of_prefix' xy hG hp).num = x.take h.num := by
    rw [h.prefix_num xy hG hp]
    obtain ⟨z, rfl⟩ := xy
    rw [List.take_append_of_le_length (by simp)]
  ((h.of_prefix' xy hG hp).strat a hpa).val =
    (h.strat
      ⟨a.val, by as_aux_lemma =>
        subst hG
        simpa [xy'] using a.prop⟩
      (by as_aux_lemma =>
        subst hG hp
        simpa [xy'] using hpa)).val := by
  have xy' : y.take (h.of_prefix' xy hG hp).num = x.take h.num := by
    rw [h.prefix_num xy hG hp]
    obtain ⟨z, rfl⟩ := xy
    rw [List.take_append_of_le_length (by simp)]
  subst hG hp; dsimp
  apply strat_eval_val_congr _ (G.residual (x.take h.num)).tree (by rw [xy']) (by rw [xy'])
  obtain ⟨z, rfl⟩ := xy; apply extend_strat
lemma prefix_strat_apply' {G' p' y} (xy : x <+: y) (hG : G = G') (hp : p = p') {a a'}
  (ha : a.val = a'.val) (hpa) :
  have xy' : y.take (h.of_prefix' xy hG hp).num = x.take h.num := by
    rw [h.prefix_num xy hG hp]; obtain ⟨z, rfl⟩ := xy; rw [List.take_append_of_le_length (by simp)]
  ((h.of_prefix' xy hG hp).strat a hpa).val = (h.strat a' (by
    as_aux_lemma => subst hG hp; simpa [xy', ha] using hpa)).val := by
  rw [h.prefix_strat_apply xy hG hp]; congr!

/-- Auxiliary declaration for the Borel determinacy formalization. -/
lemma shrink : WinningPrefix G p (x.take h.num) :=
  ⟨h.num, by simpa [List.take_take] using h.num_spec⟩
lemma shrink_num : h.shrink.num = h.num := by
  symm; simpa using h.shrink.extend_num (x.drop h.num)
lemma shrink_strat : HEq h.shrink.strat h.strat := by
  symm; apply HEq.trans _ <| h.shrink.extend_strat (x.drop h.num)
  congr!; simp

--TODO nicer than HEq?
lemma lem1 {y} : (x.take h.num ++ y).take (h.shrink.extend y).num = x.take h.num := by
  rw [List.take_append_of_le_length, h.shrink.extend_num, h.shrink_num, List.take_take, min_self]
  simp [h.shrink.extend_num, h.shrink_num, h.num_le_length]
lemma lem2 {y} : (x.take h.num ++ y).drop (h.shrink.extend y).num = y := by
  rw [List.drop_append_of_le_length, h.shrink.extend_num, h.shrink_num]
    <;> simp [h.shrink.extend_num, h.shrink_num, h.num_le_length]
lemma val_cast {T y} (h : x = y) (a : subAt T x) (b : subAt T y) :
  cast (by rw [h]) a = b ↔ a.val = b.val := by subst h; simp
lemma val_cast' {T T' : tree A} {b : T} {b' : T'} (hT : T = T')
  (h : b = cast (by rw [hT]) b') (x : ExtensionsAt b) (y : ExtensionsAt b') :
  cast (by subst hT h; rfl) x = y ↔ x.val = y.val := by
    subst h hT; symm; apply Subtype.val_inj
lemma cast_val {T y} (h : x = y) (a : subAt T x) :
  Subtype.val (cast (by rw [h]) a) = a.val := by
  symm; apply (val_cast h a (cast (by rw [h]) a)).mp; rfl
lemma hEq_drop_take {y} (hy : y ∈ subAt G.tree (x.take h.num)) (hxy) :
  HEq (Tree.drop _ (h.shrink.extend y).num
  (⟨List.take h.num x ++ y, hxy⟩ : G.tree)) (⟨y, hy⟩ : subAt _ _) := by
  rw [← cast_eq_iff_heq (e := by simp [lem1])]
  apply Subtype.ext
  conv => simp [Tree.drop, lem2, lem1]
  exact cast_val (h := by simp [lem1]) _
universe u in
lemma congr_2_heq {α α'} {β : α → Prop} {γ : α → Type u} {β' : α → Prop} {γ' : α → Type u}
  {a : α} {a' : α'} (ha : HEq a a') (f : ∀ a : α, β a → γ a)
  (f' : ∀ a'' : α', β' (cast (by cases ha; rfl) a'') → γ' (cast (by cases ha; rfl) a''))
  (b : β a) (b' : β' (cast (by cases ha; rfl) a'))
  (hb : β = β') (hct : γ = γ') (hf : HEq f f') : HEq (f a b) (f' a' b') := by
  cases ha; subst hct hb; cases hf; rfl
universe u in
lemma congr_2_heq' {α α'} {β : α → Prop} {γ : α → Type u} {β' : α' → Prop} {γ' : α' → Type u}
  {a : α} {a' : α'} (ha : HEq a a') (f : ∀ a : α, β a → γ a)
  (f' : ∀ a' : α', β' a' → γ' a')
  (b : β a) (b' : β' (cast (by cases ha; rfl) a'))
  (hB : HEq β β') (hC : HEq γ γ') (hf : HEq f f') : HEq (f a b) (f' a' b') := by
  cases ha
  apply congr_2_heq (hf := hf) (ha := by rfl)
  · simpa using hB
  · simpa using hC
lemma extend_strat_apply {y} {a : (G.residual _).tree} {a' : (G.residual (x.take h.num)).tree}
  (ha : HEq a a') {hpa} {hpa'} :
  ((h.shrink.extend y).strat a hpa).val = (h.strat a' hpa').val := by
  have h' := val_cast' (by rw [lem1]) (by symm; rw [cast_eq_iff_heq]; exact ha.symm)
    ((h.shrink.extend y).strat a hpa) (h.strat a' hpa')
  apply h'.mp; apply cast_eq_iff_heq.mpr
  apply congr_2_heq' ha (h.shrink.extend y).strat h.strat
  · rw [lem1]
  · rw [lem1]
  · apply HEq.trans
    · apply h.shrink.extend_strat
    · apply h.shrink_strat
end WinningPrefix

variable (G p)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
noncomputable def winAsap : PreStrategy G.tree p := by
  classical
  exact fun x hp ↦
    if h : WinningPrefix G p x.val then
      {ExtensionsAt.drop.symm <| h.strat (Tree.drop _ h.num x) (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))}
    else Set.univ
lemma mem_winAsap_subtree_of_no_prefix
  {x} {a} (h : ¬ WinningPrefix G p x) (ha : x ++ [a] ∈ G.tree) :
  x ++ [a] ∈ (winAsap G p).subtree := by
  apply subtree_induction (S := ⊤) (by simpa); intro n hn _ hp
  conv => simp [winAsap]
  split_ifs with hW
  · cases h (by
      simp at hn
      simpa [List.take_append_of_le_length, hn] using hW.extend (x.drop n))
  · trivial
lemma winAsap_subtree {x} (h : WinningPrefix G p x) :
  Tree.subAt (winAsap G p).subtree (x.take h.num) = h.strat.pre.subtree := by --TODO nice proof
  ext y
  induction y using List.reverseRecOn with
  | nil =>
    simp only [mem_subAt, List.append_nil, residual_tree, subtree_ne]
    use ((winAsap G p).subtree_sub ·)
    intro h'; rcases h.num.eq_zero_or_eq_succ_pred with h'' | h''
    · simpa [h''] using h'
    · dsimp at h''
      have hlen : h.num - 1 < x.length := by have := h.num_le_length; omega
      rw [h'', ← List.take_concat_get' _ _ hlen]
      apply mem_winAsap_subtree_of_no_prefix
      · intro h'; have hl := h'.num_le_length
        simp [← h'.extend_num (y := x.drop (h.num - 1))] at hl
        omega
      · rwa [List.take_concat_get' _ _ hlen, ← h'']
  | append_singleton y a ih =>
    by_cases hp : IsPosition y (p.residual (x.take h.num)) <;>
      (constructor <;> (intro h'; conv at ih => simp [mem_of_append h', - residual_tree]))
    · rw [subtree_compatible_iff _ ⟨y, ih⟩ (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
      use (winAsap G p).subtree_sub h'
      conv at h' => simp [← List.append_assoc]
      rw [subtree_compatible_iff _ ⟨_, mem_of_append h'⟩
        (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))] at h'
      conv at h' => simp [winAsap, h.shrink.extend y]
      conv => simp [winAsap, h.shrink.extend y]
      obtain ⟨_, h'⟩ := h'; apply_fun Subtype.val at h'
      apply ExtensionsAt.ext (x := (PreStrategy.subtreeIncl _ ⟨_, _⟩)) --why necessary?
      rw [h']
      conv => simp
      apply h.extend_strat_apply; apply h.hEq_drop_take
    · conv => simp [← List.append_assoc]
      rw [subtree_compatible_iff _ ⟨_, ih⟩ (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
      simp_rw [List.append_assoc]
      use h.strat.pre.subtree_sub h'
      rw [subtree_compatible_iff _ ⟨_, mem_of_append h'⟩
        (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))] at h'
      obtain ⟨_, h'⟩ := h'
      have hval := congrArg Subtype.val h'
      conv => simp [winAsap, h.shrink.extend y]
      apply ExtensionsAt.ext (x := (PreStrategy.subtreeIncl _ ⟨_, _⟩)) --why necessary?
      rw [hval]
      dsimp only [PreStrategy.subtreeIncl]
      symm
      apply h.extend_strat_apply
      apply h.hEq_drop_take
    · rw [subtree_fair _ ⟨y, ih⟩ (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
      exact (winAsap G p).subtree_sub h'
    · conv => simp [← List.append_assoc]
      rw [subtree_fair _ ⟨_, ih⟩ (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
      simpa [subAt, List.append_assoc] using h.strat.pre.subtree_sub h'
lemma winAsap_body (x : body (winAsap G p).subtree)
  (h : ∃ n, WinningPrefix G p (x.val.take n)) :
  ⟨x.val, body_mono (subtree_sub _) x.prop⟩ ∈ p.payoff G := by
  obtain ⟨N, h⟩ := h; have hN : h.num ≤ N := by simpa using h.num_le_length
  suffices x.val.drop h.num ∈ body h.strat.pre.subtree by
    have hW := h.strat_winning this
    conv at hW => simp [hN]
    exact hW.2
  apply mem_body_of_take 0; intro n _
  rw [← winAsap_subtree]; simp [hN]
lemma winAsap_body' (x : body (winAsap G p).followUntilWon.subtree)
  (h : ∃ n, WinningPrefix G p (x.val.take n)) :
  ⟨x.val, body_mono (subtree_sub _) x.prop⟩ ∈ p.payoff G := by
  rcases followUntilWon_body _ x.prop with h' | h'
  · exact winAsap_body _ _ ⟨x.val, h'⟩ h
  · simpa [body_mono (subtree_sub _) x.prop] using h'
end «Section1»

end GaleStewartGame.PreStrategy

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.Zero.PreLift. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.Zero.PreLift

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame.BorelDet.Zero
open Stream'.Discrete Descriptive Tree Game PreStrategy Covering
open CategoryTheory

variable {A : Type*} {G : Game A} {k : ℕ} {hyp : Hyp G k} {m n : ℕ}

noncomputable section «Section1»

variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[ext] structure PreLift where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  x : G.tree
  hlvl : 2 * k < x.val.length (α := no_index _)
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  R : ResStrategy (gameAsTrees hyp) Player.zero (2 * k)
variable (H : PreLift hyp)
namespace PreLift
attribute [simp] hlvl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
lemma hlvl_le : 2 * k + 1 ≤ H.x.val.length (α := no_index _) := by simp
@[simp] lemma hlvl' : 2 * k ≤ H.x.val.length (α := no_index _) := by linarith [H.hlvl]
lemma pInv_take_length :
    (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val.length (α := no_index _) = 2 * k := by
  rw [pInv_treeHom_val]
  · change (pInvTreeHomMap hyp (List.take (2 * k) H.x.val)).length = 2 * k
    rw [pInvTreeHomMap_len]
    simp
  · simp
lemma pInv_take_position :
    IsPosition (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val Player.zero := by
  rw [pInv_treeHom_val]
  · change (pInvTreeHomMap hyp (List.take (2 * k) H.x.val)).length % 2 =
      Player.zero.toNat
    rw [pInvTreeHomMap_len]
    simp
  · simp
lemma pInv_take_length_le :
    (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val.length (α := no_index _) ≤ 2 * k := by
  rw [H.pInv_take_length]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def liftShort : gameTree hyp := (H.R (pInv (treeHom hyp) (Tree.take (2 * k) H.x))
  H.pInv_take_position H.pInv_take_length_le).valT'
@[simp, mfld_simps] lemma liftShort_length :
  H.liftShort.val.length (α := no_index _) = 2 * k + 1 := by
  have hlen := ExtensionsAt.val'_length
    (H.R (pInv (treeHom hyp) (Tree.take (2 * k) H.x))
      H.pInv_take_position H.pInv_take_length_le)
  change
    (H.R (pInv (treeHom hyp) (Tree.take (2 * k) H.x))
      H.pInv_take_position H.pInv_take_length_le).val'.length = 2 * k + 1
  rw [hlen, H.pInv_take_length]
lemma getTree_fair {y} {a} (hy : y ∈ getTree' hyp H.liftShort.val)
  (hp : IsPosition y Player.zero) (ha : H.liftShort.val.map Prod.fst ++ (y ++ [a]) ∈ G.tree) :
  y ++ [a] ∈ getTree' hyp H.liftShort.val := by
  obtain ⟨S, hS⟩ := T'_snd_medium' H.liftShort H.liftShort_length
  simp_rw [hS] at hy ⊢; rwa [S.1.subtree_fair ⟨y, hy⟩ hp]

/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps -isSimp] def game : Game A where
  tree := getTree' hyp H.liftShort.val
  payoff := Subtype.val ⁻¹' (Subtype.val '' (G.residual (H.x.val.take (2 * k + 1))).payoffᶜ)
lemma game_tree_sub : H.game.tree ≤ subAt G.tree (H.liftShort.val.map Prod.fst) :=
  getTree_sub H.liftShort
lemma game_pruned : IsPruned H.game.tree := (getTree_ne_and_pruned _).2
lemma game_closed : IsClosed H.game.payoff := by
  apply IsClosed.preimage continuous_subtype_val
  apply (Topology.IsClosedEmbedding.subtypeVal
    (body_isClosed (G.residual (H.x.val.take (2 * k + 1))).tree)).isClosed_iff_image_isClosed.mp
  rw [G.residual_payoff_odd _ (by have := H.hlvl; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
  change IsClosed ((body.append (H.x.val.take (2 * k + 1)) ⁻¹' G.payoff)ᶜᶜ)
  convert hyp.closed.preimage (body.append_con (H.x.val.take (2 * k + 1))) using 1
  ext x
  simp

/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def take (n : ℕ) (h : 2 * k < n) : PreLift hyp where
  x := Tree.take n H.x
  hlvl := by simp [h]
  R := H.R
lemma take_of_length_le {h} (h' : H.x.val.length ≤ n) : H.take n h = H := by
  ext1 <;> [ext1; skip] <;> simp [h']
@[simp] lemma take_rfl : H.take (H.x.val.length (α := no_index _)) H.hlvl = H :=
  H.take_of_length_le le_rfl
@[simp] lemma take_trans hm hn : (H.take m hm).take n hn
  = H.take (min m n) (by as_aux_lemma => omega) := by
  ext1 <;> simp [min_comm]
@[simp] lemma liftShort_take h : (H.take n h).liftShort = H.liftShort := by
  have harg : pInv (treeHom hyp) (Tree.take (2 * k) (H.take n h).x) =
      pInv (treeHom hyp) (Tree.take (2 * k) H.x) := by
    ext1
    rw [pInv_treeHom_val]
    · rw [pInv_treeHom_val]
      · change pInvTreeHomMap hyp (List.take (2 * k) (List.take n H.x.val)) =
          pInvTreeHomMap hyp (List.take (2 * k) H.x.val)
        rw [List.take_take]
        rw [min_eq_left (by omega : 2 * k ≤ n)]
      · simp
    · simp
  apply tree_ext
  exact congrArg Subtype.val
    (ResStrategy.eval_valT'_congr' H.R H.R rfl
      (pInv (treeHom hyp) (Tree.take (2 * k) (H.take n h).x))
      (pInv (treeHom hyp) (Tree.take (2 * k) H.x)) harg _ _)
@[simp] lemma game_take h : (H.take n h).game = H.game := by
  have hprefixTake : (H.take n h).x.val.take (2 * k + 1) = H.x.val.take (2 * k + 1) := by
    change List.take (2 * k + 1) (List.take n H.x.val) = H.x.val.take (2 * k + 1)
    rw [List.take_take, min_eq_left (by omega : 2 * k + 1 ≤ n)]
  have htree : (H.take n h).game.tree = H.game.tree := by
    rw [game_tree, game_tree, H.liftShort_take h]
  apply Game.ext'
  · exact htree
  · rw [game_payoff, game_payoff, hprefixTake]
    ext x
    constructor <;> rintro ⟨y, hy, rfl⟩
    · refine ⟨⟨y.val, ?_⟩, hy, rfl⟩
      rw [← htree]
      exact y.prop
    · refine ⟨⟨y.val, ?_⟩, hy, rfl⟩
      rw [htree]
      exact y.prop

@[simps] instance : LE (PreLift hyp) where
  le p q := q.take p.x.val.length p.hlvl = p
lemma length_mono {p q : PreLift hyp} (h : p ≤ q) : p.x.val.length ≤ q.x.val.length := by
  -- This is not registered as a `gcongr` lemma because of the dependent projections.
  rw [← h]; simp
instance : PartialOrder (PreLift hyp) where
  le_refl := by simp
  le_trans _ _ _ pq qr := by have := length_mono pq; rw [← qr] at pq; simpa [this] using pq
  le_antisymm _ _ pq qp := by
    ext1 <;> [ext1; skip] <;> rw [← pq]
    · simpa using length_mono qp
    · simp
lemma take_le {h} : H.take n h ≤ H := by
  dsimp [LE.le]
  ext1
  · ext1
    simp [PreLift.take]
  · rfl
lemma take_le_take hm hn : H.take m hm ≤ H.take n hn ↔ m ≤ n ∨ H.x.val.length ≤ n := by
  (conv => lhs; dsimp [LE.le]); simp [PreLift.ext_iff]

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def ConShort := H.x.val[2 * k]'H.hlvl = H.liftShort.val[2 * k].1
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simp] lemma conShort_iff_take h : (H.take n h).ConShort ↔ H.ConShort := by simp [ConShort]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def ConLong := H.x.val.drop (2 * k + 1) ∈ H.game.tree
lemma conLong_take {h} (h' : H.ConLong) : (H.take n h).ConLong := by
  simpa [PreLift.ConLong, List.drop_take] using take_mem ⟨_, h'⟩
end PreLift
variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[ext (flat := false)] structure Lift extends PreLift hyp where
  h'lvl : 2 * k + 1 < toPreLift.x.val.length (α := no_index _)
  conShort : toPreLift.ConShort
instance : PartialOrder (Lift hyp) where
  le p q := p.toPreLift ≤ q.toPreLift
  le_refl _ := le_rfl (α := PreLift hyp)
  le_trans _ _ _ := le_trans (α := PreLift hyp)
  le_antisymm _ _ pq qp := Lift.ext (le_antisymm pq qp)
namespace Lift
variable (H : Lift hyp)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Lost' := G.WonPosition H.x.val (Player.one.residual H.x.val)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Losable := H.ConLong ∧ WinningPrefix H.game Player.one (H.x.val.drop (2 * k + 1))
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Winnable := ¬ WinningPrefix H.game Player.one (H.x.val.drop (2 * k + 1))
lemma Winnable.conLong (h : H.Winnable) : H.ConLong := Classical.byContradiction fun h' ↦
  h (winningPrefix_of_notMem H.game Player.one h')

attribute [simp] h'lvl
@[simp] lemma h'lvl_le : 2 * k + 2 ≤ H.x.val.length (α := no_index _) := by have := H.h'lvl; omega
@[simp] lemma liftShort_val_map :
  H.liftShort.val.map (α := no_index _) Prod.fst = H.x.val.take (2 * k + 1) := by
  rw [H.liftShort.val.eq_take_concat (2 * k) (by simp)]
  conv => rhs; rw [(H.x.val.take (2 * k + 1)).eq_take_concat (2 * k) (by simp),
    List.getElem_take, H.conShort]
  calc
    List.map Prod.fst (List.take (2 * k) H.liftShort.val ++ [H.liftShort.val[2 * k]]) =
        List.map Prod.fst (List.take (2 * k) H.liftShort.val) ++
          [H.liftShort.val[2 * k].1] := by
      exact (List.map_append (f := Prod.fst) (l₁ := List.take (2 * k) H.liftShort.val)
        (l₂ := [H.liftShort.val[2 * k]])).trans (by rfl)
    _ = List.take (2 * k) (List.take (2 * k + 1) H.x.val) ++
        [H.liftShort.val[2 * k].1] := by
      congr 1
      unfold PreLift.liftShort
      simp only [ExtensionsAt.valT'_coe]
      have htake : List.map Prod.fst
            (List.take (2 * k)
              (H.R (pInv (treeHom hyp) (Tree.take (2 * k) H.x))
                H.toPreLift.pInv_take_position H.toPreLift.pInv_take_length_le).val') =
          List.map Prod.fst (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val := by
        congr
        exact ExtensionsAt.val'_take_of_eq _ H.toPreLift.pInv_take_length.symm
      rw [htake]
      change (treeHom hyp (pInv (treeHom hyp) (Tree.take (2 * k) H.x))).val =
        List.take (2 * k) (List.take (2 * k + 1) H.x.val)
      rw [cancel_pInv_right]
      simp [List.take_take]
lemma liftShort_lift : treeHom hyp H.liftShort = Tree.take (2 * k + 1) H.x :=
  tree_ext H.liftShort_val_map
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def liftNode : A := H.x.val[2 * k + 1]

/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toPreLift] def take (n : ℕ) (h : 2 * k + 2 ≤ n) : Lift hyp where
  toPreLift := H.toPreLift.take n (by omega)
  h'lvl := by simpa
  conShort := by simpa using H.conShort
lemma take_of_length_le {h} (h' : H.x.val.length ≤ n) : H.take n h = H := by
  ext1; apply PreLift.take_of_length_le <;> omega
@[simp] lemma take_rfl : H.take (H.x.val.length (α := no_index _)) H.h'lvl = H :=
  H.take_of_length_le le_rfl
@[simp] lemma take_trans hm hn : (H.take m hm).take n hn = H.take (min m n) (by simp [*]) := by
  ext1; simp
@[simp] lemma liftNode_take h : (H.take n h).liftNode = H.liftNode := by simp [liftNode]
lemma eq_take_of_le {p q : Lift hyp} (h : p ≤ q) :
  q.take p.x.val.length (by simp) = p := Lift.ext h
lemma take_le {h} : H.take n h ≤ H := H.toPreLift.take_le (h := by omega)
lemma take_le_take hm hn : H.take m hm ≤ H.take n hn ↔ m ≤ n ∨ H.x.val.length ≤ n :=
  H.toPreLift.take_le_take (by omega) (by omega)
end Lift

variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[ext (flat := false)] structure WLLift extends Lift hyp where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  liftTree : tree A
instance : Preorder (WLLift hyp) where
  le p q := p.toLift ≤ q.toLift
  le_refl _ := le_rfl (α := Lift hyp)
  le_trans _ _ _ := le_trans (α := Lift hyp)
namespace WLLift

variable (H : WLLift hyp)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def liftMediumVal : List (upA hyp) := H.liftShort.val ++ [⟨H.liftNode, H.liftTree⟩]
@[simp, mfld_simps] lemma liftMediumVal_length :
  H.liftMediumVal.length (α := no_index _) = 2 * k + 2 := by simp [liftMediumVal]
@[simp] lemma getTree_liftMediumVal : getTree' hyp H.liftMediumVal = H.liftTree := by
  simp [liftMediumVal]
@[simp] lemma liftMediumVal_map : H.liftMediumVal.map Prod.fst = H.x.val.take (2 * k + 2) := by
  calc
    H.liftMediumVal.map Prod.fst = H.liftShort.val.map Prod.fst ++ [H.liftNode] := by
      rw [liftMediumVal]
      exact (List.map_append (f := Prod.fst) (l₁ := H.liftShort.val)
        (l₂ := [⟨H.liftNode, H.liftTree⟩])).trans (by rfl)
    _ = H.x.val.take (2 * k + 1) ++ [H.x.val[2 * k + 1]] := by
      rw [H.liftShort_val_map]
      rfl
    _ = H.x.val.take (2 * k + 2) := by
      rw [show 2 * k + 2 = 2 * k + 1 + 1 by omega]
      exact H.x.val.take_concat_get' (2 * k + 1) H.h'lvl

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def liftVal := H.liftMediumVal ++
  (H.x.val.drop (2 * k + 2)).zipInitsMap (fun a y ↦ ⟨a, subAt H.liftTree y⟩)
@[simp] lemma liftVal_take_medium : H.liftVal.take (2 * k + 2) = H.liftMediumVal := by
  simp [liftVal]
@[simp] lemma liftVal_take_short : H.liftVal.take (2 * k + 1) = H.liftShort.val := by
  simp [liftVal, liftMediumVal]
@[simp] lemma liftVal_lift : H.liftVal.map Prod.fst = H.x.val := by
  let tail : List (upA hyp) :=
    (H.x.val.drop (2 * k + 2)).zipInitsMap (fun a y ↦ ⟨a, subAt H.liftTree y⟩)
  change List.map Prod.fst (H.liftMediumVal ++ tail) = H.x.val
  calc
    List.map Prod.fst (H.liftMediumVal ++ tail) =
        H.liftMediumVal.map Prod.fst ++ tail.map Prod.fst := by
      exact List.map_append (f := Prod.fst) (l₁ := H.liftMediumVal) (l₂ := tail)
    _ = H.liftMediumVal.map Prod.fst ++ H.x.val.drop (2 * k + 2) := by
      congr 1
      change List.map Prod.fst
          ((H.x.val.drop (2 * k + 2)).zipInitsMap fun a y ↦ (a, subAt H.liftTree y)) =
        H.x.val.drop (2 * k + 2)
      rw [← List.zipInitsMap_map]
      simp
    _ = H.x.val := by
      rw [H.liftMediumVal_map]
      exact List.take_append_drop (2 * k + 2) H.x.val
@[simp, mfld_simps] lemma liftVal_length : H.liftVal.length (α := no_index _)
  = H.x.val.length := by
  rw [← H.liftVal_lift]
  exact (List.length_map (f := Prod.fst) (as := H.liftVal)).symm
@[simp] lemma liftVal_lift_get (h : n < H.liftVal.length) :
  H.liftVal[n].1 = H.x.val[n]'(by simpa using h) := by
  have hget := congrArg (fun xs => xs[n]?) H.liftVal_lift
  change (H.liftVal.map Prod.fst)[n]? = H.x.val[n]? at hget
  have hx : n < H.x.val.length := by simpa [H.liftVal_length] using h
  rw [List.getElem?_eq_getElem (by simpa [List.length_map] using h)] at hget
  rw [List.getElem?_eq_getElem hx] at hget
  have hget' := Option.some.inj hget
  rw [List.getElem_map] at hget'
  exact hget'
lemma liftVal_take_eq_of_tree {H H' : WLLift hyp} (h : H ≤ H') (ht : H.liftTree = H'.liftTree) :
  H.liftVal = H'.liftVal.take H.x.val.length := by
  simp_rw [WLLift.liftVal]
  obtain ⟨n, hn⟩ := le_iff_exists_add.mp (by simp : H'.liftMediumVal.length ≤ H.x.val.length)
  rw [hn, List.take_append]; congr 1
  · simp_rw [liftMediumVal, ht]; rw [← Lift.eq_take_of_le h]; simp
  · rw [List.zipInitsMap_take, List.take_drop, ht, ← Lift.eq_take_of_le h]; simp [hn]
end WLLift

variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
structure WLLift' extends WLLift hyp where
  hlift : toWLLift.liftVal ∈ gameTree hyp
namespace WLLift'
variable (H : WLLift' hyp)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps coe] def lift : gameTree hyp := ⟨H.liftVal, H.hlift⟩
attribute [mfld_simps] lift_coe
lemma lift_lift : treeHom hyp H.lift = H.x := tree_ext H.liftVal_lift

section «Section2»
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extension (hp : IsPosition H.x.val Player.zero)
    (R : ResStrategy (gameAsTrees hyp) Player.zero H.x.val.length) :=
  R H.lift (by
    change H.liftVal.length % 2 = Player.zero.toNat
    rw [H.liftVal_length]
    exact hp) (by
    change H.liftVal.length ≤ H.x.val.length
    rw [H.liftVal_length])
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extensionMap (hp : IsPosition H.x.val Player.zero)
    (R : ResStrategy (gameAsTrees hyp) Player.zero H.x.val.length) :=
  ExtensionsAt.map (treeHom hyp) H.lift_lift (H.extension hp R)
variable (hp : IsPosition H.x.val Player.zero)
  (R : ResStrategy (gameAsTrees hyp) Player.zero H.x.val.length)
@[simp] lemma extension_take :
  (H.extension hp R).val' (A := no_index _).take (α := no_index _)
    (H.x.val.length (α := no_index _))
  = H.liftVal := by
  exact ExtensionsAt.val'_take_of_eq _ H.liftVal_length.symm
@[simp] lemma extensionMap_take (h : n ≤ H.x.val.length) :
  (H.extensionMap hp R).val' (A := no_index _).take (α := no_index _) n
  = H.x.val.take n := by
  exact ExtensionsAt.val'_take_of_le _ h
@[simp] lemma extension_take_medium :
  (H.extension hp R).val'.take (α := no_index _) (2 * k + 2) = H.liftMediumVal := by
  rw [ExtensionsAt.val'_take_of_le _ (by
    change 2 * k + 2 ≤ H.liftVal.length
    rw [H.liftVal_length]
    exact H.h'lvl_le)]
  exact H.liftVal_take_medium
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def extensionPreLift : PreLift hyp where
  x := (H.extensionMap hp R).valT'
  R := H.R
  hlvl := by
    have hlen := ExtensionsAt.val'_length (H.extensionMap hp R)
    change 2 * k < (H.extensionMap hp R).val'.length
    rw [hlen]
    exact Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) H.h'lvl) (Nat.le_succ _)
attribute [mfld_simps] extensionPreLift_x
@[simp] lemma extensionPreLift_take :
  (H.extensionPreLift hp R).take (H.x.val.length (α := no_index _))
    (by have := H.hlvl; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) = H.toPreLift := by
  ext1
  · exact ExtensionsAt.valT'_take _
  · rfl
@[simp] lemma extensionPreLift_liftShort : (H.extensionPreLift hp R).liftShort = H.liftShort := by
  rw [← extensionPreLift_take, PreLift.liftShort_take]
@[simp] lemma extensionPreLift_game : (H.extensionPreLift hp R).game = H.game := by
  rw [← (H.extensionPreLift hp R).game_take (h := by have := H.hlvl; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
  rw [extensionPreLift_take]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps! toPreLift] def extensionLift : Lift hyp where
  toPreLift := H.extensionPreLift hp R
  h'lvl := by
    have hlen := ExtensionsAt.val'_length (H.extensionMap hp R)
    change 2 * k + 1 < (H.extensionMap hp R).val'.length
    rw [hlen]
    exact Nat.lt_of_lt_of_le H.h'lvl (Nat.le_succ _)
  conShort := by
    rw [← PreLift.conShort_iff_take, extensionPreLift_take]
    · exact H.conShort
    · exact H.hlvl
@[simp] lemma extensionLift_take :
  (H.extensionLift hp R).take (H.x.val.length (α := no_index _)) (by simp) = H.toLift := by
  ext1; apply extensionPreLift_take
end «Section2»
end WLLift'
end «Section1»
end GaleStewartGame.BorelDet.Zero

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.Zero.Lift. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.Zero.Lift

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame.BorelDet.Zero
open Stream'.Discrete Descriptive Tree Game PreStrategy Covering
open CategoryTheory

variable {A : Type*} {G : Game A} {k : ℕ} {hyp : Hyp G k} {m n : ℕ}

noncomputable section «Section1»
variable (H : Lift hyp)
namespace Lift
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def liftShortWinStrat :
  QuasiStrategy (subAt H.game.tree [H.liftNode]) Player.one :=
  defensiveQuasi (H.game.residual [H.liftNode]) Player.one (H.game_pruned.sub _)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toLift] def toWLift : WLLift hyp where
  toLift := H
  liftTree := (liftShortWinStrat H).1.subtree
attribute [mfld_simps] toWLift_toLift
@[simp] lemma liftTree_take n h : (H.take n h).toWLift.liftTree = H.toWLift.liftTree := by
  change
    (defensiveQuasi ((H.take n h).game.residual [(H.take n h).liftNode]) Player.one _).1.subtree =
      (defensiveQuasi (H.game.residual [H.liftNode]) Player.one _).1.subtree
  have hG : (H.take n h).game.residual [(H.take n h).liftNode] =
      H.game.residual [H.liftNode] := by
    ext x <;> simp [PreLift.game_take H.toPreLift (n := n) (h := by omega),
      H.liftNode_take h]
  exact Game.defensiveQuasi_subtree (hG := hG) (hp := rfl) _
@[simp] lemma liftMediumVal_take n h :
  (H.take n h).toWLift.liftMediumVal = H.toWLift.liftMediumVal := by simp [WLLift.liftMediumVal]
@[simp] lemma liftVal_take n h : (H.take n h).toWLift.liftVal = H.toWLift.liftVal.take n := by
  by_cases H.x.val.length ≤ n
  · rw [Lift.take_of_length_le, List.take_of_length_le] <;> simp [*]
  · convert WLLift.liftVal_take_eq_of_tree _ _
    · simp; omega
    · apply Lift.take_le; exact h
    · simp
lemma wLift_liftVal_mono {H H' : Lift hyp} (h : H ≤ H') :
  H.toWLift.liftVal <+: H'.toWLift.liftVal := by
  rw [List.prefix_iff_eq_take, ← H'.liftVal_take _  (by simp)]
  simp_rw [WLLift.liftVal_length, toWLift_toLift]; congr; ext1; exact h.symm
namespace Winnable
variable (hW : H.Winnable)
variable {H}
include hW in lemma take n h : (H.take n h).Winnable := by
  intro ⟨m, hm⟩; apply hW; use min (2 * k + 1 + m) n - (2 * k + 1)
  have : 2 * k + 1 + (min (2 * k + 1 + m) n - (2 * k + 1)) = min (2 * k + 1 + m) n := by omega
  simpa only [List.take_drop, this, Lift.take_toPreLift, PreLift.game_take,
    PreLift.take_x, take_coe, List.take_take] using hm
include hW in lemma liftMedium_mem : H.toWLift.liftMediumVal ∈ T' := by
  dsimp [WLLift.liftMediumVal, Lift.liftNode]
  simp_rw [gameTree_concat]; use (H.R _ _ _).prop
  constructor
  · simp_rw (config := {singlePass := true}) [
      ← add_zero (2 * k + 1), List.getElem_drop', List.getElem_zero]
    -- TODO: diagnose why this unfolds `constTreeObj`.
    exact mem_of_prefix ⟨(H.x.val.drop (2 * k + 1)).tail, by simp⟩ hW.conLong
  · conv => simp
    right; rw [WinningCondition.concat]; refine ⟨?_, H.liftShortWinStrat, rfl⟩
    have h := (H.game.residual [H.liftNode]).gale_stewart_precise'
      (by
        exact isOpen_compl_iff.mpr (H.game_closed.preimage (body.append_con _)))
      (H.game_pruned.sub _)
      (by
        intro hS; apply hW; use 1
        have : (H.x.val.drop (2 * k + 1)).take 1 = [H.liftNode] := by
          rw [List.take_one_drop_eq_of_lt_length (by simp)]; rfl
        rw [this]
        change (H.game.residual [H.liftNode]).ExistsWinning Player.zero
        exact hS)
    simp_rw [pullSub_body, Set.image_subset_iff]
    apply subset_trans h
    conv => simp [PreLift.game_payoff]
    intro a ha
    rcases ha with ⟨haBody, haPay⟩
    obtain ⟨z, hzp, hz⟩ := haPay.1.2
    refine ⟨z, hzp, ?_⟩
    change z.val = H.x.val.take (2 * k + 1) ++ₛ haBody.val at hz
    have haEq : haBody.val = [H.liftNode] ++ₛ a := haPay.2
    change z.val = H.x.val.take (2 * k + 1 + 1) ++ₛ a
    have htake : H.x.val.take (2 * k + 1 + 1) = H.x.val.take (2 * k + 1) ++ [H.liftNode] := by
      rw [← H.x.val.take_concat_get' (2 * k + 1) (by simp)]
      simp [Lift.liftNode]
    rw [hz, haEq, ← Stream'.append_append_stream, htake]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toWLLift] def toWLift' : WLLift' hyp where
  toWLLift := H.toWLift
  hlift := by
    let ⟨n, hn⟩ := le_iff_exists_add.mp H.h'lvl_le
    induction n generalizing H with
    | zero =>
      rw [WLLift.liftVal, List.drop_of_length_le (by simp [hn])]
      simpa using hW.liftMedium_mem
    | succ n ih =>
      specialize ih (hW.take (2 * k + 2 + n) (by omega)); conv at ih => simp [hn]
      rw [H.toWLift.liftVal.eq_take_concat (2 * k + 2 + n) (by simpa)]
      conv => simp [- List.take_append_getElem]
      use ih; constructor
      · rw [getTree_eq' _ ih, mem_subAt]
        have htree : getTree' hyp (List.take (2 * k + 2)
            (List.take (2 * k + 2 + n) H.toWLift.liftVal)) = H.toWLift.liftTree := by
          rw [List.take_take]
          rw [(show min (2 * k + 2) (2 * k + 2 + n) = 2 * k + 2 by omega)]
          rw [WLLift.liftVal_take_medium]
          exact WLLift.getTree_liftMediumVal H.toWLift
        rw [htree]
        have hdrop : n < (List.drop (2 * k + 2) H.x.val).length := by
          simp [hn]
        rw [(show H.x.val[2 * k + 2 + n] = (H.x.val.drop (2 * k + 2))[n]'hdrop by
          rw [List.getElem_drop'])]
        have hmap : List.map Prod.fst (List.drop (2 * k + 2)
            (List.take (2 * k + 2 + n) H.toWLift.liftVal)) =
            List.take n (List.drop (2 * k + 2) H.x.val) := by
          rw [List.drop_take]
          rw [(show 2 * k + 2 + n - (2 * k + 2) = n by omega)]
          calc
            List.map Prod.fst (List.take n (List.drop (2 * k + 2) H.toWLift.liftVal)) =
                List.take n
                  (List.map Prod.fst (List.drop (2 * k + 2) H.toWLift.liftVal)) := by
              rw [List.map_take]
            _ = List.take n (List.drop (2 * k + 2)
                  (List.map Prod.fst H.toWLift.liftVal)) := by
              rw [List.map_drop]
            _ = List.take n (List.drop (2 * k + 2) H.x.val) := by
              rw [WLLift.liftVal_lift]
              simp [toWLift]
        convert take_mem (n := n + 1) (⟨_, WinningPrefix.mem_defensiveQuasi
            ⟨_, by
              change [H.liftNode] ++ H.x.val.drop (2 * k + 2) ∈ H.game.tree
              rw [List.singleton_append]
              simpa [PreLift.ConLong, Lift.liftNode] using hW.conLong⟩
            (by
              intro hwin
              apply hW
              simpa [Lift.liftNode] using hwin.winningPrefix_of_residual)
            _⟩ : H.toWLift.liftTree) using 1
        rw [← List.take_concat_get' (List.drop (2 * k + 2) H.x.val) n hdrop]
        congr 1
      · conv => lhs; unfold WLLift.liftVal; rw [List.getElem_append_right (by simp)]
        rw [getTree_eq' _ ih]
        conv => simp [List.drop_take]
        congr
        · simp [List.take_take, WLLift.liftVal]
        · have hdrop : n < (List.drop (2 * k + 2) H.x.val).length := by
            simp [hn]
          rw [(show H.x.val[2 * k + 2 + n] = (H.x.val.drop (2 * k + 2))[n]'hdrop by
            rw [List.getElem_drop'])]
          rw [← List.take_concat_get' (List.drop (2 * k + 2) H.x.val) n hdrop]
          congr 1
          · symm
            calc
              List.map Prod.fst (List.take n (List.drop (2 * k + 2) H.toWLift.liftVal)) =
                  List.take n
                    (List.map Prod.fst (List.drop (2 * k + 2) H.toWLift.liftVal)) := by
                rw [List.map_take]
              _ = List.take n (List.drop (2 * k + 2)
                    (List.map Prod.fst H.toWLift.liftVal)) := by
                rw [List.map_drop]
              _ = List.take n (List.drop (2 * k + 2) H.x.val) := by
                rw [WLLift.liftVal_lift]
                simp [toWLift]
attribute [mfld_simps] toWLift'_toWLLift
/-lemma extracted_1 {H : WLLift' hyp} (hp) (R) (h') :
  (ExtensionsAt.val' (ExtensionsAt.map π (x := H.lift)
    (y := @PreLift.x A inferInstance G k hyp H.toPreLift) h' (H.extension hp R))) =
    ... := by
    rw [ExtensionsAt.map_val'] --adding π fixes-/
lemma extension_conLong hp R : (hW.toWLift'.extensionLift hp R).ConLong := by
  have hm : H.x.val[2 * k + 1] :: (((hW.toWLift'.extensionMap hp R).val').drop (2 * k + 2))
    ∈ H.game.tree := by
    have hm' := by simpa using (mem_getTree (hW.toWLift'.extension hp R).valT').2
    have htake := ExtensionsAt.valT'_take_of_le (hW.toWLift'.extension hp R)
      (n := 2 * k + 2) (by
        change 2 * k + 2 ≤ H.toWLift.liftVal.length
        rw [WLLift.liftVal_length]
        exact H.h'lvl_le)
    erw [show List.take (2 * k + 2) (hW.toWLift'.extension hp R).val' =
        (Tree.take (2 * k + 2) hW.toWLift'.lift).val by
      exact congrArg Subtype.val htake] at hm'
    conv at hm' => simp [toWLift]
    have hsub := hm'.1
    have hval' : (hW.toWLift'.extensionMap hp R).val' =
        List.map Prod.fst (hW.toWLift'.extension hp R).val' := by
      change (ExtensionsAt.map (treeHom hyp) hW.toWLift'.lift_lift
          (hW.toWLift'.extension hp R)).val' =
        List.map Prod.fst (hW.toWLift'.extension hp R).val'
      exact ExtensionsAt.map_val' (treeHom hyp) hW.toWLift'.lift_lift
        (hW.toWLift'.extension hp R)
    rw [hval']
    rw [← List.singleton_append]
    rw [← liftNode]
    rw [← WLLift.liftMediumVal_length H.toWLift]
    exact hsub
  conv => simp [PreLift.ConLong]
  convert hm using 1
  rw [← List.getElem_cons_drop (by
    have hlen := ExtensionsAt.val'_length (hW.toWLift'.extensionMap hp R)
    change 2 * k + 1 < (hW.toWLift'.extensionMap hp R).val'.length
    rw [hlen]
    exact Nat.lt_of_lt_of_le H.h'lvl (Nat.le_succ _))]
  congr 1
  have ht : (hW.toWLift'.extensionMap hp R).val'.take (2 * k + 2) =
      H.x.val.take (2 * k + 2) := by
    exact WLLift'.extensionMap_take hW.toWLift' hp R (n := 2 * k + 2) (by simp)
  have hget := congrArg (fun xs : List A => xs[2 * k + 1]?) ht
  change (List.take (2 * k + 2) (hW.toWLift'.extensionMap hp R).val')[2 * k + 1]? =
      (List.take (2 * k + 2) H.x.val)[2 * k + 1]? at hget
  rw [List.getElem?_take, if_pos (by omega)] at hget
  rw [List.getElem?_take, if_pos (by omega)] at hget
  have hleft : 2 * k + 1 < (hW.toWLift'.extensionMap hp R).val'.length := by
    have hlen := ExtensionsAt.val'_length (hW.toWLift'.extensionMap hp R)
    rw [hlen]
    exact Nat.lt_of_lt_of_le H.h'lvl (Nat.le_succ _)
  rw [List.getElem?_eq_getElem hleft, List.getElem?_eq_getElem H.h'lvl] at hget
  exact Option.some.inj hget
end Winnable

variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[ext (flat := false)] structure LLift extends Lift hyp where
  lost' : toLift.Lost'
namespace LLift
variable (H : LLift hyp)
lemma losable (h : H.ConLong) : H.Losable := by
  use h; use H.x.val.length - (2 * k + 1); rw [List.take_of_length_le (by simp)]
  apply AllWinning.existsWinning _ (H.game_pruned.sub _); have hL := H.lost'
  conv at hL => simp [Lost', WonPosition, AllWinning]
  conv => simp [Lost', WonPosition, AllWinning]
  have hL' := Set.eq_empty_iff_forall_notMem.mp hL
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, hx⟩ hxp
  conv at hx => simp [Nat.add_mod]
  conv at hxp => simp [Nat.add_mod, PreLift.game_payoff]
  apply hL' ⟨x, by
    simpa [← Stream'.append_append_stream] using body_mono H.game_tree_sub hx⟩
  obtain ⟨z, hzp, hz⟩ := hxp.2
  have hz' : z.val = H.x.val.take (2 * k + 1) ++ₛ (H.x.val.drop (2 * k + 1) ++ₛ x) := hz
  rw [← Stream'.append_append_stream, List.take_append_drop] at hz'
  have hzEq : z = body.append H.x.val ⟨x, by
      simpa [← Stream'.append_append_stream] using body_mono H.game_tree_sub hx⟩ := Subtype.ext hz'
  change _ ∈ G.payoff
  exact hzEq ▸ hzp
lemma exists_prefix : ∃ n h, (H.take n h).Lost' :=
  ⟨H.x.val.length, H.h'lvl, by simpa using H.lost'⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
noncomputable def minLength := by
  classical
  exact Nat.find H.exists_prefix
@[simp] lemma minLength_le : H.minLength ≤ H.x.val.length (α := no_index _) := by
  classical
  exact Nat.find_le ⟨H.h'lvl, by simpa using H.lost'⟩
@[simp] lemma le_minLength : 2 * k + 2 ≤ H.minLength := by
  classical
  exact (Nat.find_spec H.exists_prefix).1
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simp] lemma lt_minLength : 2 * k + 1 < H.minLength := by have := H.le_minLength; omega
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps!] def takeMin := H.take H.minLength H.le_minLength
@[simp] lemma takeMin_liftShort : H.takeMin.liftShort = H.liftShort := by
  simp [takeMin]
@[simp] lemma takeMin_game : H.takeMin.game = H.game := by simp [takeMin]
lemma min_prefix : H.takeMin.Lost' := by
  classical
  exact (Nat.find_spec H.exists_prefix).2
lemma le_of_take {n : ℕ} {h : 2 * k + 2 ≤ n} (hL : (H.take n h).Lost') :
  H.minLength ≤ n := by
  classical
  change Nat.find H.exists_prefix ≤ n
  exact Nat.find_le ⟨h, hL⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toLift] def toWLLift : WLLift hyp where
  toLift := H.toLift
  liftTree := pullSub (subAt G.tree H.takeMin.x.val) (H.takeMin.x.val.drop (2 * k + 2))
end LLift
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toLift] def Lost'.mk {H : Lift hyp} (h : Lost' H) : LLift hyp := LLift.mk _ h
attribute [mfld_simps] LLift.toWLLift_toLift Lost'.mk_toLift

section «extend'»
variable {H}
variable {h} (hL : (H.take n h).Lost')
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toLift] def extend' : LLift hyp where
  toLift := H
  lost' := by
    change G.WonPosition H.x.val (Player.one.residual H.x.val)
    convert WonPosition.extend (H.x.val.drop n) hL using 1
    · exact (List.take_append_drop n H.x.val).symm
    · simp [Player.residual_residual, List.take_append_drop]
lemma extend'_le : (extend' (H := H) (n := n) (h := h) hL).minLength ≤ n :=
  (extend' (H := H) (n := n) (h := h) hL).le_of_take hL
@[simp] lemma minLength_extend' :
  (extend' (H := H) (n := n) (h := h) hL).minLength = hL.mk.minLength := by
  classical
  apply le_antisymm
  · exact Nat.find_mono fun m ⟨hm, hl⟩ ↦
      ⟨hm, (extend' (H := H.take m hm) (n := n) (h := h)
        (by simpa [min_comm] using hl : ((H.take m hm).take n h).Lost')).lost'⟩
  · apply Nat.find_le
    simp only [Lost'.mk_toLift, take_trans, LLift.le_minLength, exists_true_left]
    convert (extend' (H := H) (n := n) (h := h) hL).min_prefix
    simp [LLift.takeMin]; congr; simpa using extend'_le hL
lemma extend'_le' : hL.mk.minLength ≤ n := by simpa using extend'_le hL
@[simp] lemma takeMin_extend' :
  (extend' (H := H) (n := n) (h := h) hL).takeMin = hL.mk.takeMin := by
  simp [LLift.takeMin]; congr; simpa using extend'_le hL
@[simp] lemma liftTree_extend' :
  (extend' (H := H) (n := n) (h := h) hL).toWLLift.liftTree =
    hL.mk.toWLLift.liftTree := by
  simp [LLift.toWLLift, List.take_take, extend'_le' hL]
@[simp] lemma liftMediumVal_extend' :
  (extend' (H := H) (n := n) (h := h) hL).toWLLift.liftMediumVal =
    hL.mk.toWLLift.liftMediumVal := by
  simp [WLLift.liftMediumVal]
@[simp] lemma liftVal_extend' :
  (extend' (H := H) (n := n) (h := h) hL).toWLLift.liftVal.take n =
    hL.mk.toWLLift.liftVal := by
  by_cases H.x.val.length ≤ n
  · rw [List.take_of_length_le]
    · congr 2
      ext1
      simp only [extend'_toLift, Lost'.mk_toLift]
      rw [Lift.take_of_length_le]
      all_goals simpa
    · simpa
  · symm; convert WLLift.liftVal_take_eq_of_tree _ _
    · simp; omega
    · apply Lift.take_le; exact h
    · simp
end «extend'»

lemma lost'_of_le {H H' : Lift hyp} (h : H.Lost') (h' : H ≤ H') : H'.Lost' := by
  simp_rw (config := {singlePass := true}) [← Lift.eq_take_of_le h'] at h
  exact (extend' (H := H') h).lost'
lemma lLift_liftVal_mono {H H' : Lift hyp} (h : H.Lost') (h' : H ≤ H') :
  h.mk.toWLLift.liftVal <+: (lost'_of_le h h').mk.toWLLift.liftVal := by
  simp_rw (config := {singlePass := true}) [← Lift.eq_take_of_le h'] at h ⊢
  change h.mk.toWLLift.liftVal <+: _; rw [← liftVal_extend']; apply List.take_prefix
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Lost := ∃ (h : Lost' H), h.mk.takeMin.ConLong
namespace Lost
variable (hL : H.Lost)
variable {H}
lemma extend {h} (hL : (H.take n h).Lost) : H.Lost := by
  use (extend' (H := H) hL.1).lost'
  change (extend' (H := H) hL.1).takeMin.ConLong
  simpa using hL.2
lemma lost_of_le {H H' : Lift hyp} (h : H.Lost) (h' : H ≤ H') : H'.Lost := by
  simp_rw (config := {singlePass := true}) [← Lift.eq_take_of_le h'] at h; exact h.extend
lemma liftMedium_mem : hL.1.mk.toWLLift.liftMediumVal ∈ T' := by
  dsimp [WLLift.liftMediumVal, Lift.liftNode, gameAsTrees]
  simp_rw [gameTree_concat]; use SetLike.coe_mem _; constructor
  · simp_rw (config := {singlePass := true}) [← add_zero (2 * k + 1),
      List.getElem_drop', List.getElem_zero]
    simpa [PreLift.game_tree] using
      mem_of_prefix ⟨(hL.1.mk.takeMin.x.val.drop (2 * k + 1)).tail, by
      simp only [LLift.takeMin_x_coe, Lost'.mk_toLift, List.tail_drop, List.cons_append,
        List.nil_append]
      rw [← List.getElem_take, List.getElem_cons_drop]
      simp⟩ hL.2
  · conv => simp
    left; rw [LosingCondition.concat]
    refine ⟨?_, ⟨hL.1.mk.takeMin.x.val.drop (2 * k + 2), ?_⟩, ?_⟩
    · conv => simp [LLift.toWLLift]
      rw [← Set.subset_empty_iff]
      rintro _ ⟨⟨z, hzb, hze⟩, ⟨_, _, rfl⟩⟩
      apply (wonPosition_iff_disjoint'.mp hL.1.mk.min_prefix).subset ⟨_, by simpa⟩
      use ⟨z, by simpa⟩; ext1
      simp_rw [← Stream'.append_append_stream] at hze
      rw [List.drop_take, ← List.take_add] at hze
      simpa using hze
    · rw [LLift.takeMin_x_coe]
      simp only [Lost'.mk_toLift, mem_subAt, List.cons_append, List.nil_append]
      rw [List.getElem_take', List.getElem_cons_drop]
      · simpa [PreLift.ConLong, PreLift.game_tree] using hL.2
      · simp
    · conv => simp [LLift.toWLLift]
      rw [List.append_cons, List.take_concat_get', List.drop_take, ← List.take_add]
      simp
lemma lift_mem n : hL.1.mk.toWLLift.liftMediumVal ++
  ((H.x.val.drop (2 * k + 2)).take n).zipInitsMap
  (fun a y ↦ ⟨a, subAt hL.1.mk.toWLLift.liftTree y⟩) ∈ T' := by
  induction n with
  | zero => simpa using hL.liftMedium_mem
  | succ n ih =>
    simp only [List.take_add_one, List.zipInitsMap_append, List.getElem?_drop] at ih ⊢
    by_cases hn : 2 * k + 2 + n ≥ H.x.val.length
    · erw [List.getElem?_eq_none_iff.mpr hn]
      simpa only [Option.toList_none, List.zipInitsMap_nil, List.append_nil] using ih
    · rw [List.getElem?_eq_getElem (by as_aux_lemma => omega)]; conv => simp [← List.append_assoc]
      use ih; rw [getTree_eq' _ ih]
      refine ⟨?_, by
        rw [List.take_left' (WLLift.liftMediumVal_length _)]
        simp only [WLLift.getTree_liftMediumVal, WLLift.liftMediumVal_length,
          List.drop_left', subAt_append]
        congr
        symm
        calc
          List.map Prod.fst
              ((List.take n (List.drop (2 * k + 2) H.x.val)).zipInitsMap fun a y ↦
                (a, subAt hL.1.mk.toWLLift.liftTree y)) =
              (List.take n (List.drop (2 * k + 2) H.x.val)).zipInitsMap
                (fun a _ ↦ a) := by
            exact (List.zipInitsMap_map
              (x := List.take n (List.drop (2 * k + 2) H.x.val))
              (f := fun a y ↦ (a, subAt hL.1.mk.toWLLift.liftTree y))
              (g := Prod.fst)).symm
          _ = List.take n (List.drop (2 * k + 2) H.x.val) := by
            simp⟩
      rw [List.take_left' (WLLift.liftMediumVal_length _)]
      simp only [LLift.toWLLift, Lost'.mk_toLift, LLift.takeMin_x_coe,
        WLLift.getTree_liftMediumVal, WLLift.liftMediumVal_length, List.drop_left',
        mem_subAt]
      have htail_map : List.map Prod.fst
          ((List.take n (List.drop (2 * k + 2) H.x.val)).zipInitsMap fun a y ↦
            (a, subAt (pullSub (subAt G.tree (List.take hL.1.mk.minLength H.x.val))
              (List.drop (2 * k + 2) (List.take hL.1.mk.minLength H.x.val))) y)) =
          List.take n (List.drop (2 * k + 2) H.x.val) := by
        calc
          List.map Prod.fst
              ((List.take n (List.drop (2 * k + 2) H.x.val)).zipInitsMap fun a y ↦
                (a, subAt
                  (pullSub (subAt G.tree (List.take hL.1.mk.minLength H.x.val))
                    (List.drop (2 * k + 2) (List.take hL.1.mk.minLength H.x.val)))
                  y)) =
              (List.take n (List.drop (2 * k + 2) H.x.val)).zipInitsMap
                (fun a _ ↦ a) := by
            exact (List.zipInitsMap_map
              (x := List.take n (List.drop (2 * k + 2) H.x.val))
              (f := fun a y ↦
                (a, subAt
                  (pullSub (subAt G.tree (List.take hL.1.mk.minLength H.x.val))
                    (List.drop (2 * k + 2) (List.take hL.1.mk.minLength H.x.val)))
                  y))
              (g := Prod.fst)).symm
          _ = List.take n (List.drop (2 * k + 2) H.x.val) := by
            simp
      have hmem : List.take n (List.drop (2 * k + 2) H.x.val) ++
          [H.x.val[2 * k + 2 + n]] ∈
          pullSub (subAt G.tree (List.take hL.1.mk.minLength H.x.val))
            (List.drop (2 * k + 2) (List.take hL.1.mk.minLength H.x.val)) := by
        by_cases hshort : 2 * k + 2 + n + 1 ≤ hL.1.mk.minLength
        · rw [mem_pullSub_short (by as_aux_lemma => simp; omega)]
          constructor
          · have hdrop : n < (List.drop (2 * k + 2) H.x.val).length := by
              simp [List.length_drop]
              omega
            rw [(show H.x.val[2 * k + 2 + n] =
                (H.x.val.drop (2 * k + 2))[n]'hdrop by
              rw [List.getElem_drop'])]
            rw [List.take_concat_get']
            simp [List.drop_take]
            omega
          · simp only [mem_subAt, List.append_nil]
            exact hL.1.mk.takeMin.x.prop
        · rw [mem_pullSub_long (by as_aux_lemma => simp; omega)]
          use ((H.x.val.drop (2 * k + 2)).drop
            (hL.1.mk.minLength - (2 * k + 2))).take
            (2 * k + n + 3 - hL.1.mk.minLength), by
            apply take_mem ⟨_, _⟩
            simp [mem_subAt]
          have hdrop : n < (List.drop (2 * k + 2) H.x.val).length := by
            simp [List.length_drop]
            omega
          rw [(show H.x.val[2 * k + 2 + n] =
              (H.x.val.drop (2 * k + 2))[n]'hdrop by
            rw [List.getElem_drop'])]
          rw [List.take_concat_get']
          erw [List.drop_take, ← List.take_add, List.take_eq_take_iff, List.length_drop]
          have := hL.1.mk.le_minLength
          omega
      convert hmem using 1
      exact congrArg (fun xs => xs ++ [H.x.val[2 * k + 2 + n]]) htail_map
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toWLLift] def toLLift' : WLLift' hyp where
  toWLLift := hL.1.mk.toWLLift
  hlift := by
    have h := hL.lift_mem (H.x.val.length - (2 * k + 2))
    rwa [List.take_of_length_le (by simp)] at h
attribute [mfld_simps] toLLift'_toWLLift
end Lost

namespace Losable
variable {H : Lift hyp} (h : H.Losable)
lemma extend {h} (hL : (H.take n h).Losable) (hc : H.ConLong) : H.Losable := by
  use hc; apply WinningPrefix.of_take; simpa [Losable, List.drop_take] using hL.2
lemma losable_of_le {H H' : Lift hyp} (h : H.Losable) (h' : H ≤ H') (hc : H'.ConLong) :
  H'.Losable := by
  simp_rw (config := {singlePass := true}) [← Lift.eq_take_of_le h'] at h; exact h.extend hc
lemma take (hn : 1 ≤ h.2.num + n) :
  (H.take (2 * k + 1 + h.2.num + n) (by as_aux_lemma => omega)).Losable := by
  use H.conLong_take (h := by omega) h.1
  replace h := h.2
  conv at h => simp [List.drop_take]
  conv => simp [List.drop_take]
  apply WinningPrefix.of_take (n := h.num)
  simpa (disch := omega) [List.take_take] using h.shrink
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def x' : (H.game.residual ((H.x.val.drop (2 * k + 1)).take h.2.num)).tree where
  val := H.x.val.drop (2 * k + 1 + h.2.num)
  property := by simpa [PreLift.ConLong] using h.1
attribute [mfld_simps] x'_coe
section «Section3»
variable (hp : IsPosition H.x.val Player.zero)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def a : ExtensionsAt h.x' := h.2.strat h.x' (by have := H.hlvl; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extension : ExtensionsAt H.x where
  val := (h.a hp).val
  property := by simpa [subAt, ← List.append_assoc] using H.game_tree_sub (h.a hp).prop
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def extensionPreLift : PreLift hyp where
  x := (h.extension hp).valT'
  R := H.R
  hlvl := by simp
lemma extensionPreLift_take :
  (h.extensionPreLift hp).take H.x.val.length H.hlvl = H.toPreLift := by
  ext1 <;> simp
@[simp] lemma extensionPreLift_game : (h.extensionPreLift hp).game = H.game := by
  rw [← h.extensionPreLift_take hp]; simp
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps! toPreLift] def extensionLift : Lift hyp where
  toPreLift := h.extensionPreLift hp
  h'lvl := by simp
  conShort := by
    rw [← PreLift.conShort_iff_take, extensionPreLift_take]
    · exact H.conShort
    · exact H.hlvl
lemma extensionLift_take :
  (h.extensionLift hp).take H.x.val.length H.h'lvl = H := by
  ext1; apply extensionPreLift_take
lemma extension_losable hp : (h.extensionLift hp).Losable := by
  apply extend
  · rw [extensionLift_take]
    exact h
  · unfold PreLift.ConLong
    conv => simp [extension, ExtensionsAt.val']
    rw [List.drop_append_of_le_length (by simp)]
    simpa [← List.append_assoc] using (h.a hp).prop
end «Section3»
end Losable

variable (H : Lift hyp) (hp : IsPosition H.x.val Player.zero)
  (R : ResStrategy ⟨_, T'⟩ Player.zero H.x.val.length)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
noncomputable def extension : ExtensionsAt H.x := by
  classical
  exact
    if h : H.Lost then h.toLLift'.extensionMap hp R
    else if h : H.Losable then h.extension hp
    else if h : H.Winnable then h.toWLift'.extensionMap hp R
    else Classical.choice (hyp.pruned H.x)
lemma extension_winnable (h : H.Winnable) :
  H.extension hp R = h.toWLift'.extensionMap hp R := by
  unfold extension; split_ifs with h' h'
  · cases h (h'.1.mk.losable h.conLong).2
  · cases h h'.2
  · rfl
end Lift

end «Section1»
end GaleStewartGame.BorelDet.Zero

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.Zero.TreeLift. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.Zero.TreeLift

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame.BorelDet.Zero
open Stream'.Discrete Descriptive Tree Game PreStrategy Covering
open CategoryTheory

variable {A : Type*} {G : Game A} {k : ℕ} {hyp : Hyp G k} {m n : ℕ}

noncomputable section «Section1»

/-- Auxiliary declaration for the Borel determinacy formalization. -/
noncomputable def stratMap (lvl : ℕ) (R : ResStrategy (gameAsTrees hyp) Player.zero lvl) :
  ResStrategy (oldAsTrees hyp) Player.zero lvl := by
  classical
  exact fun x hp hlen ↦
    if hxlen : x.val.length ≤ 2 * k then
      (ResStrategy.fromMap (treeHom hyp)) (R.res hlen) x hp le_rfl
    else
      let pL : PreLift hyp :=
        ⟨x, Nat.lt_of_not_ge hxlen,
          R.res ((Nat.le_of_lt (Nat.lt_of_not_ge hxlen)).trans hlen)⟩
      if hpL : pL.ConShort then
        (Lift.mk pL (by
          have hgt := Nat.lt_of_not_ge hxlen
          have hpos := hp
          unfold pL
          change 2 * k + 1 < x.val.length
          have hne : x.val.length ≠ 2 * k + 1 := by
            intro hEq
            rw [IsPosition] at hpos
            rw [hEq] at hpos
            norm_num at hpos
          omega) hpL).extension hp (R.res hlen)
      else Classical.choice (hyp.pruned x)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def stratMap' (R : Strategy (gameTree hyp) Player.zero) : Strategy G.tree Player.zero :=
  fun x hp ↦ stratMap x.val.length ((strategyEquivSystem R).str _) x hp le_rfl
lemma stratMap'_short R x hp (hx : x.val.length ≤ 2 * k) :
  stratMap' R x hp = (ResStrategy.fromMap (treeHom hyp))
    ((strategyEquivSystem («T» := gameAsTrees hyp) R).str x.val.length)
    x hp le_rfl := by
  unfold stratMap' stratMap
  split_ifs with hxlen
  · rfl
  · exact (hxlen hx).elim

variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[ext 900] structure TreeLift where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  R : Strategy (gameTree hyp) Player.zero
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  x : (stratMap' R).pre.subtree
  hlvl : 2 * k < x.val.length (α := no_index _)
namespace TreeLift
@[ext] lemma ext' {H H' : TreeLift hyp} (hR : H.R = H'.R) (hx : H.x.val = H'.x.val) : H = H' := by
  ext <;> [skip; rw [Subtype.heq_iff_coe_heq]] <;> simp [*]
variable (H : TreeLift hyp)
attribute [simp] hlvl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
lemma hlvl_le : 2 * k + 1 ≤ H.x.val.length (α := no_index _) := by linarith [H.hlvl]
@[simp] lemma hlvl' : 2 * k ≤ H.x.val.length (α := no_index _) := by linarith [H.hlvl]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps!] def preLift : PreLift hyp := ⟨subtreeIncl _ H.x,
  H.hlvl, (strategyEquivSystem H.R).str (2 * k)⟩
attribute [mfld_simps] preLift_x_coe
lemma pInv_fixing (h : n ≤ 2 * k) :
    Fixing (((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x)).val.length) (treeHom hyp) := by
    apply Fixing.mon (f := treeHom hyp) (k := 2 * k) inferInstance
    simp only [subtreeIncl_coe, take_coe, List.length_take, min_le_iff, h, true_or]
lemma pInv_isPosition (h : n ≤ 2 * k) {p : Player} (hp : IsPosition (H.x.val.take n) p) :
    IsPosition
      ((pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
        (H.pInv_fixing h)).val) p := by
    rw [IsPosition] at hp ⊢
    rw [pInv_treeHom_val]
    · change (pInvTreeHomMap hyp (List.take n H.x.val)).length % 2 = p.toNat
      rw [pInvTreeHomMap_len]
      exact hp
    · change (List.take n H.x.val).length ≤ 2 * k
      exact (List.length_take_le n H.x.val).trans h
lemma pInv_fixing_short :
    Fixing (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x)).val.length
      (treeHom hyp) := by
    apply Fixing.mon (f := treeHom hyp) (k := 2 * k) inferInstance
    simp [take_coe]
lemma pInv_isPosition_short :
      IsPosition
        ((pInv (treeHom hyp) (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x))
          H.pInv_fixing_short).val) Player.zero := by
    rw [IsPosition]
    rw [pInv_treeHom_val]
    · change (pInvTreeHomMap hyp (List.take (2 * k) H.x.val)).length % 2 =
        Player.zero.toNat
      rw [pInvTreeHomMap_len]
      simp [List.length_take, H.hlvl']
    · simp [take_coe]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def take (n : ℕ) (hk : 2 * k < n) : TreeLift hyp where
  R := H.R
  x := Tree.take n H.x
  hlvl := by simp [hk]
attribute [mfld_simps] preLift_x_coe take_x
lemma take_of_length_le {h} (h' : H.x.val.length ≤ n) : H.take n h = H := by ext1 <;> simp [h']
@[simp] lemma take_rfl : H.take (H.x.val.length (α := no_index _)) H.hlvl = H :=
  H.take_of_length_le le_rfl
@[simp] lemma take_trans hm hn : (H.take m hm).take n hn
  = H.take (min m n) (by as_aux_lemma => omega) := by
  ext1 <;> simp [List.take_take, min_comm]
@[simp] lemma preLift_take hk : (H.take n hk).preLift = H.preLift.take n hk := by ext <;> simp
lemma conShort : H.preLift.ConShort := by
  dsimp [PreLift.ConShort, strategyEquivSystem, preLift,
    PreLift.liftShort, ResStrategy.res, res.val', ExtensionsAt.val']
  change H.x.val[2 * k] = _
  have hx := congr_arg Subtype.val <| subtree_compatible _ (Tree.take (2 * k) H.x)
    (a := H.x.val[2 * k]'H.hlvl) (by have := H.hlvl'; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) (by simp [Tree.take_mem])
  conv at hx => simp [stratMap'_short, strategyEquivSystem, ResStrategy.fromMap]
  simp_all only [ExtensionsAt.valT'_coe]
  have hbaseLen :
      (pInv (treeHom hyp) (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x))
        H.pInv_fixing_short).val.length = 2 * k := by
    rw [pInv_treeHom_val]
    · change (pInvTreeHomMap hyp (List.take (2 * k) H.x.val)).length = 2 * k
      rw [pInvTreeHomMap_len]
      simp [List.length_take, H.hlvl']
    · simp [take_coe]
  have hlast :
      ((H.R (pInv (treeHom hyp) (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x))
        H.pInv_fixing_short) H.pInv_isPosition_short).val'[2 * k]'(by
          let a := H.R (pInv (treeHom hyp)
            (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x))
            H.pInv_fixing_short) H.pInv_isPosition_short
          have hbaseLen' :
              (pInv (treeHom hyp) (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x))
                H.pInv_fixing_short).val.length = 2 * k := hbaseLen
          have htarget : a.val'.length = 2 * k + 1 := by
            calc
              a.val'.length =
                  (pInv (treeHom hyp)
                    (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x))
                    H.pInv_fixing_short).val.length + 1 := ExtensionsAt.val'_length a
              _ = 2 * k + 1 := by rw [hbaseLen']
          exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self (2 * k)) htarget.symm)).1 =
        (H.R (pInv (treeHom hyp) (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x))
          H.pInv_fixing_short) H.pInv_isPosition_short).val.1 := by
    exact congrArg Prod.fst (ExtensionsAt.val'_get_last_of_eq _ hbaseLen.symm)
  erw [hlast]
  have harg :
      pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take (2 * k) H.x))
        (H.pInv_fixing le_rfl) =
      pInv (treeHom hyp) (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x))
        H.pInv_fixing_short := by
    ext1
    rw [pInv_treeHom_val]
    · rw [pInv_treeHom_val]
      · change pInvTreeHomMap hyp (List.take (2 * k) H.x.val) =
          pInvTreeHomMap hyp (List.take (2 * k) H.x.val)
        rfl
      · change (List.take (2 * k) H.x.val).length ≤ 2 * k
        exact List.length_take_le (2 * k) H.x.val
    · change (List.take (2 * k) H.x.val).length ≤ 2 * k
      exact List.length_take_le (2 * k) H.x.val
  exact congrArg Prod.fst (Strategy.eval_val_congr H.R H.R rfl
    (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take (2 * k) H.x))
      (H.pInv_fixing le_rfl))
    (pInv (treeHom hyp) (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x))
      H.pInv_fixing_short)
    harg _)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toPreLift] def lift (h : 2 * k + 2 ≤ H.x.val.length) : Lift hyp where
  toPreLift := H.preLift
  h'lvl := h
  conShort := H.conShort
attribute [mfld_simps] lift_toPreLift
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extension (hp : IsPosition H.x.val Player.zero) :=
  (H.lift (by have := H.hlvl; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).extension hp ((strategyEquivSystem H.R).str _)
@[congr] lemma extension_val_congr {H H' : TreeLift hyp} (h : H = H') {hp} :
  (H.extension hp).val = (H'.extension (by subst h; exact hp)).val := by
  subst h
  rfl
@[simp] lemma lift_take hk h' : (H.take n hk).lift h'
  = (H.lift (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).take n
      (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) := by
  ext1; simp
lemma stratMap'_extend : stratMap' H.R (subtreeIncl _ H.x) = H.extension := by
  ext hp; dsimp [stratMap', stratMap]; split_ifs with h h'
  · change H.x.val.length ≤ 2 * k at h
    have := H.hlvl
    omega
  · rfl
  · cases h' H.conShort
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps!] def dropLast (h : 2 * k + 2 ≤ H.x.val.length) := H.take (H.x.val.length - 1) (by omega)
attribute [mfld_simps] dropLast_x_coe

lemma x_mem_tree h (hp : IsPosition H.x.val Player.one) :
  H.x.val[H.x.val.length - 1]'(by as_aux_lemma => have := H.hlvl; omega)
  = ((H.dropLast h).extension (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).val := by
  have hx := H.x.prop
  simp_rw (config := {singlePass := true})
    [H.x.val.eq_take_concat (H.x.val.length - 1) (by as_aux_lemma => have := H.hlvl; omega)] at hx
  replace hx := subtree_compatible _ (Tree.take _ H.x) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) hx
  change _ = stratMap' (H.dropLast h).R ⟨(H.dropLast h).x.val, _⟩ _ at hx
  erw [stratMap'_extend] at hx; apply_fun Subtype.val at hx; exact hx
lemma x_mem_tree' h (hp : IsPosition H.x.val Player.one) :
  H.preLift.x = ((H.dropLast h).extension (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).valT' := by
  ext1
  conv => simp [ExtensionsAt.val']
  rw [← H.x_mem_tree h hp, ← List.eq_take_concat]; omega

lemma conLong_or_lost : H.preLift.ConLong ∨ ∃ h, (H.lift h).Lost := by
  let ⟨n, hn⟩ := le_iff_exists_add.mp H.hlvl_le
  induction n generalizing H with
  | zero =>
    left
    rw [PreLift.ConLong, ← hn, List.drop_of_length_le (by simp)]
    exact (getTree_ne_and_pruned H.preLift.liftShort).1
  | succ n ih =>
    let Ht := H.dropLast (by omega)
    specialize ih Ht (by simp [Ht, hn])
    by_cases ih' : ∃ h, (Ht.lift h).Lost
    · right; use by omega
      have ⟨h', ih'⟩ := ih'; simp_rw [Ht, dropLast] at ih'
      rw [lift_take _ _ (by simpa [Ht] using h')] at ih'
      apply ih'.extend
    · left; conv at ih => simp [ih']
      by_cases hp : IsPosition H.x.val Player.zero
      · conv at ih => simp [PreLift.ConLong, Ht, dropLast, preLift_take, List.drop_take, hn]
        conv => simp [PreLift.ConLong, Ht, dropLast, preLift_take, List.drop_take, hn]
        rw [(H.x.val.drop (2 * k + 1)).eq_take_concat n (by simp [hn])]
        apply H.preLift.getTree_fair ih (by simp [IsPosition] at hp ⊢; omega) (by
          conv => simp [- List.getElem_drop]
          rw [← H.lift_toPreLift (by omega), Lift.liftShort_val_map]
          simpa [← List.take_add] using subtree_sub _ <| take_mem H.x)
      by_cases ih'' : ∃ h, (Ht.lift h).Losable
      · have hW : (Ht.lift (by dsimp [Ht]; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).Losable := ih''.2
        conv at ih' => simp
        have hm := H.x_mem_tree' (by as_aux_lemma => omega) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp hn ih ih' hp ih'' hW ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
        conv at hm => simp [extension, Lift.extension, hW, ih', Ht]
        generalize_proofs _ _ hL hp at hm
        convert (hL.extension_losable hp).1; ext1
        · exact hm
        · rfl
      · have hW : (Ht.lift (by dsimp [Ht]; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).Winnable :=
          fun hW ↦ ih'' ⟨by dsimp [Ht]; (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp hn ih ih' hp ih'' hW ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))), ⟨ih, hW⟩⟩
        have hm := H.x_mem_tree' (by as_aux_lemma => omega) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp hn ih ih' hp ih'' hW ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
        simp_rw [extension] at hm
        rw [Lift.extension_winnable _ _ _ hW] at hm
        convert hW.extension_conLong (by as_aux_lemma => dsimp [Ht] at *; (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp hn ih ih' hp ih'' hW hm ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
          ((strategyEquivSystem H.R).str _)
        ext1
        · ext1; simp_rw [hm]; rfl
        · rfl
variable {H} in
lemma lost_of_lost' {h} (hL : (H.lift h).Lost') : (H.lift h).Lost := by
    rcases H.conLong_or_lost with h' | h'
    · use hL; convert H.preLift.conLong_take (h := hL.mk.takeMin.hlvl) h'
      simp [Lift.LLift.takeMin]; congr; simpa using hL.mk.minLength_le
    · exact h'.2

lemma x_mem_tree_short' h' (h : n ≤ 2 * k) (hp : IsPosition (H.x.val.take n) Player.zero) :
    Tree.take (n + 1) (H.lift h').liftShort =
    (H.R (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
      (H.pInv_fixing h))
      (H.pInv_isPosition h hp)).valT' := by
  have hx := (Tree.take (n + 1) H.x).prop; have := H.hlvl
  rw [take_coe, ← List.take_concat_get' _ _ (by as_aux_lemma => omega)] at hx
  replace hx := subtree_compatible _ (Tree.take n H.x) hp hx
  simp only [Set.mem_singleton_iff] at hx
  rw [stratMap'_short _ _ _ (by
    simp only [subtreeIncl_coe, take_coe, List.length_take, min_le_iff, h, true_or])] at hx
  rcases h.lt_or_eq with h | rfl
  · have hvalT := congrArg (fun e ↦ e.valT') hx
    apply Fixing.inj (f := treeHom hyp) (ht := by
      apply Fixing.mon (f := treeHom hyp) (k := 2 * k) inferInstance
      rw [take_coe]
      exact (List.length_take_le (n + 1) (H.lift h').liftShort.val).trans (by omega))
    erw [take_apply (treeHom hyp), Lift.liftShort_lift]
    convert hvalT using 1
    case h.e'_2.h =>
      ext1
      conv => simp [take_coe, ExtensionsAt.valT', h.le]
      change List.take (n + 1) H.x.val =
        List.take n H.x.val ++ [H.x.val[n]]
      exact (List.take_concat_get' H.x.val n (by omega)).symm
    case h.e'_3.h =>
      exact (ExtensionsAt.map_valT' (f := treeHom hyp)
        (x := pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
          (H.pInv_fixing h.le))
        (y := (stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
        (h := by simp_rw [cancel_pInv_right])
        (a := H.R (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
          (H.pInv_fixing h.le)) (H.pInv_isPosition h.le hp))).symm
  · have harg :
        pInv (treeHom hyp) (Tree.take (2 * k) H.preLift.x) =
          pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take (2 * k) H.x))
            (H.pInv_fixing h) := by
      ext1
      rw [pInv_treeHom_val]
      · rw [pInv_treeHom_val]
        · change pInvTreeHomMap hyp (List.take (2 * k) H.x.val) =
            pInvTreeHomMap hyp (List.take (2 * k) H.x.val)
          rfl
        · change (List.take (2 * k) H.x.val).length ≤ 2 * k
          exact List.length_take_le (2 * k) H.x.val
      · change (List.take (2 * k) H.x.val).length ≤ 2 * k
        exact List.length_take_le (2 * k) H.x.val
    have hval := Strategy.eval_val_congr H.R H.R rfl
      (pInv (treeHom hyp) (Tree.take (2 * k) H.preLift.x))
      (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take (2 * k) H.x))
        (H.pInv_fixing h))
      harg H.preLift.pInv_take_position
    ext1
    conv => simp [← List.take_append_getElem, ExtensionsAt.val']
    constructor <;> (conv => simp [PreLift.liftShort, strategyEquivSystem, ResStrategy.res])
    · have htake :
          List.take (2 * k)
              (H.R (pInv (treeHom hyp) (Tree.take (2 * k) H.preLift.x))
                H.preLift.pInv_take_position).val' =
            (pInv (treeHom hyp) (Tree.take (2 * k) H.preLift.x)).val :=
        ExtensionsAt.val'_take_of_eq _ H.preLift.pInv_take_length.symm
      exact htake.trans (pInv_treeHom_val hyp _ (List.length_take_le _ _))
    · have hindex :
          2 * k <
            (H.R (pInv (treeHom hyp) (Tree.take (2 * k) H.preLift.x))
              H.preLift.pInv_take_position).val'.length := by
        let a := H.R (pInv (treeHom hyp) (Tree.take (2 * k) H.preLift.x))
          H.preLift.pInv_take_position
        have htarget : a.val'.length = 2 * k + 1 := by
          calc
            a.val'.length =
                (pInv (treeHom hyp) (Tree.take (2 * k) H.preLift.x)).val.length + 1 :=
              ExtensionsAt.val'_length a
            _ = 2 * k + 1 := by rw [H.preLift.pInv_take_length]
        exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self (2 * k)) htarget.symm
      have hlast :
          ((H.R (pInv (treeHom hyp) (Tree.take (2 * k) H.preLift.x))
            H.preLift.pInv_take_position).val'[2 * k]'hindex) =
            (H.R (pInv (treeHom hyp) (Tree.take (2 * k) H.preLift.x))
              H.preLift.pInv_take_position).val := by
        exact ExtensionsAt.val'_get_last_of_eq _ H.preLift.pInv_take_length.symm
      change ((H.R (pInv (treeHom hyp) (Tree.take (2 * k) H.preLift.x))
        H.preLift.pInv_take_position).val'[2 * k]'hindex) =
        (H.R (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take (2 * k) H.x))
          (H.pInv_fixing h)) (H.pInv_isPosition h hp)).val
      exact hlast.trans hval
lemma x_mem_tree_short h' (h : n ≤ 2 * k) (hp : IsPosition (H.x.val.take n) Player.zero) :
    (H.lift h').liftShort.val[n]'(by simpa [Nat.lt_iff_add_one_le]) =
    (H.R (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
      (H.pInv_fixing h))
      (H.pInv_isPosition h hp)).val := by
  have hget := congr_arg (fun x ↦ x.val[n]?) (H.x_mem_tree_short' h' h hp)
  conv at hget => simp
  apply Option.some_injective
  erw [← List.getElem?_eq_getElem (by simpa [Nat.lt_iff_add_one_le]), hget,
    List.getElem?_eq_getElem (by
      have hlen := h_length_pInv (f := treeHom hyp)
        ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x)) (H.pInv_fixing h)
      have hnbase :
          n = (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
            (H.pInv_fixing h)).val.length := by
        calc
          n = ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x)).val.length := by
            simp [subtreeIncl_coe, take_coe, List.length_take]
            omega
          _ = (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
              (H.pInv_fixing h)).val.length := hlen.symm
      rw [ExtensionsAt.val'_length]
      exact hnbase ▸ Nat.lt_succ_self _)]
  erw [ExtensionsAt.val'_get_last_of_eq _ (by
    have hlen := h_length_pInv (f := treeHom hyp)
      ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x)) (H.pInv_fixing h)
    calc
      n = ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x)).val.length := by
        simp [subtreeIncl_coe, take_coe, List.length_take]
        omega
      _ = (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
          (H.pInv_fixing h)).val.length := hlen.symm)]

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def WinnableOrLost := ∃ h, (H.lift h).Winnable ∨ (H.lift h).Lost
variable (hWL : H.WinnableOrLost)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
noncomputable def wLLift' := by
  classical
  exact
    if hW : (H.lift hWL.1).Winnable then
      hW.toWLift'
    else
      have hL : (H.lift hWL.1).Lost := by unfold WinnableOrLost at hWL; tauto
      hL.toLLift'
@[simp, mfld_simps] lemma wLLift'_to_lift : (H.wLLift' hWL).toLift = H.lift hWL.1 := by
  unfold wLLift'; split_ifs <;> rfl
lemma wLift'_eq_wLLift' {h} (hW : (H.lift h).Winnable) :
  hW.toWLift' = (H.wLLift' ⟨h, Or.inl hW⟩) := by
  unfold wLLift'; split_ifs <;> rfl
lemma lLift'_eq_wLLift' {h} (hL : (H.lift h).Lost) :
  hL.toLLift' = H.wLLift' ⟨h, Or.inr hL⟩ := by
  unfold wLLift'; split_ifs with h
  · cases h (hL.1.mk.losable h.conLong).2
  · rfl

lemma lift_mem_tree_short n (hn : n < 2 * k + 1) hp :
  (H.wLLift' hWL).liftVal[n]'(by as_aux_lemma => simp; have := H.hlvl; omega) =
  (H.R (Tree.take n ((H.wLLift' hWL).lift)) hp).val := by
  have hl := H.x.prop.2 (y := H.x.val.take n)
    (a := H.x.val[n]'(by as_aux_lemma => have := H.hlvl; omega))
    (by simpa using List.take_prefix _ _) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
  conv => lhs; rw [List.getElem_take' _ hn]
  simp only [WLLift.liftVal_take_short, wLLift'_to_lift]
  erw [H.x_mem_tree_short _ (by as_aux_lemma => omega)
    (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp hWL hn hp hl ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))]
  congr!
  apply Fixing.inj (f := treeHom hyp) (ht := by
    apply Fixing.mon (f := treeHom hyp) (k := 2 * k) inferInstance
    have hlen := h_length_pInv (f := treeHom hyp)
      ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
      (H.pInv_fixing (by omega))
    calc
      (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
          (H.pInv_fixing (by omega))).val.length =
        ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x)).val.length := hlen
      _ ≤ 2 * k := by
        simp [subtreeIncl_coe, take_coe, List.length_take]
        omega)
  ext1
  rw [cancel_pInv_right]
  erw [take_apply (treeHom hyp), WLLift'.lift_lift]
  simp [subtreeIncl_coe, take_coe, wLLift'_to_lift]
lemma wLift'_eq_wLLift'_long {h} (hW : (H.lift h).Winnable) hp :
  (H.R (Tree.take n hW.toWLift'.lift) hp).val
  = (H.R (Tree.take n (H.wLLift' ⟨h, Or.inl hW⟩).lift)
    (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).val := by
  simp_rw [wLift'_eq_wLLift']
lemma lLift'_eq_wLLift'_long {h} (hL : (H.lift h).Lost) hp :
  (H.R (Tree.take n hL.toLLift'.lift) hp).val
  = (H.R (Tree.take n (H.wLLift' ⟨h, Or.inr hL⟩).lift)
    (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).val := by
  simp_rw [lLift'_eq_wLLift']

lemma get_eq_get_take (hn : n < H.x.val.length) (hk : 2 * k ≤ n) : H.x.val[n] =
  (H.take (n + 1) (by as_aux_lemma => omega)).x.val[
    (H.take (n + 1) (by as_aux_lemma => omega)).x.val.length - 1]'
    (by as_aux_lemma => simp; omega) := by simp; congr; omega
lemma wLift_mem_tree h (hW : (H.lift h).Winnable) : hW.toWLift'.liftVal ∈ H.R.pre.subtree := by
  apply subtree_induction (S := ⊤) (by simpa using hW.toWLift'.hlift)
  intro n _ _ _ _; rcases lt_or_ge n (2 * k + 1) with hn' | hn'
  · change _ = H.R (Tree.take n hW.toWLift'.lift) _; ext1
    simp_rw [wLift'_eq_wLLift', wLift'_eq_wLLift'_long]
    apply H.lift_mem_tree_short _ _ hn'
  · apply extensionsAt_ext_fst (x := Tree.take n hW.toWLift'.lift) _ _
      (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hW hn h_1 hp h_2 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
    conv => simp; rw [H.get_eq_get_take _ (by as_aux_lemma => omega),
      x_mem_tree _ (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hW hn h_1 hp h_2 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hW hn h_1 hp h_2 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))]
    unfold extension
    rw [Lift.extension_winnable (h := by as_aux_lemma => simpa [dropLast] using hW.take _ _)]
    conv => simp [WLLift'.extensionMap, WLLift'.extension, strategyEquivSystem]
    congr! 1
    apply Strategy.eval_val_congr
    · rfl
    · ext1
      simp only [dropLast, take_coe, take_trans, lift_take, WLLift'.lift_coe,
        Lift.Winnable.toWLift'_toWLLift, Lift.liftVal_take, subtreeIncl_coe,
        List.take_eq_take_iff]
      (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hW hn h_1 hp h_2 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
--show statements about extension map in common setting?
lemma lLift_mem_tree h (hL : (H.lift h).Lost) : hL.toLLift'.liftVal ∈ H.R.pre.subtree := by
  apply subtree_induction (S := ⊤) (by simpa using hL.toLLift'.hlift)
  intro n hn _ _ _
  simp only [Lift.Lost.toLLift'_toWLLift]
  rcases lt_or_ge n (2 * k + 1) with hn' | hn'
  · change _ = H.R (Tree.take n hL.toLLift'.lift) _; apply Subtype.ext
    simp_rw [lLift'_eq_wLLift'_long, ← H.lift_mem_tree_short ⟨h, Or.inr hL⟩ _ hn',
      ← lLift'_eq_wLLift' _ hL]; rfl
  by_cases hL' : (((H.take n (by as_aux_lemma => omega))).lift
      (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hL hn h_1 hp h_2 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))).Lost'
  · apply extensionsAt_ext_fst (x := Tree.take n hL.toLLift'.lift) _ _
      (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hL hn h_1 hp h_2 hn' hL' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
    conv => simp
    generalize_proofs --not for performance
    rw [H.get_eq_get_take _ (by as_aux_lemma => omega),
      x_mem_tree _ (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hL hn h_1 hp h_2 hn' hL' pf pf_1 pf_2 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hL hn h_1 hp h_2 hn' hL' pf pf_1 pf_2 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))]
    dsimp [extension, Lift.extension]; split
    · conv => simp [WLLift'.extensionMap, WLLift'.extension, strategyEquivSystem]
      congr! 1
      apply Strategy.eval_val_congr
      · rfl
      · ext1
        simp only [dropLast, take_x, take_coe, List.length_take, take_trans, lift_take,
          subtreeIncl_coe, WLLift'.lift_coe]
        generalize_proofs _ prf
        simp (disch := omega) only [min_eq_left, min_eq_right] at prf
        change _ = ((H.lift h).extend' prf.1).toWLLift.liftVal.take n
        simp only [Lift.Lost.toLLift'_toWLLift]
        have hnx : n < H.x.val.length := by
          simpa [Lift.Lost.toLLift'_toWLLift] using hn
        convert (Lift.liftVal_extend' prf.1).symm using 2
        · ext1
          · simp [hnx]
          · simp [Lift.LLift.toWLLift, Lift.Lost'.mk, Lift.LLift.takeMin, take_coe, hnx,
              ]
        all_goals omega
    · rename_i _ hif; cases hif (lost_of_lost' (by
        conv at hL' => simp [dropLast]
        conv => simp [dropLast]
        convert hL'; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
  · simp at hn
    apply extensionsAt_eq_of_lost (x := Tree.take n hL.toLLift'.lift) hL.toLLift'.lift
      (List.take_prefix _ _) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hL hn_1 h_1 hp h_2 hn' hL' hn ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
    · unfold Lift.Lost' at hL'; convert hL' using 2
      · change (treeHom hyp (Tree.take n hL.toLLift'.lift)).val =
          ((H.take n (by omega)).lift (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hL hn_1 h_1 hp h_2 hn' hL' hn ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))).x.val
        rw [take_apply (treeHom hyp)]
        rw [WLLift'.lift_lift]
        simp [Lift.Lost.toLLift'_toWLLift, take_coe, lift_take]
      · (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
    · let hLost := hL
      have hLost' := hLost.1
      unfold Lift.Lost' at hLost'
      convert hLost' using 1
      · change (treeHom hyp hLost.toLLift'.lift).val = (H.lift h).x.val
        rw [WLLift'.lift_lift]
        simp [Lift.Lost.toLLift'_toWLLift]
      · (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))

lemma losable_subtree {h} (hL : (H.lift h).Losable) (hnL : ¬ ∃ h', ((H.dropLast h).lift h').Lost) :
  H.x.val.drop (2 * k + 1 + hL.2.num) ∈ hL.2.strat.pre.subtree := by
  apply subtree_induction (S := ⊤) (by
    refine ⟨?_, ?_⟩
    · simp only [lift_toPreLift, preLift_x_coe, residual_tree, mem_subAt,
        List.drop_take_append_drop]
      exact hL.1
    · intros
      exact Set.mem_univ _)
  intro n hn _ _ _
  conv at hn => simp
  conv => simp
  have htr := (H.take (2 * k + 1 + hL.2.num + n + 1) (by as_aux_lemma => omega)).x_mem_tree
    (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hL hnL hn_1 hn h_1 hp h_2 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hL hnL hn_1 hn h_1 hp h_2 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))); conv at htr => simp
  simp (disch := omega) only [min_eq_left, Nat.add_sub_cancel] at htr
  apply Subtype.ext; dsimp; rw [htr]
  simp only [dropLast, take_x, take_coe, List.length_take, take_trans, tsub_le_iff_right,
    min_le_iff, le_add_iff_nonneg_right, zero_le, true_or, min_eq_right, lift_toPreLift,
    preLift_x_coe]; simp (disch := omega) only [min_eq_left, Nat.add_sub_cancel]
  generalize_proofs pf1 pf2
  have : ((H.take (2 * k + 1 + pf1.num + n) pf2).lift (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).Losable :=
    hL.take (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
  dsimp [extension, Lift.extension]; split_ifs with hi
  · cases hnL ⟨by (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h hL hnL hn_1 hn h_1 hp h_2 htr pf1 pf2 pf pf_1 pf_2 pf_3 this hi ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))), by
      apply hi.lost_of_le
      conv => simp [dropLast]
      exact (Lift.take_le_take _ _ _).mpr (Or.inl (by
        rw [hL.2.prefix_num (by simp) (by simp) rfl]
        have hbound : n + (2 * k + 1 + hL.2.num) < H.x.val.length := by
          exact Nat.lt_sub_iff_add_lt.mp hn
        omega))
      ⟩
  · symm; unfold Lift.Losable.extension Lift.Losable.a Lift.Losable.x'
    apply this.2.prefix_strat_apply' ((List.take_prefix _ _).drop _) (by simp) rfl
    · conv => simp [List.take_drop]
      congr 2
      generalize_proofs pf3
      exact pf3.prefix_num ((List.take_prefix _ _).drop _) rfl rfl
end TreeLift

end «Section1»
end GaleStewartGame.BorelDet.Zero

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.Zero.Strat. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.Zero.Strat

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame.BorelDet.Zero
open Stream'.Discrete Descriptive Tree Game PreStrategy Covering
open CategoryTheory

variable {A : Type*} {G : Game A} {k : ℕ} {hyp : Hyp G k} {m n : ℕ}

noncomputable section «Section1»

variable {R : Strategy (gameAsTrees hyp).2 Player.zero} (y : body (stratMap' R).pre.subtree)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def bodyTake (n : ℕ) : TreeLift hyp where
  R := R
  x := body.take (2 * k + 2 + n) y
  hlvl := by simp; omega
@[simp] lemma bodyTake_take (h : 2 * k + 2 ≤ m) :
  (bodyTake y n).take m (by omega) = bodyTake y (min (m - (2 * k + 2)) n) := by
  ext1 <;> simp; congr; omega
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps!] def takeLift (n : ℕ) := (bodyTake y n).lift (by simp)
attribute [mfld_simps] bodyTake_x takeLift_x_coe
@[simp] lemma takeLift_mono : takeLift y m ≤ takeLift y n ↔ m ≤ n := by
  constructor <;> intro h
  · simpa using PreLift.length_mono h
  · ext1
    · ext1; simp [h]
    · rfl
@[simp] lemma takeLift_game : (takeLift y n).game = (takeLift y 0).game := by
  have h := Lift.eq_take_of_le <| (takeLift_mono y).mpr (Nat.zero_le n)
  rw [← h, Lift.take_toPreLift, PreLift.game_take]
lemma losable_of_losable_not_lost n (hL : (takeLift y n).Losable)
  (h' : ∀ m, ¬ (takeLift y m).Lost) m (hm : hL.2.num ≤ m + 1) : (takeLift y m).Losable := by
  have hc m : (takeLift y m).ConLong := by
    have := (bodyTake y m).conLong_or_lost; tauto
  use hc m; by_cases hW : WinningPrefix (takeLift y m).game Player.one
    ((body.take (2 * k + 2 + m) y).val.drop (2 * k + 1))
  · exact hW
  · have : hL.2.num ≤ n + 1 := by
      have hnum := hL.2.num_le_length
      have hlen : (List.drop (2 * k + 1) (takeLift y n).x.val).length = n + 1 := by
        simp
        omega
      exact hlen ▸ hnum
    let pnum := hL.2.num
    have hpnum : pnum ≤ n + 1 := this
    have hpnum_def : hL.2.num = pnum := rfl
    have hpmax : 1 ≤ max 1 pnum := le_max_left 1 pnum
    have hpmax_le_n : max 1 pnum ≤ n + 1 := by omega
    have hpmax_le_m : max 1 pnum ≤ m + 1 := by omega
    have htakeLen :
        2 * k + 2 + (2 * k + 1 + max 1 pnum - (2 * k + 2)) =
          min (2 * k + 2 + n) (2 * k + 1 + hL.2.num + (1 - pnum)) := by
      rw [hpnum_def]
      by_cases hpzero : pnum = 0
      · simp [hpzero]
      · have hpone : 1 ≤ pnum := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hpzero)
        have hpmax_eq : max 1 pnum = pnum := max_eq_right hpone
        simp [hpmax_eq]
        omega
    have hW : (takeLift y m).Winnable := hW
    replace hW := hW.take (2 * k + 1 + max 1 pnum) (by omega)
    replace hL := hL.take (n := 1 - pnum) (by
      by_cases hpzero : pnum = 0
      · simp [pnum, hpzero]
      · have hpone : 1 ≤ pnum := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hpzero)
        omega)
    simp_rw [takeLift] at hW hL
    rw [← TreeLift.lift_take _ (by omega) (by simp; omega)] at hW
    rw [← TreeLift.lift_take _ (by
      change 2 * k < 2 * k + 1 + pnum + (1 - pnum)
      by_cases hpzero : pnum = 0
      · omega
      · have hpone : 1 ≤ pnum := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hpzero)
        omega) (by
      conv => simp
      change 2 * k + 2 ≤ 2 * k + 1 + pnum + (1 - pnum)
      by_cases hpzero : pnum = 0
      · omega
      · have hpone : 1 ≤ pnum := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hpzero)
        omega)] at hL
    simp (disch := omega) only [bodyTake_take, min_eq_left] at hW hL
    cases hW (by
      convert hL.2 using 6
      all_goals
        ext1 <;> (conv => simp)
        try trivial
        rw [htakeLen]
        rfl)
lemma body_lost_of_losable n (h : (takeLift y n).Losable) (h' : ∀ m, ¬ (takeLift y m).Lost) :
  ⟨y.val, body_mono (subtree_sub _) y.prop⟩ ∉ G.payoff := by
  have hL := losable_of_losable_not_lost y n h h'
  have hb : (body.drop (2 * k + 1 + h.2.num) y).val ∈ body h.2.strat.pre.subtree := by
    apply mem_body_of_take (n + 1); intro m hm
    have := (bodyTake y (h.2.num + m - 1)).losable_subtree (h := by simp) (hL _ (by omega)) (by
      simp only [TreeLift.dropLast, takeLift_game, takeLift_x_coe, bodyTake_x,
        body.take_coe, Stream'.length_take, Nat.succ_add_sub_one, TreeLift.take_x,
        take_coe, Stream'.take_take, not_exists]
      intro h
      conv at h => simp
      simp_rw [bodyTake_take y h]; apply h')
    generalize_proofs pf1 pf2 pf3 at this
    simp only [takeLift_x_coe, bodyTake_x, body.take_coe, TreeLift.lift_toPreLift,
      TreeLift.preLift_x_coe, takeLift_game] at this
    generalize_proofs at this
    conv => simp [Stream'.take_drop]
    generalize_proofs pf4 pf5
    have hsub : pf3.strat.pre.subtree = pf1.strat.pre.subtree := by
      exact pf1.prefix_strat_subtree
        (((Stream'.take_prefix _ _ _).mpr (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).drop _)
        (by as_aux_lemma => change _ = (takeLift y _).game; simp) rfl
    convert (hsub ▸ this) using 3
    · symm; apply WinningPrefix.prefix_num _
        (((Stream'.take_prefix _ _ _).mpr (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).drop _)
        (by change _ = (takeLift y _).game; simp) rfl
    · omega
  have hw := h.2.strat_winning hb
  generalize_proofs at hw
  simp only [takeLift_game, takeLift_x_coe, Player.payoff_residual,
    Player.residual_residual, List.length_append, List.length_take, List.length_drop,
    Stream'.length_take, div_add_self, Player.residual_even, Player.payoff_one,
    Set.preimage_compl] at hw
  simp only [takeLift_game, body.drop_coe, Set.mem_image, Subtype.exists,
    exists_and_right, exists_eq_right] at hw
  replace hw := hw.2; conv at hw => simp [PreLift.game_payoff, Nat.add_mod]
  generalize_proofs pf at hw
  have : ((y.val.take (2 * k + 2 + n)).drop (2 * k + 1)).take pf.num
    ++ₛ y.val.drop (2 * k + 1 + pf.num) = y.val.drop (2 * k + 1) := by
    have hnat : 2 * k + 2 + n = (2 * k + 1) + (1 + n) := by omega
    rw [← Stream'.drop_drop]
    conv => lhs; lhs; rhs; rw [hnat, ← Stream'.take_drop]
    rw [Stream'.take_take]
    have : pf.num ≤ 1 + n := by
      have := h.2.num_le_length; simp_rw [takeLift_game] at this; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
    simp [this, - Stream'.drop_drop]
  have hmem_tail : y.val.drop (2 * k + 1) ∈ body (takeLift y 0).game.tree := by
    apply mem_body_of_take (h.2.num + 1)
    intro n _
    convert (hL (n - 1) (by omega)).1
    · conv => simp [PreLift.ConLong, - Function.iterate_succ, Stream'.take_drop]
      congr! 3
      omega
  intro hy_pay
  apply hw
  constructor
  · change Stream'.take (2 * k + 1) y.val ++ₛ
        (List.take pf.num (List.drop (2 * k + 1) (Stream'.take (2 * k + 2 + n) y.val)) ++ₛ
          Stream'.drop (2 * k + 1 + pf.num) y.val) ∈ body G.tree
    rw [this, Stream'.append_take_drop]
    exact body_mono (subtree_sub _) y.prop
  · refine ⟨⟨y.val, body_mono (subtree_sub _) y.prop⟩, hy_pay, ?_⟩
    change y.val = Stream'.take (2 * k + 1) y.val ++ₛ
      (List.take pf.num (List.drop (2 * k + 1) (Stream'.take (2 * k + 2 + n) y.val)) ++ₛ
        Stream'.drop (2 * k + 1 + pf.num) y.val)
    rw [this, Stream'.append_take_drop]
lemma lost_of_body_lost (hy : ⟨y.val, body_mono (subtree_sub _) y.prop⟩ ∉ G.payoff) :
  ∃ m, (takeLift y m).Lost := by
  rw [← Subtype.val_injective.mem_set_image,
    ← (isClosed_image_payoff.mp hyp.closed).closure_eq,
    mem_closure_iff_nhds_basis (hasBasis_principalOpen y.val)] at hy
  conv at hy => simp
  obtain ⟨x, hx1, hx2⟩ := hy; use x.length
  apply TreeLift.lost_of_lost'; unfold Lift.Lost'
  rw [wonPosition_iff_disjoint, ← Set.subset_empty_iff]
  intro z ⟨h1, h2⟩
  conv at h1 => simp
  conv at h2 => simp
  apply hx2 z
  · exact h2.2
  · apply principalOpen_mono _ h1
    rw [principalOpen_iff_restrict] at hx1; rw [hx1]; simp
  · exact h2.1
lemma lost_of_losable n (h : (takeLift y n).Losable) : ∃ m, (takeLift y m).Lost := by
  by_cases h' : ∃ m, (takeLift y m).Lost
  · exact h'
  · exact lost_of_body_lost y (body_lost_of_losable y n h (by push Not at h'; exact h'))

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def wonLift (h : ∀ n, (takeLift y n).Winnable) : body R.pre.subtree :=
  bodyEquivSystem.inv.app ⟨_, R.pre.subtree⟩ ⟨fun k ↦
  ⟨(h k).toWLift'.liftVal.take k, ⟨take_mem ⟨_, (bodyTake y k).wLift_mem_tree _ _⟩, by
    rw [List.length_take, min_eq_left]
    change k ≤ (h k).toWLift'.toWLLift.liftVal.length
    rw [WLLift.liftVal_length]
    simp⟩⟩, fun k ↦
    ((Lift.wLift_liftVal_mono ((takeLift_mono y).mpr (Nat.le_succ _))).take k).trans (by
      convert List.take_prefix k (List.take (k + 1) (takeLift y (k + 1)).toWLift.liftVal)
        using 1
      simp only [List.take_take, min_eq_left (Nat.le_succ k)])⟩
lemma wonLift_map h :
  (bodyFunctor.map π ⟨(wonLift y h).val, body_mono R.pre.subtree_sub (wonLift y h).prop⟩).val
  = y.val := by
  rw [treeHom_body]
  ext n'
  simp only [wonLift]
  let hlong : (takeLift y (n' + 1)).Winnable := h (n' + 1)
  change ((List.take (n' + 1) hlong.toWLift'.liftVal)[n']).1 = y.val n'
  rw [List.getElem_take]
  rw [WLLift.liftVal_lift_get]; simp [Stream'.get]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def lostLift (h : (takeLift y n).Lost) : body R.pre.subtree :=
  have h' k : (takeLift y (n + k)).Lost := h.lost_of_le ((takeLift_mono y).mpr (by omega))
  bodyEquivSystem.inv.app ⟨_, R.pre.subtree⟩ ⟨fun k ↦
  ⟨(h' k).toLLift'.liftVal.take k, ⟨take_mem ⟨_, (bodyTake y (n + k)).lLift_mem_tree _ _⟩, by
    rw [List.length_take, min_eq_left]
    change k ≤ (h' k).toLLift'.toWLLift.liftVal.length
    rw [WLLift.liftVal_length]
    simp
    omega⟩⟩, fun k ↦
    ((Lift.lLift_liftVal_mono (h' k).1 ((takeLift_mono y).mpr (Nat.le_succ _))).take k).trans
      (by
        convert List.take_prefix k (List.take (k + 1) (h' (k + 1)).toLLift'.liftVal) using 1
        simp [List.take_take])⟩
lemma lostLift_map (h : (takeLift y n).Lost) :
  (bodyFunctor.map π ⟨(lostLift y h).val, body_mono R.pre.subtree_sub (lostLift y h).prop⟩).val
  = y.val := by
  rw [treeHom_body]
  ext n'
  simp only [lostLift]
  let hlong : (takeLift y (n + (n' + 1))).Lost :=
    h.lost_of_le ((takeLift_mono y).mpr (by omega))
  change ((List.take (n' + 1) hlong.toLLift'.liftVal)[n']).1 = y.val n'
  rw [List.getElem_take]
  rw [WLLift.liftVal_lift_get]; simp [Stream'.get]

lemma body_stratMap :
  ∃ x : body R.pre.subtree, (bodyFunctor.map π
    ⟨x.val, body_mono R.pre.subtree_sub x.prop⟩).val = y.val :=
  by
  classical
  exact if h : ∀ n, (takeLift y n).Winnable then ⟨wonLift y h, wonLift_map y h⟩
  else by
    obtain ⟨n, h⟩ := by simpa using h
    let ⟨n, h⟩ : ∃ n, (takeLift y n).Lost :=
      if h' : (takeLift y n).Lost then ⟨n, h'⟩
      else lost_of_losable y n ⟨by have := (bodyTake y n).conLong_or_lost; tauto, of_not_not h⟩
    exact ⟨lostLift y h, lostLift_map y h⟩

end «Section1»
end GaleStewartGame.BorelDet.Zero

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.One.PreLift. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.One.PreLift

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame.BorelDet.One
open Stream'.Discrete Descriptive Tree Game PreStrategy Covering
open CategoryTheory

variable {A : Type*} {G : Game A} {k m n : ℕ} {hyp : Hyp G k}

noncomputable section «Section1»

variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[ext] structure PreLift where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  x : G.tree
  hlvl : 2 * k < x.val.length (α := no_index _)
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  R : ResStrategy (gameAsTrees hyp) Player.one (2 * k + 1)
namespace PreLift
variable (H : PreLift hyp)
attribute [simp] hlvl
lemma hlvl_le : 2 * k + 1 ≤ H.x.val.length (α := no_index _) := by simp
@[simp] lemma hlvl' : 2 * k ≤ H.x.val.length (α := no_index _) := by linarith [H.hlvl]
lemma pInv_take_length :
    (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val.length (α := no_index _) = 2 * k := by
  rw [pInv_treeHom_val]
  · change (pInvTreeHomMap hyp (List.take (2 * k) H.x.val)).length = 2 * k
    rw [pInvTreeHomMap_len]
    simp
  · simp
lemma gameTree_eq :
    subAt (getTree' hyp (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val)
      [H.x.val[2 * k]'H.hlvl] =
  subAt G.tree (H.x.val.take (2 * k + 1)) := by
  rw [pInv_treeHom_val]
  · rw [getTree_pInvTreeHomMap, Game.residual_tree, subAt_append]
    congr 1
    change List.take (2 * k) H.x.val ++ [H.x.val[2 * k]] =
      List.take (2 * k + 1) H.x.val
    exact H.x.val.take_concat_get' (2 * k) H.hlvl
  · simp

/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def take (n : ℕ) (h : 2 * k < n) : PreLift hyp where
  x := Tree.take n H.x
  hlvl := by simp [h]
  R := H.R
attribute [mfld_simps] take_x
lemma take_of_length_le {h} (h' : H.x.val.length ≤ n) : H.take n h = H := by
  ext1 <;> [ext1; skip] <;> simp [h']
@[simp] lemma take_rfl : H.take (H.x.val.length (α := no_index _)) H.hlvl = H :=
  H.take_of_length_le le_rfl
@[simp] lemma take_trans hm hn : (H.take m hm).take n hn
  = H.take (min m n) (by as_aux_lemma => omega) := by
  ext1 <;> simp [min_comm]

@[simps] instance : LE (PreLift hyp) where
  le p q := q.take p.x.val.length p.hlvl = p
lemma length_mono {p q : PreLift hyp} (h : p ≤ q) : p.x.val.length ≤ q.x.val.length := by
  -- This is not registered as a `gcongr` lemma because of the dependent projections.
  rw [← h]; simp
instance : PartialOrder (PreLift hyp) where
  le_refl := by simp
  le_trans _ _ _ pq qr := by have := length_mono pq; rw [← qr] at pq; simpa [this] using pq
  le_antisymm _ _ pq qp := by
    ext1 <;> [ext1; skip] <;> rw [← pq]
    · simpa using length_mono qp
    · simp
lemma take_le {h} : H.take n h ≤ H := by
  dsimp [LE.le]
  ext1
  · ext1
    simp [PreLift.take]
  · rfl
lemma take_le_take hm hn : H.take m hm ≤ H.take n hn ↔ m ≤ n ∨ H.x.val.length ≤ n := by
  (conv => lhs; dsimp [LE.le]); simp [PreLift.ext_iff]
end PreLift

variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[ext (flat := false)] structure Lift extends PreLift hyp where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  liftTree : tree A
  htree : ∃ S : QuasiStrategy (subAt G.tree (x.val.take (2 * k + 1))) Player.one,
    liftTree = S.1.subtree
@[simps] instance : Preorder (Lift hyp) where
  le p q := p.toPreLift ≤ q.toPreLift
  le_refl _ := le_rfl (α := PreLift hyp)
  le_trans _ _ _ := le_trans (α := PreLift hyp)
namespace Lift
variable (H : Lift hyp)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def liftVeryShort : gameTree hyp where
  val := (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val ++
    [⟨H.x.val[2 * k]'H.hlvl, H.liftTree⟩]
  property := by
    apply (gameTree_concat (hyp := hyp)
      (x := (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val)
      (a := ⟨H.x.val[2 * k]'H.hlvl, H.liftTree⟩)).mpr
    constructor
    · exact (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).prop
    · have hlen : (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val.length = 2 * k :=
        H.toPreLift.pInv_take_length
      rw [validExt_zero hlen]
      constructor
      · rw [pInv_treeHom_val]
        · rw [getTree_pInvTreeHomMap]
          change List.take (2 * k) H.x.val ++ [H.x.val[2 * k]] ∈ G.tree
          rw [H.x.val.take_concat_get' (2 * k) H.hlvl]
          exact Tree.take_mem H.x
        · simp
      · rw [H.gameTree_eq]
        exact H.htree
@[simp, mfld_simps] lemma liftVeryShort_length :
  H.liftVeryShort.val.length (α := no_index _) = 2 * k + 1 := by
  simp only [liftVeryShort]
  change List.length ((pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val ++
    [⟨H.x.val[2 * k]'H.hlvl, H.liftTree⟩]) = 2 * k + 1
  rw [List.length_append, H.toPreLift.pInv_take_length]
  simp
@[simp] lemma liftVeryShort_val_map :
  H.liftVeryShort.val.map (α := no_index _) Prod.fst = H.x.val.take (2 * k + 1) := by
  calc
    H.liftVeryShort.val.map Prod.fst =
        (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val.map Prod.fst ++
          [H.x.val[2 * k]] := by
      change List.map Prod.fst
          ((pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val ++
            [⟨H.x.val[2 * k], H.liftTree⟩]) =
        (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val.map Prod.fst ++
          [H.x.val[2 * k]]
      exact (List.map_append (f := Prod.fst)
        (l₁ := (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val)
        (l₂ := [⟨H.x.val[2 * k], H.liftTree⟩])).trans (by rfl)
    _ = H.x.val.take (2 * k) ++ [H.x.val[2 * k]] := by
      congr 1
      change (treeHom hyp (pInv (treeHom hyp) (Tree.take (2 * k) H.x))).val =
        H.x.val.take (2 * k)
      rw [cancel_pInv_right]
      rfl
    _ = H.x.val.take (2 * k + 1) := by
      rw [show 2 * k + 1 = 2 * k + 1 by rfl]
      exact H.x.val.take_concat_get' (2 * k) (by have := H.hlvl; omega)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def liftShort : gameTree hyp := (H.R H.liftVeryShort
  (by
    change H.liftVeryShort.val.length % 2 = Player.one.toNat
    rw [H.liftVeryShort_length]
    (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
  (by
    change H.liftVeryShort.val.length ≤ 2 * k + 1
    rw [H.liftVeryShort_length])).valT'
@[simp, mfld_simps] lemma liftShort_length :
  H.liftShort.val.length (α := no_index _) = 2 * k + 2 := by
  have hlen := ExtensionsAt.val'_length
    (H.R H.liftVeryShort (by
      change H.liftVeryShort.val.length % 2 = Player.one.toNat
      rw [H.liftVeryShort_length]
      (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) (by
      change H.liftVeryShort.val.length ≤ 2 * k + 1
      rw [H.liftVeryShort_length]))
  change
    (H.R H.liftVeryShort (by
      change H.liftVeryShort.val.length % 2 = Player.one.toNat
      rw [H.liftVeryShort_length]
      (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) (by
      change H.liftVeryShort.val.length ≤ 2 * k + 1
      rw [H.liftVeryShort_length])).val'.length = 2 * k + 2
  rw [hlen]
  change H.liftVeryShort.val.length + 1 = 2 * k + 2
  rw [H.liftVeryShort_length]
@[simp] lemma liftShort_val_take :
  H.liftShort.val.take (α := no_index _) (2 * k + 1) = H.liftVeryShort := by
  exact ExtensionsAt.val'_take_of_eq _ H.liftVeryShort_length.symm
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def liftVal := if H.x.val.length = 2 * k + 1 then H.liftVeryShort.val
  else H.liftShort.val ++
  (H.x.val.drop (2 * k + 2)).zipInitsMap
    (fun a y ↦ ⟨a, subAt (getTree' hyp H.liftShort.val) y⟩)
lemma liftVal_very_short (h : H.x.val.length = 2 * k + 1) : H.liftVal = H.liftVeryShort.val := by
  unfold liftVal; split_ifs; rfl
@[simp, mfld_simps] lemma liftVal_length :
  H.liftVal.length (α := no_index _) = H.x.val.length := by
  have := H.hlvl; simp_rw [liftVal]; split_ifs <;> (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma liftVal_take_short (h : 2 * k + 2 ≤ H.x.val.length) :
  H.liftVal.take (α := no_index _) (2 * k + 2) = H.liftShort.val := by
  unfold liftVal; split_ifs
  · omega
  · simp
@[simp] lemma liftVal_take_veryShort :
  H.liftVal.take (α := no_index _) (2 * k + 1) = H.liftVeryShort.val := by
  conv => simp [liftVal, liftShort]
  split_ifs
  · simp
  · rw [List.take_append_of_le_length (by
      change 2 * k + 1 ≤ H.liftShort.val.length
      rw [H.liftShort_length]
      omega)]
    exact H.liftShort_val_take
@[simp] lemma liftVal_take_init (h : n ≤ 2 * k) :
  H.liftVal.take (α := no_index _) n = pInvTreeHomMap hyp (H.x.val.take n) := by
  have hmin : n = min n (2 * k + 1) := by omega
  rw [hmin, ← List.take_take, liftVal_take_veryShort]
  simp only [liftVeryShort]
  calc
    List.take n ((pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val ++
        [⟨H.x.val[2 * k]'H.hlvl, H.liftTree⟩]) =
        List.take n (pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val := by
      exact List.take_append_of_le_length (by
        rw [H.toPreLift.pInv_take_length]
        exact h)
    _ = pInvTreeHomMap hyp (H.x.val.take (min n (2 * k + 1))) := by
      rw [pInv_treeHom_val]
      · change List.take n (pInvTreeHomMap hyp (List.take (2 * k) H.x.val)) =
          pInvTreeHomMap hyp (H.x.val.take (min n (2 * k + 1)))
        rw [pInvTreeHomMap, List.zipInitsMap_take]
        congr 1
        rw [List.take_take]
        rw [min_eq_left h, min_eq_left (by omega : n ≤ 2 * k + 1)]
      · simp
-- for u drop (2 * k + 1)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def PreWonPos (u : List A) := LosingCondition H.liftShort.val (by simp) ∧
  (∃ (h : u ≠ []), u[0]'(by simpa [List.length_pos_iff]) = H.liftShort.val[2 * k + 1].1) ∧
  getTree' hyp H.liftShort.val =
    pullSub (subAt G.tree (H.x.val.take (2 * k + 1) ++ u)) u.tail

/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toPreLift liftTree] def take (n : ℕ) (h : 2 * k + 1 ≤ n) : Lift hyp where
  toPreLift := H.toPreLift.take n (by omega)
  liftTree := H.liftTree
  htree := by
    obtain ⟨S, hS⟩ := H.htree; use cast (by simp [List.take_take, h]) S
    rw [hS]; symm; apply cast_subtree (by simp [List.take_take, h]) rfl
attribute [mfld_simps] take_toPreLift
lemma take_of_length_le {h} (h' : H.x.val.length ≤ n) : H.take n h = H := by
  ext1; apply PreLift.take_of_length_le <;> omega; rfl
@[simp] lemma take_rfl : H.take (H.x.val.length (α := no_index _)) H.hlvl = H :=
  H.take_of_length_le le_rfl
@[simp] lemma take_trans hm hn : (H.take m hm).take n hn = H.take (min m n) (by simp [*]) := by
  ext1
  · simp
  · rfl
@[simp] lemma liftVeryShort_take h : (H.take n h).liftVeryShort = H.liftVeryShort := by
  ext1
  simp only [liftVeryShort, take_toPreLift, take_liftTree, PreLift.take_x, take_coe]
  congr 1
  · rw [pInv_treeHom_val]
    · rw [pInv_treeHom_val]
      · change pInvTreeHomMap hyp (List.take (2 * k) (List.take n H.x.val)) =
          pInvTreeHomMap hyp (List.take (2 * k) H.x.val)
        rw [List.take_take, min_eq_left (by omega : 2 * k ≤ n)]
      · change (List.take (2 * k) H.x.val).length ≤ 2 * k
        exact List.length_take_le (2 * k) H.x.val
    · change (List.take (2 * k) (List.take n H.x.val)).length ≤ 2 * k
      exact List.length_take_le (2 * k) (List.take n H.x.val)
  · simp
@[simp] lemma liftShort_take h : (H.take n h).liftShort = H.liftShort := by
  apply tree_ext
  simpa [liftShort] using congrArg Subtype.val (ResStrategy.eval_valT'_congr' H.R H.R rfl
    (H.take n h).liftVeryShort H.liftVeryShort (H.liftVeryShort_take h) _ _)
@[simp] lemma liftVal_take n h :
  (H.take n h).liftVal = H.liftVal.take n := by
  unfold Lift.liftVal; split_ifs
  · simpa
  · have : n = 2 * k + 1 := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
    rw [List.take_append_of_le_length (by simp [this])]; simp [this]
  · (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
  · conv => simp [List.take_append, List.drop_take, List.zipInitsMap_take]
    have := H.hlvl; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma preWonPos_take h u :
  (H.take n h).PreWonPos u ↔ H.PreWonPos u := by simp [PreWonPos, List.take_take, h]
lemma take_le {h} : H.take n h ≤ H := H.toPreLift.take_le (h := h)
lemma take_le_take hm hn : H.take m hm ≤ H.take n hn ↔ m ≤ n ∨ H.x.val.length ≤ n :=
  H.toPreLift.take_le_take hm hn
lemma eq_take {H H' : Lift hyp} (h : H ≤ H') (ht : H.liftTree = H'.liftTree) :
  H = H'.take H.x.val.length (by simp) := by
  ext1
  · symm
    exact h
  · exact ht
lemma liftVal_mono {H H' : Lift hyp} (h : H ≤ H') (ht : H.liftTree = H'.liftTree) :
  H.liftVal <+: H'.liftVal := by rw [eq_take h ht]; simpa using List.take_prefix _ _

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Con := H.x.val.drop (2 * k + 1) ∈
  pullSub (getTree' hyp H.liftShort.val) [H.liftShort.val[2 * k + 1].1]
lemma Con.take h (h' : H.Con) : (H.take n h).Con := by
  simpa [Lift.Con, List.drop_take] using take_mem ⟨_, h'⟩
lemma con_of_short (h : H.x.val.length = 2 * k + 1) : H.Con := by
  simpa [Con, ← h] using (getTree_ne_and_pruned _).1
lemma con_short_long (h : 2 * k + 2 ≤ H.x.val.length) : H.Con ↔
  H.liftShort.val[2 * k + 1].1 = H.x.val[2 * k + 1] ∧
  H.x.val.drop (2 * k + 2) ∈ getTree' hyp H.liftShort.val := by
  simp [Con, pullSub, List.take_one_drop_eq_of_lt_length h, eq_comm]
  tauto
end Lift

variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[ext (flat := false)] structure Lift' extends Lift hyp where
  con : toLift.Con
instance : Preorder (Lift' hyp) where
  le p q := p.toLift ≤ q.toLift
  le_refl _ := le_rfl (α := Lift hyp)
  le_trans _ _ _ := le_trans (α := Lift hyp)
namespace Lift'
variable (H : Lift' hyp)
lemma conShort (h : 2 * k + 2 ≤ H.x.val.length) :
  H.liftShort.val[2 * k + 1].1 = H.x.val[2 * k + 1] :=
  ((H.con_short_long h).mp H.con).1
lemma conLong : H.x.val.drop (2 * k + 2) ∈ getTree' hyp H.liftShort.val := by
  simpa [add_comm, ← add_assoc] using H.con.2
@[simp] lemma liftShort_val_map (h : 2 * k + 2 ≤ H.x.val.length) :
  H.liftShort.val.map (α := no_index _) Prod.fst = H.x.val.take (2 * k + 2) := by
  rw [H.liftShort.val.eq_take_concat (2 * k + 1) (by simp)]
  calc
    List.map Prod.fst (List.take (2 * k + 1) H.liftShort.val ++
        [H.liftShort.val[2 * k + 1]]) =
        List.map Prod.fst (List.take (2 * k + 1) H.liftShort.val) ++
          [H.liftShort.val[2 * k + 1].1] := by
      exact (List.map_append (f := Prod.fst)
        (l₁ := List.take (2 * k + 1) H.liftShort.val)
        (l₂ := [H.liftShort.val[2 * k + 1]])).trans (by rfl)
    _ = H.x.val.take (2 * k + 1) ++ [H.x.val[2 * k + 1]] := by
      congr 1
      · exact congrArg (List.map Prod.fst) H.liftShort_val_take |>.trans
          H.liftVeryShort_val_map
      · exact congrArg List.singleton (H.conShort h)
    _ = H.x.val.take (2 * k + 2) := by
      exact H.x.val.take_concat_get' (2 * k + 1) (by omega)
@[simp] lemma liftVal_lift : H.liftVal.map (α := no_index _) Prod.fst = H.x.val := by
  unfold Lift.liftVal
  split_ifs with hshort
  · rw [H.liftVeryShort_val_map]
    exact List.take_of_length_le (by omega)
  · have hlong : 2 * k + 2 ≤ H.x.val.length := by
      have := H.hlvl
      omega
    let tail : List (upA hyp) :=
      (H.x.val.drop (2 * k + 2)).zipInitsMap
        (fun a y ↦ ⟨a, subAt (getTree' hyp H.liftShort.val) y⟩)
    change List.map Prod.fst (H.liftShort.val ++ tail) = H.x.val
    calc
      List.map Prod.fst (H.liftShort.val ++ tail) =
          H.liftShort.val.map Prod.fst ++ tail.map Prod.fst := by
        exact List.map_append (f := Prod.fst) (l₁ := H.liftShort.val) (l₂ := tail)
      _ = H.liftShort.val.map Prod.fst ++ H.x.val.drop (2 * k + 2) := by
        congr 1
        change List.map Prod.fst
            ((H.x.val.drop (2 * k + 2)).zipInitsMap fun a y ↦
              (a, subAt (getTree' hyp H.liftShort.val) y)) =
          H.x.val.drop (2 * k + 2)
        rw [← List.zipInitsMap_map]
        simp
      _ = H.x.val := by
        rw [H.liftShort_val_map hlong]
        exact List.take_append_drop (2 * k + 2) H.x.val
@[simp] lemma liftVal_lift_get (h : n < H.x.val.length) :
  (H.liftVal[n]'(by simp [h])).1 = H.x.val[n]'(by simpa) := by
  have hlift : n < H.liftVal.length := by simpa [H.liftVal_length] using h
  have hget := congrArg (fun xs ↦ xs[n]?) H.liftVal_lift
  change (H.liftVal.map Prod.fst)[n]? = H.x.val[n]? at hget
  rw [List.getElem?_eq_getElem (by simpa [List.length_map] using hlift)] at hget
  rw [List.getElem?_eq_getElem h] at hget
  have hget' := Option.some.inj hget
  rw [List.getElem_map] at hget'
  exact hget'

/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toLift] def take (n : ℕ) (h : 2 * k + 1 ≤ n) : Lift' hyp where
  toLift := H.toLift.take n (by omega)
  con := H.con.take _ _
attribute [mfld_simps] take_toLift
lemma take_of_length_le {h} (h' : H.x.val.length ≤ n) : H.take n h = H := by
  ext1; apply Lift.take_of_length_le <;> omega
@[simp] lemma take_rfl : H.take (H.x.val.length (α := no_index _)) H.hlvl = H :=
  H.take_of_length_le le_rfl
@[simp] lemma take_trans hm hn : (H.take m hm).take n hn = H.take (min m n) (by simp [*]) := by
  ext1; simp

/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def lift : gameTree hyp where
  val := H.liftVal
  property := by
    let ⟨n, hn⟩ := le_iff_exists_add.mp (Nat.add_one_le_iff.mpr H.hlvl)
    induction n generalizing H with
    | zero => simp [Lift.liftVal, hn]
    | succ n ih =>
      specialize ih (H.take (2 * k + 1 + n) (by omega)); conv at ih => simp [hn]
      rcases n with _ | n
      · simp at hn; simp [Lift.liftVal, ← hn]; simp [hn]
      · rw [H.liftVal.eq_take_concat (2 * k + 1 + (n + 1)) (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
        have hnat : 2 * k + 1 + (n + 1) = (2 * k + 2) + n := by omega
        conv => simp [- List.take_append_getElem]
        use ih; constructor
        · conv => simp [getTree_eq' _ ih, hn]
          simp_rw [hnat]
          rw [List.drop_take]
          convert take_mem (n := n + 1) ⟨_, H.conLong⟩ using 1
          · rw [List.take_take]
            rw [show min (2 * k + 2) (2 * k + 2 + n) = 2 * k + 2 by omega]
            exact congrArg (getTree' hyp) (H.liftVal_take_short (by omega))
          · have hdrop : n < (List.drop (2 * k + 2) H.x.val).length := by
              simp [hn]
              omega
            rw [show H.x.val[2 * k + 2 + n] = (H.x.val.drop (2 * k + 2))[n]'hdrop by
              rw [List.getElem_drop']]
            rw [← List.take_concat_get' (List.drop (2 * k + 2) H.x.val) n hdrop]
            congr 1
            rw [show 2 * k + 2 + n - (2 * k + 2) = n by omega]
            calc
              List.map Prod.fst (List.take n (List.drop (2 * k + 2) H.liftVal)) =
                  List.take n (List.map Prod.fst (List.drop (2 * k + 2) H.liftVal)) := by
                rw [List.map_take]
              _ = List.take n (List.drop (2 * k + 2) (List.map Prod.fst H.liftVal)) := by
                rw [List.map_drop]
              _ = List.take n (List.drop (2 * k + 2) H.x.val) := by
                rw [H.liftVal_lift]
        · split_ifs
          · (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
          · (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp hn ih hnat h h_1 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
          · conv => lhs; unfold Lift.liftVal
            conv => simp [hn]
            rw [List.getElem_append_right (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))), getTree_eq' _ ih]
            conv => simp (disch := omega) [List.take_take, hnat]
            congr 2
            rw [List.drop_take]
            rw [show 2 * k + 2 + n - (2 * k + 2) = n by omega]
            have hdrop : n < (List.drop (2 * k + 2) H.x.val).length := by
              simp [hn]
              omega
            rw [← List.take_concat_get' (List.drop (2 * k + 2) H.x.val) n hdrop]
            congr 1
            · symm
              calc
                List.map Prod.fst (List.take n (List.drop (2 * k + 2) H.liftVal)) =
                    List.take n (List.map Prod.fst (List.drop (2 * k + 2) H.liftVal)) := by
                  rw [List.map_take]
                _ = List.take n (List.drop (2 * k + 2) (List.map Prod.fst H.liftVal)) := by
                  rw [List.map_drop]
                _ = List.take n (List.drop (2 * k + 2) H.x.val) := by
                  rw [H.liftVal_lift]
            · rw [List.getElem_drop']
lemma lift_lift : treeHom hyp H.lift = H.x := tree_ext H.liftVal_lift
attribute [mfld_simps] lift_coe
end Lift'

namespace PreLift
variable (H : PreLift hyp)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toPreLift liftTree] def extend --weird simps! error message
  (S : QuasiStrategy (subAt G.tree (H.x.val.take (2 * k + 1))) Player.one) : Lift hyp where
  toPreLift := H
  liftTree := S.1.subtree
  htree := ⟨S, rfl⟩
attribute [mfld_simps] extend_toPreLift
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def WonPos := {u | ∃ S, (H.extend S).PreWonPos u}
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps -isSimp] def game : Game A where
  tree := subAt G.tree (H.x.val.take (2 * k + 1))
  payoff := Subtype.val ⁻¹' ⋃ u ∈ H.WonPos, principalOpen u
lemma game_open : IsOpen H.game.payoff := IsOpen.preimage
  continuous_subtype_val (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ principalOpen_isOpen _)
lemma extend_take h S : (H.take n h).extend S =
  (H.extend (cast (by simp [List.take_take, h]) S)).take n h := by
  ext1
  · rfl
  · simp only [extend_liftTree, Lift.take_liftTree]
    symm
    apply cast_subtree (by simp [List.take_take, h]) rfl
@[simp] lemma wonPos_take h : (H.take n h).WonPos = H.WonPos := by
  ext; conv => simp [WonPos, extend_take]
  generalize_proofs pf; rw [(cast_bijective pf).surjective.exists]
@[simp] lemma game_take h : (H.take n h).game = H.game := by
  ext1 <;> simp [game, List.take_take, h]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Won := ∃ u ∈ H.WonPos, u <+: H.x.val.drop (2 * k + 1)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Winnable := WinningPrefix H.game Player.zero (H.x.val.drop (2 * k + 1))
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Losable' := ¬ WinningPrefix H.game Player.zero (H.x.val.drop (2 * k + 1))
end PreLift

end «Section1»
end GaleStewartGame.BorelDet.One

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.One.Lift. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.One.Lift

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame.BorelDet.One
open Stream'.Discrete Descriptive Tree Game PreStrategy Covering
open CategoryTheory

variable {A : Type*} {G : Game A} {k m n : ℕ} {hyp : Hyp G k}

noncomputable section «Section1»

namespace Lift'
variable (H : Lift' hyp)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extension (hp : IsPosition H.x.val Player.one)
    (R : ResStrategy (gameAsTrees hyp) Player.one H.x.val.length) :=
  R H.lift (by
    change H.liftVal.length % 2 = Player.one.toNat
    rw [H.liftVal_length]
    exact hp) (by
    change H.liftVal.length ≤ H.x.val.length
    rw [H.liftVal_length])
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extensionMap (hp : IsPosition H.x.val Player.one)
    (R : ResStrategy (gameAsTrees hyp) Player.one H.x.val.length) :=
  ExtensionsAt.map (treeHom hyp) H.lift_lift (H.extension hp R)
variable (hp : IsPosition H.x.val Player.one)
  (R : ResStrategy (gameAsTrees hyp) Player.one H.x.val.length) (hR : R.res (by simp) = H.R)
@[simp] lemma extension_take :
  (H.extension hp R).val' (A := no_index _).take (α := no_index _)
    (H.x.val.length (α := no_index _))
  = H.liftVal := by
  exact ExtensionsAt.val'_take_of_eq _ H.liftVal_length.symm
@[simp] lemma extensionMap_take (h : n ≤ H.x.val.length) :
  (H.extensionMap hp R).val' (A := no_index _).take (α := no_index _) n
  = H.x.val.take n := by
  exact ExtensionsAt.val'_take_of_le _ h
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def extensionLift : Lift hyp where
  x := (H.extensionMap hp R).valT'
  R := H.R
  hlvl := by
    have hlen := ExtensionsAt.val'_length (H.extensionMap hp R)
    change 2 * k < (H.extensionMap hp R).val'.length
    rw [hlen]
    exact Nat.lt_of_lt_of_le H.hlvl (Nat.le_succ _)
  liftTree := H.liftTree
  htree := by
    obtain ⟨S, hS⟩ := H.htree
    have htake : (H.extensionMap hp R).val'.take (2 * k + 1) =
        H.x.val.take (2 * k + 1) := by
      exact H.extensionMap_take hp R (n := 2 * k + 1) (by have := H.hlvl; omega)
    have hsub : subAt G.tree (H.x.val.take (2 * k + 1)) =
        subAt G.tree ((H.extensionMap hp R).val'.take (2 * k + 1)) :=
      congrArg (subAt G.tree) htake.symm
    use cast (congrArg (fun T => QuasiStrategy T Player.one) hsub) S
    rw [hS]; symm; apply cast_subtree hsub rfl
@[simp] lemma extensionLift_take :
  (H.extensionLift hp R).take (H.x.val.length (α := no_index _)) (by simp) = H.toLift := by
  ext1
  · ext1
    · exact ExtensionsAt.valT'_take _
    · rfl
  · rfl
@[simp] lemma extensionLift_liftShort : (H.extensionLift hp R).liftShort = H.liftShort := by
  rw [← extensionLift_take, Lift.liftShort_take]
@[simp] lemma extensionLift_wonPos : (H.extensionLift hp R).WonPos = H.WonPos := by
  rw [← extensionLift_take]
  conv => simp
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps! toLift] def extensionLift' : Lift' hyp where
  toLift := H.extensionLift hp R
  con := by
    let a : upA hyp := (H.extension hp R).val
    have hprop : H.lift.val ++ [a] ∈ gameTree hyp := by
      exact (H.extension hp R).prop
    have hvalid := ((gameTree_concat H.lift.val a).mp hprop).2
    have h := hvalid.1
    erw [getTree_eq H.lift] at h; conv at h => simp
    conv => simp [Lift.Con, ExtensionsAt.val']
    by_cases hl : H.x.val.length = 2 * k + 1
    · have hlift : H.lift = H.liftVeryShort := by
        ext1
        exact H.liftVal_very_short hl
      rw [mem_pullSub_short (by
        rw [List.length_drop]
        simp only [List.length_singleton]
        change (H.extensionMap hp R).val'.length - (2 * k + 1) ≤ 1
        rw [ExtensionsAt.val'_length]
        calc
          H.x.val.length + 1 - (2 * k + 1) = 1 := by omega
          _ ≤ 1 := le_rfl)]
      constructor
      · conv => simp [hl, extensionMap]
        unfold extension Lift.liftShort
        have hpVeryShort : IsPosition H.liftVeryShort.val Player.one := by
          change H.liftVeryShort.val.length % 2 = Player.one.toNat
          rw [H.liftVeryShort_length]
          (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
        have hleVeryShort : H.liftVeryShort.val.length ≤ H.x.val.length := by
          calc
            H.liftVeryShort.val.length = 2 * k + 1 := H.liftVeryShort_length
            _ ≤ H.x.val.length := by omega
        have hleVeryShortBound : H.liftVeryShort.val.length ≤ 2 * k + 1 := by
          rw [H.liftVeryShort_length]
        have hlast := ExtensionsAt.val'_get_last_of_eq
          (H.R H.liftVeryShort hpVeryShort hleVeryShortBound)
          (n := 2 * k + 1) H.liftVeryShort_length.symm
        have hlast1 := congrArg Prod.fst hlast
        simp only [ExtensionsAt.valT'_coe] at hlast1 ⊢
        erw [hlast1]
        rw [← hR]
        conv => simp [ResStrategy.res]
        have hval := ResStrategy.eval_val_congr' R R rfl H.lift H.liftVeryShort hlift
          (by
            change H.liftVal.length % 2 = Player.one.toNat
            rw [H.liftVal_length]
            exact hp)
          (by
            change H.liftVal.length ≤ H.x.val.length
            rw [H.liftVal_length])
        exact congrArg Prod.fst hval
      · exact (getTree_ne_and_pruned H.liftShort).1
    · have hlong : 2 * k + 2 ≤ H.x.val.length := by
        have := H.hlvl
        omega
      rw [mem_pullSub_long (by
        rw [List.length_drop]
        simp only [List.length_singleton]
        change 1 ≤ (H.extensionMap hp R).val'.length - (2 * k + 1)
        rw [ExtensionsAt.val'_length]
        calc
          1 ≤ H.x.val.length + 1 - (2 * k + 1) := by omega)]
      use H.x.val.drop (2 * k + 2) ++ [(H.extension hp R).val.1]; constructor
      · have htail : List.map Prod.fst (List.drop (2 * k + 2) H.liftVal) =
            List.drop (2 * k + 2) H.x.val := by
          rw [List.map_drop, H.liftVal_lift]
        have htake : List.take (2 * k + 2) H.liftVal = H.liftShort.val := by
          rw [H.liftVal_take_short]
          exact hlong
        rw [← htail, ← htake]
        exact h
      · conv => lhs; rw [show (H.extensionMap hp R).val = (H.extension hp R).val.1 by
            simp [extensionMap]]
        have hdropAppend :
            List.drop (2 * k + 1) (H.x.val ++ [(H.extension hp R).val.1]) =
              List.drop (2 * k + 1) H.x.val ++ [(H.extension hp R).val.1] := by
          rw [List.drop_append_of_le_length (by omega : 2 * k + 1 ≤ H.x.val.length)]
        have hdropX :
            List.drop (2 * k + 1) H.x.val =
              [H.x.val[2 * k + 1]] ++ List.drop (2 * k + 2) H.x.val := by
          rw [List.drop_eq_getElem_cons (by omega)]
          rfl
        exact hdropAppend.trans <| by
          rw [hdropX]
          rw [H.conShort hlong]
          rfl
attribute [mfld_simps] extensionLift_x extensionLift'_toLift
lemma extensionLift'_game : (H.extensionLift' hp R hR).game = H.game := by
  have htake :
      (H.extensionMap hp R).val'.take (α := no_index _) (2 * k + 1) =
        H.x.val.take (α := no_index _) (2 * k + 1) := by
    exact H.extensionMap_take hp R (n := 2 * k + 1) (by have := H.hlvl; omega)
  ext x <;> conv => simp [PreLift.game]
  · exact htake ▸ Iff.rfl
  · intro y hy hxy
    exact htake ▸ Iff.rfl
@[simp] lemma extensionLift'_take :
  (H.extensionLift' hp R hR).take (H.x.val.length (α := no_index _)) (by simp) = H := by
  ext1; apply extensionLift_take
end Lift'

namespace PreLift
lemma Losable'.losable'_of_le {H H' : PreLift hyp} (hL : H'.Losable') (h : H ≤ H') :
  H.Losable' := by
  intro hW; apply hL; rw [← h] at hW; simp [List.drop_take] at hW; exact hW.of_take
variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
structure LLift extends PreLift hyp where
  los : toPreLift.Losable'
namespace LLift
variable (H : LLift hyp)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def S := defensiveQuasi H.game Player.one (hyp.pruned.sub _)
lemma S_winning : H.S.1.IsWinning :=
  H.game.gale_stewart_precise' H.game_open (hyp.pruned.sub _) (by
    intro h; apply H.los; use 0; simpa)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps! toPreLift liftTree] def toLift := H.extend H.S
attribute [mfld_simps] toLift_toPreLift
lemma toLift_mono {H H' : LLift hyp} (h : H.toPreLift ≤ H'.toPreLift) :
  H.toLift.liftTree = H'.toLift.liftTree := by
  change (defensiveQuasi H.game Player.one (hyp.pruned.sub _)).1.subtree =
    (defensiveQuasi H'.game Player.one (hyp.pruned.sub _)).1.subtree
  have hG : H.game = H'.game := by
    rw [← h]
    ext x <;> simp [PreLift.game, List.take_take]
  exact Game.defensiveQuasi_subtree (hG := hG) (hp := rfl) _
lemma winning_condition : WinningCondition H.toLift.liftShort.val (by simp) := by
  rw [← not_losing]; apply _root_.not_imp_self.mp; intro hlos
  unfold LosingCondition; conv => simp [Set.eq_empty_iff_forall_notMem]
  intro _ u hu1 hu2
  have hget : getTree' hyp H.toLift.liftVeryShort.val = H.S.fst.subtree := by
    let node : (gameAsTrees hyp).fst := (H.x.val[2 * k]'H.hlvl, H.S.fst.subtree)
    change getTree' hyp ((pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val ++ [node]) =
      node.2
    exact getTree_concat ((pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val) node
  have hu1S : H.toLift.liftShort.val[2 * k + 1].1 :: u ∈ H.S.fst.subtree := by
    simpa [hget] using hu1
  let qS : QuasiStrategy (H.game.residual _).tree _ :=
    (H.game.defensiveQuasi Player.one (hyp.pruned.sub _)).residual
    (H.toLift.liftShort.val[2 * k + 1].1 :: u)
  have := not_imp_not.mpr (AllWinning.existsWinning (hP := (hyp.pruned.sub _).sub _))
    ((existsWinning_iff_quasi.mpr ⟨qS, H.S_winning.residual ⟨_, hu1S⟩⟩).not_both_winning
    (by simpa using subtree_sub _ hu1S))
  apply this
  simp only [Player.residual_cons, Player.residual_swap, Player.swap_one, Player.swap_zero]
  rw [AllWinning, Player.payoff_residual]
  conv => simp [Player.residual_cons, Player.residual_swap, Player.swap_one,
    Player.swap_zero, game_payoff]
  apply Set.range_subset_iff.mpr
  intro a
  have hWon : H.toLift.liftShort.val[2 * k + 1].1 :: u ∈ H.WonPos := by
    unfold WonPos; use defensiveQuasi H.game Player.one (hyp.pruned.sub _)
    unfold Lift.PreWonPos
    conv => simp
    use of_not_not hlos, rfl
    rw [List.append_cons]
    convert hu2 using 4
    have hconcat := congrArg (List.map Prod.fst)
      (H.toLift.liftShort.val.eq_take_concat (2 * k + 1) (by simp))
    rw [hconcat]
    erw [List.map_append, List.map_singleton]
    rw [H.toLift.liftShort_val_take]
    rw [H.toLift.liftVeryShort_val_map]
    rfl
  apply Set.mem_iUnion₂_of_mem hWon
  change (body.append (H.toLift.liftShort.val[2 * k + 1].1 :: u) a).val ∈
    principalOpen (H.toLift.liftShort.val[2 * k + 1].1 :: u)
  simp [body.append]
lemma concat_mem_tree {y a} (hp : IsPosition y Player.zero)
  (ha : H.x.val.take (2 * k + 1) ++ H.toLift.liftShort.val[2 * k + 1].1 :: (y ++ [a]) ∈
    G.tree)
  (hy : y ∈ getTree' hyp H.toLift.liftShort.val)
  (hw : ¬ H.game.WinningPosition (H.toLift.liftShort.val[2 * k + 1].1 :: y ++ [a])) :
  y ++ [a] ∈ getTree' hyp H.toLift.liftShort.val := by
  classical
  obtain ⟨_, S', hS⟩ := H.winning_condition
  rw [hS] at hy ⊢; rw [subtree_fair _ ⟨_, hy⟩ hp]; conv => simp [Lift.liftVeryShort]
  have hget : getTree' hyp H.toLift.liftVeryShort.val = H.S.fst.subtree := by
    let node : (gameAsTrees hyp).fst := (H.x.val[2 * k]'H.hlvl, H.S.fst.subtree)
    change getTree' hyp ((pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val ++ [node]) =
      node.2
    exact getTree_concat ((pInv (treeHom hyp) (Tree.take (2 * k) H.x)).val) node
  have hyS : H.toLift.liftShort.val[2 * k + 1].1 :: y ∈ H.S.fst.subtree := by
    simpa [hget] using hy.1
  let node : upA hyp := (H.x.val[2 * k], H.S.fst.subtree)
  have htarget : getTree' hyp (pInvTreeHomMap hyp (H.x.val.take (2 * k)) ++ [node]) =
      H.S.fst.subtree := by
    exact getTree_concat (pInvTreeHomMap hyp (H.x.val.take (2 * k))) node
  change H.toLift.liftShort.val[2 * k + 1].1 :: y ++ [a] ∈
    getTree' hyp (pInvTreeHomMap hyp (H.x.val.take (2 * k)) ++ [node])
  rw [htarget]
  rw [subtree_compatible_iff _ ⟨_, hyS⟩ (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
  have hx : (H.toLift.liftShort.val[2 * k + 1].1 :: y) ++ [a] ∈ H.game.tree := by
    change H.x.val.take (2 * k + 1) ++
      ((H.toLift.liftShort.val[2 * k + 1].1 :: y) ++ [a]) ∈ G.tree
    simpa [List.cons_append, List.append_assoc] using ha
  refine ⟨hx, ?_⟩
  change ⟨a, hx⟩ ∈
    (if {b : ExtensionsAt (H.S.fst.subtreeIncl
        ⟨H.toLift.liftShort.val[2 * k + 1].1 :: y, hyS⟩) |
          ¬ H.game.WinningPosition
            (H.toLift.liftShort.val[2 * k + 1].1 :: (y ++ [b.val]))}.Nonempty then
      {b : ExtensionsAt (H.S.fst.subtreeIncl
        ⟨H.toLift.liftShort.val[2 * k + 1].1 :: y, hyS⟩) |
          ¬ H.game.WinningPosition
            (H.toLift.liftShort.val[2 * k + 1].1 :: (y ++ [b.val]))}
    else Set.univ)
  conv => simp [Set.nonempty_def]
  intro _ _
  exact hw
end LLift
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def Losable (H : PreLift hyp) := ∃ h : H.Losable', (LLift.mk _ h).toLift.Con
lemma Losable.losable_of_le {H H' : PreLift hyp} (hL : H'.Losable) (h : H ≤ H') :
  H.Losable := by
  use hL.1.losable'_of_le h; (conv => rhs; rhs; lhs; rw [← h])
  convert hL.2.take (n := H.x.val.length) (h := by simp); ext1
  · simp
  · simp only [LLift.toLift_liftTree, LLift.S, Lift.take_liftTree]
    have hG : (H'.take H.x.val.length H.hlvl).game = H'.game := by
      ext x <;> simp [PreLift.game, List.take_take]
    exact Game.defensiveQuasi_subtree (hG := hG) (hp := rfl) _

/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps toLift] def Losable.lift' {H : PreLift hyp} (h : H.Losable) := Lift'.mk _ h.2
attribute [mfld_simps] Losable.lift'_toLift

lemma Won.won_of_le {H H' : PreLift hyp} (hW : H.Won) (h : H ≤ H') : H'.Won := by
  rw [← h, Won, wonPos_take, take_x, take_coe, List.drop_take] at hW
  obtain ⟨u, hu, h⟩ := hW; exact ⟨u, hu, h.trans <| List.take_prefix _ _⟩
variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
structure WLift extends PreLift hyp where
  won : toPreLift.Won
namespace WLift
variable (H : WLift hyp)
lemma winnable : H.Winnable := by
  let ⟨u, hu, hux⟩ := H.won; use u.length
  apply AllWinning.existsWinning _ ((hyp.pruned.sub _).sub _)
  rw [List.prefix_iff_eq_take] at hux
  rw [AllWinning, Player.payoff_residual]
  conv => simp [Player.residual_cons, Player.residual_swap, Player.swap_one,
    Player.swap_zero, game_payoff]
  apply Set.range_subset_iff.mpr
  intro a
  apply Set.mem_iUnion₂_of_mem hu
  change List.take u.length (List.drop (2 * k + 1) H.x.val) ++ₛ a ∈ principalOpen u
  convert principalOpen_append_nil a (List.take u.length (List.drop (2 * k + 1) H.x.val)) using 1
  exact congrArg principalOpen hux
lemma exists_prefix : ∃ n h, (H.take n h).Won := ⟨H.x.val.length, by simpa using H.won⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
noncomputable def minLength := by
  classical
  exact Nat.find H.exists_prefix
@[simp] lemma minLength_le : H.minLength ≤ H.x.val.length (α := no_index _) := by
  classical
  exact Nat.find_le ⟨H.hlvl, by simpa using H.won⟩
lemma le_minLength : 2 * k + 1 ≤ H.minLength := by
  classical
  exact (Nat.find_spec H.exists_prefix).1
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simp] lemma le_minLength' : 2 * k ≤ H.minLength := le_trans (Nat.le_succ _) H.le_minLength
/-- Auxiliary declaration for the Borel determinacy formalization. -/
lemma lt_minLength : 2 * k < H.minLength := H.le_minLength
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps!] def takeMin := H.take H.minLength H.lt_minLength
@[simp] lemma takeMin_wonPos : H.takeMin.WonPos = H.WonPos := by simp [takeMin]
lemma min_prefix : H.takeMin.Won := by
  classical
  exact (Nat.find_spec H.exists_prefix).2
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def u : H.WonPos := ⟨H.min_prefix.choose, by simpa using H.min_prefix.choose_spec.1⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def S := H.u.prop.choose
lemma u_spec : H.u.val <+: H.takeMin.x.val.drop (2 * k + 1) := H.min_prefix.choose_spec.2
lemma u_spec' : H.u.val <+: H.x.val.drop (2 * k + 1) :=
  H.u_spec.trans <| (List.take_prefix _ _).drop _
lemma u_nil : H.u.val ≠ [] := H.u.prop.choose_spec.2.1.1
@[simp] lemma getTree_liftShort : getTree' hyp (H.extend H.S).liftShort.val =
  pullSub (subAt G.tree (H.x.val.take (2 * k + 1) ++ H.u.val)) H.u.val.tail :=
  H.u.prop.choose_spec.2.2
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps! toPreLift liftTree] def toLift := H.extend H.S
lemma u_zero : H.u.val[0]'(by simpa [List.length_pos_iff] using H.u_nil)
  = H.toLift.liftShort.val[2 * k + 1].1 := H.u.prop.choose_spec.2.1.2
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps! toLift] def toLift' : Lift' hyp where
  toLift := H.toLift
  con := by
    simp_rw [Lift.Con]; erw [WLift.getTree_liftShort]
    conv => simp
    have := H.hlvl; have hu := H.u_spec'
    by_cases hl : H.x.val.length = 2 * k + 1
    · rw [mem_pullSub_short (by simp [hl])]
      conv => simp [← hl]
      change H.u.val ∈ subAt G.tree H.x.val
      apply mem_of_prefix hu
      rw [← hl]
      simp
    · rw [mem_pullSub_long (by
        have := hu.length_le; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
      obtain ⟨z, hz⟩ := hu
      use z
      conv => simp [hz]
      rw [← (H.x.val.drop _).cons_head_tail (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
      congr
      · conv => simp [List.head_drop, ← WLift.u_zero]
        change H.x.val[(2 * k + 1) + 0] = _
        rw [List.getElem_drop']; simp_rw [← hz]; rw [List.getElem_append_left]
      · apply_fun List.tail at hz; simp at hz; simp [← hz]
        simp [WLift.u_nil]
attribute [mfld_simps] toLift_toPreLift toLift'_toLift

universe u v in
lemma hEq_fst {α α' : Sort u} {β : α → Sort v} {β' : α' → Sort v}
  (x : @PSigma α β) (y : @PSigma α' β') (h : α = α') (h' : HEq β β') (h'' : HEq x y) :
  HEq x.fst y.fst := by subst h; cases h'; cases h''; rfl
lemma minLength_eq_le {H H' : WLift hyp} (h : H.toPreLift ≤ H'.toPreLift) :
  H.minLength = H'.minLength := by
  classical
  apply le_antisymm
  · apply Nat.find_le; use H'.le_minLength; convert H'.min_prefix
    rw [← h]
    conv => simp
    congr
    conv => simp
    apply Nat.find_le; use H.hlvl; rw [h]; exact H.won
  · apply Nat.find_mono; intro n ⟨hn, hW⟩; use hn
    apply hW.won_of_le; rw [← h]; simp; congr 1; have := length_mono h; omega
lemma takeMin_eq_le {H H' : WLift hyp} (h : H.toPreLift ≤ H'.toPreLift) :
  H.takeMin = H'.takeMin := by unfold takeMin; simp_rw [← minLength_eq_le h]; rw [← h]; simp
lemma u_eq_le {H H' : WLift hyp} (h : H.toPreLift ≤ H'.toPreLift) : HEq H.u H'.u := by
  unfold u; congr! 1
  · congr! 2; rw [← h]; simp
  · congr! 1; rw [takeMin_eq_le h]
@[simp] lemma u_min_prefix : (WLift.mk _ H.min_prefix).u.val = H.u.val := by
  have := u_eq_le (H := WLift.mk _ H.min_prefix) (H' := H) (by simp [takeMin])
  rwa [Subtype.heq_iff_coe_eq (by simp)] at this
lemma uprop' : (WLift.mk _ H.min_prefix).u.val ∈ H.takeMin.WonPos := by simp
lemma uprop'_choose : HEq H.u.prop.choose H.uprop'.choose := by
  congr 1
  · simp [List.take_take, WLift.le_minLength H]
  · congr! 1 with S1 S2 heq
    · simp [List.take_take, H.le_minLength]
    · rw [← cast_eq_iff_heq (e := by simp [List.take_take, H.le_minLength])] at heq
      have htake : H.takeMin.extend S2 = (H.extend S1).take H.minLength H.le_minLength := by
        rw [← heq]
        change (H.take H.minLength H.lt_minLength).extend
            (cast (by simp [List.take_take, H.lt_minLength]) S1) =
          (H.extend S1).take H.minLength H.le_minLength
        rw [PreLift.extend_take (h := H.lt_minLength)]
        simp
      have : (H.extend S1).liftShort = (H.takeMin.extend S2).liftShort := by
        rw [htake]
        exact (Lift.liftShort_take (H := H.extend S1) H.le_minLength).symm
      simp only [Lift.PreWonPos, ne_eq, extend_toPreLift, u_min_prefix, takeMin_x_coe]; congr! 6
      · simp [this]
      · simp [List.take_take, H.le_minLength]
  · apply proof_irrel_heq
lemma toLift_liftTree' : H.toLift.liftTree = H.uprop'.choose.1.subtree := by
  simp only [toLift_liftTree, S]
  congr! 1
  · simp [List.take_take, H.le_minLength]
  · apply hEq_fst
    · simp [List.take_take, H.le_minLength]
    · congr!
    · exact H.uprop'_choose
lemma toLift_mono {H H' : WLift hyp} (h : H.toPreLift ≤ H'.toPreLift) :
  H.toLift.liftTree = H'.toLift.liftTree := by
  simp_rw [toLift_liftTree']
  have hu := u_eq_le h
  rw [Subtype.heq_iff_coe_eq] at hu
  · congr! 1
    · rw [takeMin_eq_le h]
    · apply hEq_fst
      · rw [takeMin_eq_le h]
      · congr!
      · congr 1
        · congr
        · congr! 3
          · rw [takeMin_eq_le h]
          · congr! 3; rw [takeMin_eq_le h]
          · congr! 2; rw [takeMin_eq_le h]
        · apply proof_irrel_heq
  · rw [← h]
    simp
end WLift
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps! toLift] def Won.lift' {H : PreLift hyp} (h : H.Won) := (WLift.mk _ h).toLift'
attribute [mfld_simps] Won.lift'_toLift

namespace Winnable
lemma winnable_of_le {H H' : PreLift hyp} (hW : H.Winnable) (h : H ≤ H') : H'.Winnable := by
  rw [← h] at hW; simp [Winnable, List.drop_take] at hW; exact hW.of_take
variable {H : PreLift hyp} (h : H.Winnable)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps!] def takeMin := H.take (2 * k + 1 + h.num) (by omega)
lemma takeMin_winnable : h.takeMin.Winnable := by
  simpa [Winnable, takeMin, List.drop_take] using h.shrink
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def x' : (H.game.residual ((H.x.val.drop (2 * k + 1)).take h.num)).tree :=
  ⟨H.x.val.drop (2 * k + 1 + h.num), by simp [game]⟩
attribute [mfld_simps] x'_coe
variable (hp : IsPosition H.x.val Player.one)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def a : ExtensionsAt h.x' := h.strat h.x' (by have := H.hlvl; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extension : ExtensionsAt H.x where
  val := (h.a hp).val
  property := by
    have h' := (h.a hp).prop; conv at h' => simp [game]; conv => simp [game]
    simp_rw [← List.drop_drop (j := 2 * k + 1), ← List.append_assoc _ _ [_],
      List.take_append_drop] at h'; exact h'
end Winnable

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extension (H : PreLift hyp) (hp : IsPosition H.x.val Player.one)
  (R : ResStrategy (gameAsTrees hyp) Player.one H.x.val.length) : ExtensionsAt H.x := by
  classical
  exact
    if h : H.Won then h.lift'.extensionMap hp R
    else if h : H.Winnable then h.extension hp
    else if h : H.Losable then h.lift'.extensionMap hp R
    else Classical.choice (hyp.pruned H.x)
lemma extension_losable {H : PreLift hyp} (h : H.Losable) hp R :
  H.extension hp R = h.lift'.extensionMap hp R := by
  unfold extension; split_ifs with h' h'
  · cases h.1 (WLift.mk _ h').winnable
  · cases h.1 h'
  · rfl
end PreLift

end «Section1»
end GaleStewartGame.BorelDet.One

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.One.Strat. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.One.Strat

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame.BorelDet.One
open Stream'.Discrete Descriptive Tree Game PreStrategy Covering
open CategoryTheory

variable {A : Type*} {G : Game A} {k m n : ℕ} {hyp : Hyp G k}

noncomputable section «Section1»

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def stratMap (lvl : ℕ) (R : ResStrategy (gameAsTrees hyp) Player.one lvl) :
  ResStrategy (oldAsTrees hyp) Player.one lvl := fun x hp hlen ↦
  if hxlen : x.val.length ≤ 2 * k then (ResStrategy.fromMap (treeHom hyp)) (R.res hlen) x hp le_rfl
  else
    let pL : PreLift hyp :=
      ⟨x, Nat.lt_of_not_ge hxlen,
        R.res ((Nat.succ_le_of_lt (Nat.lt_of_not_ge hxlen)).trans hlen)⟩
    pL.extension hp (R.res hlen)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def stratMap' (R : Strategy (gameTree hyp) Player.one) : Strategy G.tree Player.one :=
  fun x hp ↦ stratMap x.val.length ((strategyEquivSystem R).str _) x hp le_rfl
lemma stratMap'_short R x hp (hx : x.val.length ≤ 2 * k) :
  stratMap' R x hp = (ResStrategy.fromMap (treeHom hyp))
    ((strategyEquivSystem («T» := gameAsTrees hyp) R).str x.val.length)
    x hp le_rfl := by
  unfold stratMap' stratMap
  split_ifs with hxlen
  · rfl
  · exact (hxlen hx).elim

variable (hyp) in
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[ext 900] structure TreeLift where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  R : Strategy (gameTree hyp) Player.one
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  x : (stratMap' R).pre.subtree
  hlvl : 2 * k < x.val.length (α := no_index _)
namespace TreeLift
variable (H : TreeLift hyp)
@[ext] lemma ext' {H H' : TreeLift hyp} (hR : H.R = H'.R) (hx : H.x.val = H'.x.val) : H = H' := by
  ext
  · simp [hR]
  · rw [Subtype.heq_iff_coe_heq rfl (by simp [hR])]
    simpa
attribute [simp] TreeLift.hlvl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
lemma hlvl_le : 2 * k + 1 ≤ H.x.val.length (α := no_index _) := by linarith [H.hlvl]
@[simp] lemma hlvl' : 2 * k ≤ H.x.val.length (α := no_index _) := by linarith [H.hlvl]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps!] def preLift : PreLift hyp := ⟨subtreeIncl _ H.x,
  H.hlvl, (strategyEquivSystem H.R).str (2 * k + 1)⟩
attribute [mfld_simps] preLift_x_coe
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def take (n : ℕ) (hk : 2 * k < n) : TreeLift hyp where
  R := H.R
  x := Tree.take n H.x
  hlvl := by simp [hk]
attribute [mfld_simps] take_x
lemma take_of_length_le {h} (h' : H.x.val.length ≤ n) : H.take n h = H := by ext1 <;> simp [h']
@[simp] lemma take_rfl : H.take (H.x.val.length (α := no_index _)) H.hlvl = H :=
  H.take_of_length_le le_rfl
@[simp] lemma take_trans hm hn : (H.take m hm).take n hn
  = H.take (min m n) (by as_aux_lemma => omega) := by
  ext1 <;> simp [List.take_take, min_comm]
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simp] lemma preLift_take hk : (H.take n hk).preLift = H.preLift.take n hk := by ext <;> simp
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def extension hp := H.preLift.extension hp ((strategyEquivSystem H.R).str _)
@[congr] lemma extension_val_congr {H H' : TreeLift hyp} (h : H = H') {hp} :
  (H.extension hp).val = (H'.extension (by subst h; exact hp)).val := by
  subst h
  rfl
lemma stratMap'_extend : stratMap' H.R (subtreeIncl _ H.x) = H.extension := by
  ext hp; dsimp [stratMap', stratMap]; split_ifs with h
  · change H.x.val.length ≤ 2 * k at h
    have := H.hlvl
    omega
  · rfl
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps! -isSimp] def dropLast (h : 2 * k + 2 ≤ H.x.val.length) :=
  H.take (H.x.val.length - 1) (by omega)
@[simp, mfld_simps] lemma dropLast_x {h} :
  (H.dropLast h).x = Tree.take (H.x.val.length - 1) H.x := rfl

lemma x_mem_tree h (hp : IsPosition H.x.val Player.zero) :
  H.x.val[H.x.val.length - 1]'(by as_aux_lemma => have := H.hlvl; omega)
  = ((H.dropLast h).extension (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).val := by
  have hx := H.x.prop
  simp_rw (config := {singlePass := true})
    [H.x.val.eq_take_concat (H.x.val.length - 1) (by as_aux_lemma => have := H.hlvl; omega)] at hx
  replace hx := subtree_compatible _ (Tree.take _ H.x) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) hx
  change _ = stratMap' (H.dropLast h).R ⟨(H.dropLast h).x.val, _⟩ _ at hx
  erw [stratMap'_extend] at hx; apply_fun Subtype.val at hx; exact hx
lemma x_mem_tree' h (hp : IsPosition H.x.val Player.zero) :
  H.preLift.x = ((H.dropLast h).extension (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).valT' := by
  ext1
  conv => simp [ExtensionsAt.val']
  rw [← H.x_mem_tree h hp, ← List.eq_take_concat]; omega

lemma pInv_fixing (h : n ≤ 2 * k) :
    Fixing (((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x)).val.length) (treeHom hyp) := by
  apply Fixing.mon (f := treeHom hyp) (k := 2 * k) inferInstance
  simp only [subtreeIncl_coe, take_coe, List.length_take, min_le_iff, h, true_or]
lemma pInv_isPosition (h : n ≤ 2 * k) {p : Player} (hp : IsPosition (H.x.val.take n) p) :
    IsPosition
      ((pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
        (H.pInv_fixing h)).val) p := by
  rw [IsPosition] at hp ⊢
  rw [pInv_treeHom_val]
  · change (pInvTreeHomMap hyp (List.take n H.x.val)).length % 2 = p.toNat
    rw [pInvTreeHomMap_len]
    exact hp
  · change (List.take n H.x.val).length ≤ 2 * k
    exact (List.length_take_le n H.x.val).trans h
lemma pInv_fixing_short :
    Fixing (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x)).val.length
      (treeHom hyp) := by
  apply Fixing.mon (f := treeHom hyp) (k := 2 * k) inferInstance
  simp [take_coe]

lemma losable_or_winnable :
  H.preLift.Losable ∨ H.preLift.Winnable := by
  let ⟨n, hn⟩ := le_iff_exists_add.mp H.hlvl_le
  induction n generalizing H with
  | zero =>
    -- TODO: explain why this stronger disjunction helps the following `tauto`.
    suffices H.preLift.Losable ∨ H.preLift.Winnable ∨ H.preLift.Won by
      have (h : H.preLift.Won) : H.preLift.Winnable := (PreLift.WLift.mk _ h).winnable; tauto
    have := Lift.con_of_short (hyp := hyp); tauto
  | succ n ih =>
    let hlong' : 2 * k + 2 ≤ H.x.val.length := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
    let Ht := H.dropLast hlong'
    rcases ih Ht (by dsimp [Ht]; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) with ih | ih
    · have : ¬ H.preLift.Winnable → ¬ Ht.preLift.Winnable := by
        intro hw h; apply hw; exact h.winnable_of_le (by simp [Ht, dropLast])
      have : ¬ H.preLift.Won → ¬ Ht.preLift.Won := by
        intro hw h; apply hw; exact h.won_of_le (by simp [Ht, dropLast])
      suffices H.preLift.Losable ∨ H.preLift.Winnable ∨ H.preLift.Won by
        have (h : H.preLift.Won) : H.preLift.Winnable := (PreLift.WLift.mk _ h).winnable; tauto
      suffices ¬ Ht.preLift.Winnable → ¬ Ht.preLift.Won → ¬ H.preLift.Winnable
        → H.preLift.Losable' → H.preLift.Losable by tauto
      intro hnW hnW' hnW'' h; use h
      by_cases IsPosition H.x.val Player.one
      · let HL := PreLift.LLift.mk _ h
        by_cases hc : HL.toLift.Con
        · exact hc
        · have hlif : (PreLift.LLift.mk _ ih.1).toLift =
            HL.toLift.take (2 * k + 1 + n) (by as_aux_lemma => omega) := by
            ext1
            · simp [HL, Ht, dropLast, hn]
            · dsimp [HL, PreLift.LLift.S]
              have hG : Ht.preLift.game = H.preLift.game := by
                simp [Ht, dropLast]
              exact Game.defensiveQuasi_subtree (hG := hG) (hp := rfl) _
          have ⟨hcs, hcl⟩ :=
            (Lift.con_short_long _ (by simp_rw [Ht]; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).mp ih.lift'.con
          conv at hcs => simp [hlif, List.drop_take]
          conv at hcl => simp [hlif, List.drop_take]
          conv at hc => simp [HL.toLift.con_short_long (by dsimp [HL]; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))), hcs]
          have hnat1 : 2 * k + 1 + n - (2 * k + 2) = n - 1 := by omega
          rw [hnat1] at hcl
          have hnat3 : n - 1 + 1 = n := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp ih_1 hn ih this_1 this hnW hnW' hnW'' h h_1 hc hlif hcs hcl hnat1 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
          have hnat2 : 2 * k + 1 + n = 2 * k + 2 + (n - 1) := by omega
          have hlist : HL.toLift.liftShort.val[2 * k + 1].1
            :: ((H.x.val.drop (2 * k + 2)).take (n - 1)
            ++ [H.x.val[2 * k + 1 + n]]) = H.x.val.drop (2 * k + 1) := by
            simp_rw [hnat2]; nth_rw 2 [List.getElem_drop']
            rw [List.take_concat_get', (H.x.val.drop _).take_of_length_le (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
            simp [hcs, HL]
          have hcm := HL.concat_mem_tree (a := H.x.val[2 * k + 1 + n]) (by
            unfold HL; (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp ih_1 hn ih this_1 this hnW hnW' hnW'' h h_1 hc hlif hcs hcl hnat1 hnat3 hnat2 hlist ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))) (by
            simpa [hlist, HL] using subtree_sub _ H.x.prop) hcl (by
              intro h; apply hnW''; use n + 1
              simp_rw [WinningPosition] at h
              convert h using 2
              · simp [hlist, hn, HL]
              · (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp ih_1 hn ih this_1 this hnW hnW' hnW'' h_1 h_2 hc hlif hcs hcl hnat1 hnat3 hnat2 h hlist ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
          conv at hcm => simp [hnat2, HL]
          rw [List.getElem_drop', List.take_concat_get', List.take_of_length_le
            (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))] at hcm
          cases hc hcm
      · convert (ih.lift'.extensionLift' (by simp_rw [Ht]; (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
          ((strategyEquivSystem Ht.R).str Ht.preLift.x.val.length) (by rfl)).con
        ext1
        · ext1
          · have hm := H.x_mem_tree' hlong' (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
            conv at hm => simp [Ht, extension, PreLift.extension_losable (h := ih),
              PreLift.Losable.lift']
            generalize_proofs _ _ hL hp at hm
            exact hm
          · rfl
        · change (defensiveQuasi H.preLift.game Player.one (hyp.pruned.sub _)).1.subtree = _
          have hG : H.preLift.game = Ht.preLift.game := by
            simp [Ht, dropLast]
          exact Game.defensiveQuasi_subtree (hG := hG) (hp := rfl) _
    · exact Or.inr (ih.winnable_of_le (by simp [Ht, dropLast]))

lemma x_mem_tree_short' (h : n < 2 * k) (hp : IsPosition (H.x.val.take n) Player.one) :
  Tree.take (n + 1) (pInv (treeHom hyp)
    (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x)) H.pInv_fixing_short) =
  (H.R (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
    (H.pInv_fixing h.le)) (H.pInv_isPosition h.le hp)).valT' := by
  have hx := (Tree.take (n + 1) H.x).prop; have := H.hlvl
  rw [take_coe, ← List.take_concat_get' _ _ (by as_aux_lemma => omega)] at hx
  replace hx := subtree_compatible _ (Tree.take n H.x) hp hx
  simp only [Set.mem_singleton_iff] at hx
  rw [stratMap'_short _ _ _ (by
    simp only [subtreeIncl_coe, take_coe, List.length_take, min_le_iff, h.le, true_or])] at hx
  have hvalT := congrArg (fun e ↦ e.valT') hx
  apply Fixing.inj (f := treeHom hyp) (ht := by
    apply Fixing.mon (f := treeHom hyp) (k := 2 * k) inferInstance
    have hlen := h_length_pInv (f := treeHom hyp)
      (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x)) H.pInv_fixing_short
    have htakeLen :
        (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x)).val.length ≤ 2 * k := by
      simp [take_coe]
    have hpInvLen :
        (pInv (treeHom hyp) (Tree.take (2 * k) ((stratMap' H.R).pre.subtreeIncl H.x))
      H.pInv_fixing_short).val.length ≤ 2 * k := hlen.trans_le htakeLen
    rw [take_coe]
    simp only [List.length_take]
    exact min_le_iff.mpr (Or.inr hpInvLen))
  erw [take_apply (treeHom hyp)]
  rw [cancel_pInv_right]
  refine Eq.trans ?_ (hvalT.trans ?_)
  · ext1
    conv => simp [subtreeIncl_coe, take_coe, ExtensionsAt.valT', ExtensionsAt.val']
    rw [min_eq_left (by omega)]
    exact (min_eq_left (by omega)).symm
  · exact ExtensionsAt.map_valT' (f := treeHom hyp)
      (x := pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
        (H.pInv_fixing h.le))
      (y := (stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
      (h := by simp_rw [cancel_pInv_right])
      (a := H.R (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
        (H.pInv_fixing h.le)) (H.pInv_isPosition h.le hp))
lemma x_mem_tree_short (h : n < 2 * k) (hp : IsPosition (H.x.val.take n) Player.one) :
  (pInvTreeHomMap hyp (H.x.val.take (2 * k)))[n]'(by simpa) =
  (H.R (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
    (H.pInv_fixing h.le)) (H.pInv_isPosition h.le hp)).val := by
  have hget := congr_arg (fun x ↦ x.val[n]?) (H.x_mem_tree_short' h hp)
  conv at hget => simp
  apply Option.some_injective
  have hHlvl := H.hlvl
  have hnbase :
      n = (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
        (H.pInv_fixing h.le)).val.length := by
    have hlen := h_length_pInv (f := treeHom hyp)
      ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x)) (H.pInv_fixing h.le)
    calc
      n = ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x)).val.length := by
        simp [subtreeIncl_coe, take_coe, List.length_take]
        omega
      _ = (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
          (H.pInv_fixing h.le)).val.length := hlen.symm
  have hmapLen : (pInvTreeHomMap hyp (H.x.val.take (2 * k))).length = 2 * k := by
    rw [pInvTreeHomMap_len]
    simp [List.length_take, H.hlvl']
  have hget' := (List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq h hmapLen.symm)).symm.trans
    (List.getElem?_take_of_succ.symm.trans hget)
  have hrhs :
      (H.R (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
        (H.pInv_fixing h.le)) (H.pInv_isPosition h.le hp)).val'[n]? =
      some (H.R (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
        (H.pInv_fixing h.le)) (H.pInv_isPosition h.le hp)).val := by
    rw [List.getElem?_eq_getElem (by
      rw [ExtensionsAt.val'_length]
      exact hnbase ▸ Nat.lt_succ_self _)]
    exact congrArg some (ExtensionsAt.val'_get_last_of_eq _ hnbase)
  exact hget'.trans hrhs

lemma get_eq_get_take (hn : n < H.x.val.length) (hk : 2 * k ≤ n) : H.x.val[n] =
  (H.take (n + 1) (by as_aux_lemma => omega)).x.val[
    (H.take (n + 1) (by as_aux_lemma => omega)).x.val.length - 1]'
    (by as_aux_lemma => simp; omega) := by simp; congr; omega
lemma wLift_mem_tree (h : H.preLift.Won) : h.lift'.liftVal ∈ H.R.pre.subtree := by
  apply subtree_induction (S := ⊤) (by simpa using h.lift'.lift.prop)
  have := H.hlvl; intro n hnLift _ hp _; rcases lt_or_ge n (2 * k + 1) with hn' | hn'
  · change _ = H.R (Tree.take n h.lift'.lift) _; ext1
    have hl := H.x.prop.2 (y := H.x.val.take n)
      (a := H.x.val[n]'(by as_aux_lemma => have := H.hlvl; omega))
      (by simpa using List.take_prefix _ _) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
    conv => lhs; simp (config := {singlePass := true}) only [List.getElem_take' _ hn',
      Lift.liftVal_take_short]
    conv => simp [Lift.liftVeryShort]
    have hnShort : n < 2 * k := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn' hl ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
    have hpShort : IsPosition (H.x.val.take n) Player.one := by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn' hl hnShort ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
    have hxShort := H.x_mem_tree_short hnShort hpShort
    have hmapLen : (pInvTreeHomMap hyp (H.x.val.take (2 * k))).length = 2 * k := by
      rw [pInvTreeHomMap_len]
      simp [List.length_take, H.hlvl']
    trans (pInvTreeHomMap hyp (H.x.val.take (2 * k)))[n]'(by
      exact Nat.lt_of_lt_of_eq hnShort hmapLen.symm)
    · exact List.getElem_append_left (by
        exact Nat.lt_of_lt_of_eq hnShort hmapLen.symm)
    · convert hxShort using 1
      apply Strategy.eval_val_congr
      · rfl
      · apply Fixing.inj (f := π) (ht := by
          apply Fixing.mon (f := π) (k := 2 * k) inferInstance
          change (List.take n h.lift'.liftVal).length ≤ 2 * k
          exact (List.length_take_le n h.lift'.liftVal).trans hnShort.le)
        ext1
        change List.map Prod.fst (List.take n h.lift'.liftVal) =
          ((treeHom hyp) (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
            (H.pInv_fixing hnShort.le))).val
        rw [cancel_pInv_right]
        change List.map Prod.fst (List.take n h.lift'.liftVal) = List.take n H.x.val
        rw [List.map_take, h.lift'.liftVal_lift]
        simp [PreLift.Won.lift'_toLift]
  rcases hn'.eq_or_lt with rfl | hn'
  · conv => simp
    apply Subtype.ext
    conv => lhs; simp [Lift.liftVal]
    split_ifs
    · (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn' h_3 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
    · rw [List.getElem_append_left (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
      conv => simp [Lift.liftShort, strategyEquivSystem]
      erw [ExtensionsAt.val'_get_last_of_eq _ (by simp)]
      exact Strategy.eval_val_congr H.R H.R rfl _ _ (by ext1; simp) (by simp [IsPosition])
  · apply extensionsAt_ext_fst (x := Tree.take n h.lift'.lift) _ _
      (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
    by_cases hW : (H.take n (by as_aux_lemma => omega)).preLift.Won
    · rw [h.lift'.liftVal_lift_get (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' hW ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))]; conv => simp
      rw [H.get_eq_get_take _ (by as_aux_lemma => omega),
        x_mem_tree _ (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' hW ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' hW ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))]
      dsimp [extension, PreLift.extension]; split
      · conv => simp [Lift'.extensionMap, Lift'.extension, strategyEquivSystem]
        congr! 1
        apply Strategy.eval_val_congr
        · rfl
        · ext1
          simp only [dropLast, take_coe, take_trans, preLift_take, Lift'.lift_coe, subtreeIncl_coe]
          rw [← Lift.liftVal_take _ _ (by as_aux_lemma => omega)]
          congr 1; ext1
          · conv => simp
            congr
            (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' hW h_3 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
          · apply PreLift.WLift.toLift_mono; simp
      · rename_i _ hif
        cases hif (by as_aux_lemma =>
          conv at hW => simp [dropLast]
          conv => simp [dropLast]
          convert hW
          (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' hW hif ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
    · let H' := PreLift.WLift.mk _ h; have hux := H'.u_spec'
      have hshortLen : H'.toLift.liftShort.val.length = 2 * k + 2 := by
        exact Lift.liftShort_length H'.toLift
      have hul : H'.u.val.length > n - (2 * k + 1) := by
        conv at hW => simp [PreLift.Won]
        by_contra
        cases hW H'.u (by simp)
          (List.prefix_of_prefix_length_le hux ((List.take_prefix _ _).drop _)
          (by have := hux.length_le; (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this_1 hnLift h_1 hp h_2 hn'_1 hn' hW hux hshortLen this_2 this ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))))
      change _ = (H.R ⟨h.lift'.liftVal.take n, _⟩ _).val.1
      generalize_proofs _ _ pf2
      have hR := mem_getTree (H.R ⟨h.lift'.liftVal.take n, pf2⟩ (by
        (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' hW hux hshortLen hul pf pf_1 pf2 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))).valT'
      conv at hR => simp
      rw [ExtensionsAt.val'_take_of_le _ (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' hW hux hshortLen hul pf pf_1 pf2 hR ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))] at hR
      conv at hR => simp (disch := omega) [List.take_take]
      erw [h.lift'.liftVal_take_short (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' hW hux hshortLen hul pf pf_1 pf2 hR ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))] at hR
      erw [H'.getTree_liftShort] at hR
      conv at hR => simp
      rw [mem_pullSub_short (by
        rw [List.length_map]
        change (H.R ⟨List.take n H'.toLift.liftVal, pf2⟩ hp).val'.length ≤
          (List.map Prod.fst H'.toLift.liftShort.val ++ H'.u.val.tail).length
        rw [ExtensionsAt.val'_length]
        conv => simp [List.length_append, List.length_map, List.length_take]
        left
        change n < H'.toLift.liftShort.val.length + (H'.u.val.length - 1)
        have htarget : H'.toLift.liftShort.val.length + (H'.u.val.length - 1) =
            2 * k + 2 + (H'.u.val.length - 1) := by
          rw [hshortLen]
        exact Nat.lt_of_lt_of_eq (by omega) htarget.symm)] at hR
      replace hR := hR.1; conv at hR => simp [List.prefix_iff_eq_take]
      conv => rhs; erw [← ExtensionsAt.val'_get_last,
        ← List.getElem_map Prod.fst (h := by
          rw [List.length_map]
          change (List.take n h.lift'.liftVal).length <
            (H.R ⟨List.take n h.lift'.liftVal, pf2⟩ hp).val'.length
          rw [ExtensionsAt.val'_length]
          simp [List.length_take])]
      simp_rw (config := {singlePass := true}) [PreLift.Won.lift'_toLift, hR]
      conv => simp; erw [List.getElem_append_right (by
        rw [List.length_map]
        change H'.toLift.liftShort.val.length ≤ min n H.x.val.length
        simp only [Lift.liftShort_length, le_inf_iff]
        constructor
        · exact Nat.succ_le_of_lt hn'
        · have hnX : n < H.x.val.length := by
            simpa [PreLift.Won.lift'_toLift] using hnLift
          exact (Nat.succ_le_of_lt hn').trans (Nat.le_of_lt hnX))]
      conv => lhs; erw [h.lift'.liftVal_lift_get (by
        first
        | simpa only [PreLift.Won.lift'_toLift, Lift.liftVal_length] using hnLift
        | have hnX : n < H.x.val.length := by simpa [PreLift.Won.lift'_toLift] using hnLift
          simpa using hnX
        | simp only [ExtensionsAt.val'_length, Subtype.coe_mk, List.length_take] at *
          omega)]
      conv => simp
      rw [List.prefix_iff_eq_take] at hux; simp_rw (config := {singlePass := true}) [hux]
      rw [List.getElem_take, List.getElem_drop]
      congr 1
      change n = 2 * k + 1 + (min n H.x.val.length - H'.toLift.liftShort.val.length + 1)
      rw [hshortLen]
      have hnX : n < H.x.val.length := by
        simpa [PreLift.Won.lift'_toLift] using hnLift
      rw [min_eq_left hnX.le]
      omega

lemma lLift_mem_tree (h : H.preLift.Losable) :
  h.lift'.liftVal ∈ H.R.pre.subtree := by
  apply subtree_induction (S := ⊤) (by simpa using h.lift'.lift.prop)
  have := H.hlvl; intro n hnLift _ hp _; rcases lt_or_ge n (2 * k + 1) with hn' | hn'
  · change _ = H.R (Tree.take n h.lift'.lift) _; ext1
    have hl := H.x.prop.2 (y := H.x.val.take n)
      (a := H.x.val[n]'(by as_aux_lemma => have := H.hlvl; omega))
      (by simpa using List.take_prefix _ _) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
    conv => lhs; simp (config := {singlePass := true}) only [List.getElem_take' _ hn',
      Lift.liftVal_take_short]
    conv => simp [Lift.liftVeryShort]
    have hnShort : n < 2 * k := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn' hl ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
    have hpShort : IsPosition (H.x.val.take n) Player.one := by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn' hl hnShort ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
    have hxShort := H.x_mem_tree_short hnShort hpShort
    have hmapLen : (pInvTreeHomMap hyp (H.x.val.take (2 * k))).length = 2 * k := by
      rw [pInvTreeHomMap_len]
      simp [List.length_take, H.hlvl']
    trans (pInvTreeHomMap hyp (H.x.val.take (2 * k)))[n]'(by
      exact Nat.lt_of_lt_of_eq hnShort hmapLen.symm)
    · exact List.getElem_append_left (by
        exact Nat.lt_of_lt_of_eq hnShort hmapLen.symm)
    · convert hxShort using 1
      apply Strategy.eval_val_congr
      · rfl
      · apply Fixing.inj (f := π) (ht := by
          apply Fixing.mon (f := π) (k := 2 * k) inferInstance
          change (List.take n h.lift'.liftVal).length ≤ 2 * k
          exact (List.length_take_le n h.lift'.liftVal).trans hnShort.le)
        ext1
        change List.map Prod.fst (List.take n h.lift'.liftVal) =
          ((treeHom hyp) (pInv (treeHom hyp) ((stratMap' H.R).pre.subtreeIncl (Tree.take n H.x))
            (H.pInv_fixing hnShort.le))).val
        rw [cancel_pInv_right]
        change List.map Prod.fst (List.take n h.lift'.liftVal) = List.take n H.x.val
        rw [List.map_take, h.lift'.liftVal_lift]
        simp [PreLift.Losable.lift'_toLift]
  rcases hn'.eq_or_lt with rfl | hn'
  · conv => simp
    apply Subtype.ext
    conv => lhs; simp [Lift.liftVal]
    split_ifs
    · (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn' h_3 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))
    · rw [List.getElem_append_left (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
      conv => simp [Lift.liftShort, strategyEquivSystem]
      erw [ExtensionsAt.val'_get_last_of_eq _ (by simp)]
      exact Strategy.eval_val_congr H.R H.R rfl _ _ (by ext1; simp) (by simp [IsPosition])
  · apply extensionsAt_ext_fst (x := Tree.take n h.lift'.lift) _ _
      (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))
    rw [h.lift'.liftVal_lift_get (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))]; conv => simp
    rw [H.get_eq_get_take _ (by as_aux_lemma => omega),
      x_mem_tree _ (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp h this hnLift h_1 hp h_2 hn'_1 hn' ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))))]
    unfold extension
    rw [PreLift.extension_losable (h := h.losable_of_le (by simp [dropLast]))]
    conv => simp [Lift'.extensionMap, Lift'.extension, strategyEquivSystem]
    congr! 1
    apply Strategy.eval_val_congr
    · rfl
    · ext1
      simp only [dropLast, take_coe, take_trans, preLift_take, Lift'.lift_coe,
        PreLift.Losable.lift'_toLift, subtreeIncl_coe]
      rw [← Lift.liftVal_take _ _ (by as_aux_lemma => omega)]
      have hnX : n < H.x.val.length := by
        simpa [PreLift.Losable.lift'_toLift] using hnLift
      congr 1
      ext1
      · simp_rw [PreLift.LLift.toLift_toPreLift, Lift.take_toPreLift]
        congr
        simp [take_coe, hnX]
      · have htake : min (n + 1) ((List.take (n + 1) H.x.val).length - 1) = n := by
          rw [List.length_take, min_eq_left (Nat.succ_le_of_lt hnX)]
          omega
        change
          (defensiveQuasi
            (H.preLift.take
              (min (n + 1) ((List.take (n + 1) H.x.val).length - 1))
              (by rw [htake]; omega)).game
            Player.one (hyp.pruned.sub _)).1.subtree = _
        have hG :
            (H.preLift.take (min (n + 1) ((List.take (n + 1) H.x.val).length - 1)) (by
              rw [htake]
              omega)).game = H.preLift.game := by
          rw [PreLift.game_take]
        exact Game.defensiveQuasi_subtree (hG := hG) (hp := rfl) _

lemma take_winnable (h : H.preLift.Winnable) n :
  (H.take (2 * k + 1 + h.num + n) (by as_aux_lemma => omega)).preLift.Winnable :=
  h.takeMin_winnable.winnable_of_le (by
    rw [PreLift.Winnable.takeMin]
    rw [TreeLift.preLift_take]
    exact (PreLift.take_le_take (H := H.preLift) (hm := by omega) (hn := by omega)).mpr
      (Or.inl (by omega)))
lemma winnable_subtree (hL : H.preLift.Winnable) (hnL : ¬ ∃ h, (H.dropLast h).preLift.Won) :
  H.x.val.drop (2 * k + 1 + hL.num) ∈ hL.strat.pre.subtree := by
  apply subtree_induction (S := ⊤) (by
    refine ⟨?_, ?_⟩
    · conv => simp [PreLift.game_tree, residual_tree]
      exact subtree_sub _ H.x.prop
    · intros
      exact Set.mem_univ _)
  intro n hn _ _ _
  conv at hn => simp
  conv => simp
  have htr := (H.take (2 * k + 1 + hL.num + n + 1) (by as_aux_lemma => omega)).x_mem_tree
    (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp hL hnL hn_1 hn h hp h_1 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))) (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> expose_names <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at hyp hL hnL hn_1 hn h hp h_1 ⊢ <;> omega) | (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))); conv at htr => simp
  simp (disch := omega) only [min_eq_left, Nat.add_sub_cancel] at htr
  apply Subtype.ext; dsimp; rw [htr]
  simp only [dropLast, take_x, take_coe, List.length_take, take_trans, tsub_le_iff_right,
    min_le_iff, le_add_iff_nonneg_right, zero_le, true_or, min_eq_right, preLift_x_coe]
  simp (disch := omega) only [min_eq_left, Nat.add_sub_cancel]
  have := H.take_winnable hL n
  dsimp [extension, PreLift.extension]; split_ifs with hi
  · cases hnL ⟨by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))), by
      have hbound : n + (2 * k + 1 + hL.num) < H.x.val.length := by
        exact Nat.lt_sub_iff_add_lt.mp hn
      apply hi.won_of_le
      conv => simp [dropLast, - PreLift.le_def]
      exact (PreLift.take_le_take _ _ _).mpr (Or.inl (by
        rw [hL.prefix_num _ (by simp) rfl]
        · omega
        · rfl))⟩
  · symm; unfold PreLift.Winnable.extension PreLift.Winnable.a PreLift.Winnable.x'
    apply this.prefix_strat_apply' ((List.take_prefix _ _).drop _) (by simp) rfl
    · simp [List.take_drop]
      generalize_proofs pf
      nth_rw 1 [pf.prefix_num ((List.take_prefix _ _).drop _) (by simp) rfl]
  · rename_i _ hnotWinnable _
    exact (hnotWinnable this).elim
  · rename_i _ hnotWinnable _
    exact (hnotWinnable this).elim
end TreeLift

variable {R : Strategy (gameAsTrees hyp).2 Player.one} (y : body (stratMap' R).pre.subtree)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def bodyTake (n : ℕ) : TreeLift hyp where
  R := R
  x := body.take (2 * k + 1 + n) y
  hlvl := by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
@[simp] lemma bodyTake_take (h : 2 * k + 1 ≤ m) :
  (bodyTake y n).take m (by omega) = bodyTake y (min (m - (2 * k + 1)) n) := by
  ext1 <;> simp; congr; omega
attribute [mfld_simps] bodyTake_x
lemma takeLift_mono : (bodyTake y m).preLift ≤ (bodyTake y n).preLift ↔ m ≤ n := by
  constructor <;> intro h
  · simpa using PreLift.length_mono h
  · ext1
    · ext1; simp [h]
    · rfl
@[simp] lemma takeLift_wonPos : (bodyTake y n).preLift.WonPos = (bodyTake y 0).preLift.WonPos := by
  rw [← (takeLift_mono y).mpr (Nat.zero_le n), PreLift.wonPos_take]
@[simp] lemma takeLift_game : (bodyTake y n).preLift.game = (bodyTake y 0).preLift.game := by
  rw [← (takeLift_mono y).mpr (Nat.zero_le n), PreLift.game_take]

lemma won_of_winnable n (h : (bodyTake y n).preLift.Winnable) :
  ∃ m, (bodyTake y m).preLift.Won := by
  by_cases h' : ∃ m, (bodyTake y m).preLift.Won
  · exact h'
  · have hb : (body.drop (2 * k + 1 + h.num) y).val ∈ body h.strat.pre.subtree := by
      apply mem_body_of_take (n + 1); intro m hm
      have := (bodyTake y (h.num + m)).winnable_subtree
        (h.winnable_of_le ((takeLift_mono y).mpr (by omega))) (by
        conv at h' => simp [TreeLift.dropLast, - TreeLift.preLift_take]
        conv => simp [TreeLift.dropLast, - TreeLift.preLift_take]
        intro _; rw [bodyTake_take _ (by (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))]
        apply h')
      conv at this => simp [Stream'.take_drop]
      conv => simp [Stream'.take_drop]
      generalize_proofs pf1 pf2 pf3 at this
      have hsub : pf1.strat.pre.subtree = h.strat.pre.subtree := by
        exact h.prefix_strat_subtree
          (((Stream'.take_prefix _ _ _).mpr (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).drop _)
          (by simp) rfl
      simp_rw [add_assoc] at this ⊢; convert (hsub ▸ this) using 4
      exact (WinningPrefix.prefix_num _
        (((Stream'.take_prefix _ _ _).mpr (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))))).drop _)
        (by simp) rfl).symm
    have hw := h.strat_winning hb
    conv at hw => simp [PreLift.game_tree, PreLift.game_payoff]
    obtain ⟨u, hu1, hu2⟩ := hw.2
    use u.length
    conv => simp [PreLift.Won]
    use u, hu1
    conv =>
      simp [← Stream'.take_drop, List.prefix_iff_eq_take, Stream'.take_take,
        - Function.iterate_succ]
    rw [principalOpen_iff_restrict] at hu2; convert hu2 using 2
    conv => simp [List.take_drop]
    rw [← Stream'.drop_append_of_le_length _ _ _ (by simp)]
    generalize_proofs pf; suffices pf.num ≤ n by simp [this]
    simpa using pf.num_le_length

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def wonLift (h : (bodyTake y n).preLift.Won) : body R.pre.subtree :=
  have h' k : (bodyTake y (n + k)).preLift.Won := h.won_of_le ((takeLift_mono y).mpr (by omega))
  bodyEquivSystem.inv.app ⟨_, R.pre.subtree⟩ ⟨fun k ↦
      ⟨(h' k).lift'.liftVal.take k, ⟨take_mem ⟨_, (bodyTake y _).wLift_mem_tree _⟩, by
        rw [List.length_take, min_eq_left]
        change k ≤ (h' k).lift'.toLift.liftVal.length
        rw [Lift.liftVal_length]
        simp [PreLift.Won.lift'_toLift, bodyTake]
        omega⟩⟩, fun k ↦
      ((Lift.liftVal_mono ((takeLift_mono y).mpr (Nat.le_succ _))
        (PreLift.WLift.toLift_mono ((takeLift_mono y).mpr (Nat.le_succ _)))).take k).trans
      ((h' (k + 1)).lift'.liftVal.take_prefix_take_left (Nat.le_succ _))⟩
lemma wonLift_map (h : (bodyTake y n).preLift.Won) :
  (bodyFunctor.map π ⟨(wonLift y h).val, body_mono R.pre.subtree_sub (wonLift y h).prop⟩).val
  = y.val := by
  rw [treeHom_body]
  ext n'
  simp only [wonLift]
  let hlong : (bodyTake y (n + (n' + 1))).preLift.Won :=
    h.won_of_le ((takeLift_mono y).mpr (by omega))
  change ((List.take (n' + 1) hlong.lift'.liftVal)[n']).1 = y.val n'
  rw [List.getElem_take]
  rw [Lift'.liftVal_lift_get] <;> simp [Stream'.get]; omega
/-- Auxiliary declaration for the Borel determinacy formalization. -/
  def lostLift (h : ∀ n, (bodyTake y n).preLift.Losable) : body R.pre.subtree :=
    bodyEquivSystem.inv.app ⟨_, R.pre.subtree⟩ ⟨fun k ↦
      ⟨(h k).lift'.liftVal.take k, ⟨take_mem ⟨_, (bodyTake y _).lLift_mem_tree _⟩, by
        rw [List.length_take, min_eq_left]
        change k ≤ (h k).lift'.toLift.liftVal.length
        rw [Lift.liftVal_length]
        simp [PreLift.Losable.lift'_toLift, bodyTake]⟩⟩, fun k ↦
      ((Lift.liftVal_mono ((takeLift_mono y).mpr (Nat.le_succ _))
        (PreLift.LLift.toLift_mono ((takeLift_mono y).mpr (Nat.le_succ _)))).take k).trans
      ((h (k + 1)).lift'.liftVal.take_prefix_take_left (Nat.le_succ _))⟩
lemma lostLift_map (h : ∀ n, (bodyTake y n).preLift.Losable) :
  (bodyFunctor.map π ⟨(lostLift y h).val, body_mono R.pre.subtree_sub (lostLift y h).prop⟩).val
  = y.val := by
  rw [treeHom_body]
  ext n'
  simp only [lostLift]
  let hlong : (bodyTake y (n' + 1)).preLift.Losable := h (n' + 1)
  change ((List.take (n' + 1) hlong.lift'.liftVal)[n']).1 = y.val n'
  rw [List.getElem_take]
  rw [Lift'.liftVal_lift_get] <;> simp [Stream'.get]; omega

lemma body_stratMap {G : Game A} {k : ℕ} {hyp : Hyp G k}
  {R : Strategy (gameAsTrees hyp).2 Player.one} (y : body (stratMap' R).pre.subtree) :
  ∃ x : body R.pre.subtree, (bodyFunctor.map π
    ⟨x.val, body_mono R.pre.subtree_sub x.prop⟩).val = y.val :=
  by
  classical
  exact if h : ∀ n, (bodyTake y n).preLift.Losable then ⟨lostLift y h, lostLift_map y h⟩
  else by
    obtain ⟨n, h⟩ := by simpa using h
    have : ∃ n, (bodyTake y n).preLift.Won := by
      have := (bodyTake y n).losable_or_winnable; have := won_of_winnable y n; tauto
    let ⟨n, h⟩ := this
    exact ⟨wonLift y h, wonLift_map y h⟩

end «Section1»
end GaleStewartGame.BorelDet.One

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.CoveringLim. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.CoveringLim

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame
open CategoryTheory
open Descriptive Tree
namespace Covering

noncomputable section «Section1»
variable {p : Player} {F : ℕᵒᵖ ⥤ PTrees} {K k m n m' n' : ℕ}
  (hF : ∀ k, Fixing (K + k) (F.map (homOfLE k.le_succ).op))

include hF in lemma transition_fixing_full {m n} (h : m ≤ n) :
  Fixing (K + m) (F.map (homOfLE h).op) := by
  obtain ⟨k, rfl⟩ := le_iff_exists_add.mp h
  rw [← recComp.functor]; apply recComp_induction _ (fun _ ↦ fixing_id _ _)
    (fun _ _ ↦ fixing_comp _ _ _) _ _ _ (fun n ↦ fixing_mon _ (hF (m + n)) (by omega))
include hF in lemma transition_fixing {m n} (h : m ≤ n) :
  Fixing m (F.map (homOfLE h).op) := by
  apply fixing_mon
  · apply transition_fixing_full hF h
  · omega
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev limConePt : PTrees := ⟨(limCone (F ⋙ PTreeForget)).pt, by
  constructor
  · apply lim_isPruned
    · intro n
      exact (hF n).1.mon (by omega)
    · intro n
      exact pTrees_isPruned _
  · apply lim_ne
    · intro n
      exact (hF n).1.mon (by omega)
    · intro n
      exact pTrees_ne _⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev limConeπMap n : (limConePt hF).1 ⟶ (F.obj (Opposite.op n)).1 :=
  (limCone (F ⋙ PTreeForget)).π.app ⟨n⟩
lemma limConeπMap_nat {n m : ℕ} (h : n ≤ m) :
  limConeπMap hF m ≫ (F.map (homOfLE h).op).toHom = limConeπMap hF n :=
  ((limCone (F ⋙ PTreeForget)).π.naturality (homOfLE h).op).symm
instance limConeπ_fixing_full k : Tree.Fixing (K + k) (limConeπMap hF k) :=
  proj_fixing (F ⋙ PTreeForget) K (fun n ↦ (hF n).1) k

open ResStrategy
lemma fromMap_comp' k {S T U : Trees} (f : S ⟶ T) (g : T ⟶ U)
  (hf : Tree.Fixing k f) (hg : Tree.Fixing k g)
  (S' : ResStrategy S p k) :
  (fromMap (f ≫ g)) S' = (fromMap g hg) ((fromMap f hf) S') := by
  ext1 x _ hl; apply ExtensionsAt.ext_valT'
  simp_rw [fromMap, ExtensionsAt.map_valT', CategoryTheory.comp_apply, ← pInv_comp']
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def limConeStr n : PTreesS.mk (limConePt hF) ⟶ PTreesS.mk (F.obj (Opposite.op n)) where
  toFun := fun p m S ↦
    (F.map (homOfLE (by simp)).op).str.toFun p m
      (S.fromMap (limConeπMap hF (m ⊔ n)))
  con := by
    intro p k m h S
    have ineq : m ⊔ n ≤ k ⊔ n := sup_le_sup_right h n
    have hsp : homOfLE (by simp : n ≤ k ⊔ n) = homOfLE (by simp) ≫ homOfLE ineq := by
      apply Subsingleton.elim
    simp_rw [LvlStratHom.con, hsp, op_comp, Functor.map_comp, comp_covering_str_apply,
      ResStrategy.res_fromMap, ← limConeπMap_nat hF ineq]
    rw [fromMap_comp', fixing_snd_mon (by simp : m ≤ m ⊔ n) _ (transition_fixing hF ineq)]
lemma limConeStr_nat {n m : ℕ} (h : n ≤ m) :
  limConeStr hF m ≫ (F.map (homOfLE h).op).str = limConeStr hF n := by
  ext p k S x hx hl
  simp only [homOfLE_leOfHom, LvlStratHom.comp_toFun, Function.comp_apply]
  have ineq : k ⊔ n ≤ k ⊔ m := sup_le_sup_left h k
  have hFm : F.map (homOfLE (by simp)).op ≫ F.map (homOfLE h).op
    = F.map (homOfLE ineq).op ≫ F.map (homOfLE (by simp)).op := by
    simp_rw [← F.map_comp]; congr! 1
  simp_rw [limConeStr, ← comp_covering_str_apply]
  rw [hFm, comp_covering_str_apply, fixing_snd_mon
    (by simp) _ (transition_fixing hF ineq), ← ResStrategy.fromMap_comp']
  simp_rw [limConeπMap_nat]

lemma cast_limConeStr {m m' : ℕ} (h : m' = m)
  (hi : Tree.Fixing k (limConeπMap hF m) := by as_aux_lemma => (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) {S} :
  ((F.map (homOfLE h.le).op).str.toFun p k) ((ResStrategy.fromMap (limConeπMap hF m)) S)
    = ResStrategy.fromMap (f := limConeπMap hF m') (h := by subst h; exact hi) S
    := by subst h; simp

lemma limConeStr_large S n x hx hl (h : k ≤ n) :
  (((limConeStr hF n).toFun p k S) (limConeπMap hF n x)
    (by as_aux_lemma => (first | done | ((try cases_type* GaleStewartGame.Player) <;> (try apply_fun List.length at *) <;> (first | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> omega) | (simp_all (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))) (by simpa only [LenHom.h_length_simp])).valT'
  --no as_aux_lemma => causes problems after proof, so misunderstood def
  = limConeπMap hF n (S x hx hl).valT' := by
  rw [limConeStr, cast_limConeStr hF (by simp [h]), ResStrategy.fromMap_valT']

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def coveringLiftBodySystem {T U : PTrees} (f : T ⟶ U) (y : bodySystem.obj U.1)
  (S : StrategySystem T.1 p) (yc : consistent y (((LvlStratHom.system p).map f.str S))) :=
  ((bodyLiftExists_iff_system _ _).mp f.h_body _ yc).choose
lemma coveringLiftBodySystem_spec1 {T U : PTrees} (f : T ⟶ U) (y : bodySystem.obj U.1)
  (S : StrategySystem T.1 p) (yc : consistent y (((LvlStratHom.system p).map f.str S))) :
  consistent (coveringLiftBodySystem f y S yc) S :=
  ((bodyLiftExists_iff_system _ _).mp f.h_body _ yc).choose_spec.1
lemma coveringLiftBodySystem_spec2 {T U : PTrees} (f : T ⟶ U) (y : bodySystem.obj U.1)
  (S : StrategySystem T.1 p) (yc : consistent y (((LvlStratHom.system p).map f.str S))) :
  bodySystem.map f.toHom (coveringLiftBodySystem f y S yc) = y :=
  ((bodyLiftExists_iff_system _ _).mp f.h_body _ yc).choose_spec.2

lemma ineq_rec n k : n ⊔ k ≤ n ⊔ (k + 1) := by apply sup_le_sup_left; simp
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def mapIneqRec n k := F.map (homOfLE (ineq_rec n k)).op
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def limConeBodyLifts (S : (LvlStratHom.system p).obj ⟨limConePt hF⟩)
  (y : bodySystem.obj (F.obj (Opposite.op (n ⊔ 0))).1)
  (yc : consistent y ((LvlStratHom.system p).map (limConeStr hF (n ⊔ 0)) S)) :
    ∀ k, Σ' (y : bodySystem.obj (F.obj (Opposite.op (n ⊔ k))).1),
    consistent y ((LvlStratHom.system p).map (limConeStr hF (n ⊔ k)) S)
  | 0 => ⟨y, yc⟩
  | k + 1 =>
    let ih := limConeBodyLifts S y yc k
    let S' := (LvlStratHom.system p).map (limConeStr hF (n ⊔ (k + 1))) S
    have yc' : consistent ih.1 (((LvlStratHom.system p).map (mapIneqRec n k).str) S') := by
      have hmap :
          ((LvlStratHom.system p).map (mapIneqRec n k).str) S' =
            ((LvlStratHom.system p).map (limConeStr hF (n ⊔ k))) S := by
        change ((LvlStratHom.system p).map
            (limConeStr hF (n ⊔ (k + 1)) ≫
              (F.map (homOfLE (ineq_rec n k)).op).str)) S =
          ((LvlStratHom.system p).map (limConeStr hF (n ⊔ k))) S
        rw [limConeStr_nat hF (ineq_rec n k)]
      rw [hmap]
      exact ih.2
    ⟨coveringLiftBodySystem (mapIneqRec n k) ih.1 S' yc',
    coveringLiftBodySystem_spec1 (mapIneqRec n k) ih.1 S' yc'⟩
lemma limCone_body_is_lift (S : (LvlStratHom.system p).obj ⟨limConePt hF⟩)
  (y : bodySystem.obj (F.obj (Opposite.op (n ⊔ 0))).1)
  (yc : consistent y ((LvlStratHom.system p).map (limConeStr hF (n ⊔ 0)) S)) k m :
  (resEq m).map (mapIneqRec n k).toHom ((limConeBodyLifts hF S y yc (k + 1)).1.res m)
  = (limConeBodyLifts hF S y yc k).1.res m := by
  let ih := limConeBodyLifts hF S y yc k
  let S' := (LvlStratHom.system p).map (limConeStr hF (n ⊔ (k + 1))) S
  have yc' : consistent ih.1 (((LvlStratHom.system p).map (mapIneqRec n k).str) S') := by
    have hmap :
        ((LvlStratHom.system p).map (mapIneqRec n k).str) S' =
          ((LvlStratHom.system p).map (limConeStr hF (n ⊔ k))) S := by
      change ((LvlStratHom.system p).map
          (limConeStr hF (n ⊔ (k + 1)) ≫
            (F.map (homOfLE (ineq_rec n k)).op).str)) S =
        ((LvlStratHom.system p).map (limConeStr hF (n ⊔ k))) S
      rw [limConeStr_nat hF (ineq_rec n k)]
    rw [hmap]
    exact ih.2
  have hs := coveringLiftBodySystem_spec2 (mapIneqRec n k) ih.1 S' yc'
  simp_rw [limConeBodyLifts]
  rw [← (congr_arg BodySystemObj.res hs)]; rfl

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def limConeBodySystem (S : (LvlStratHom.system p).obj ⟨limConePt hF⟩)
  (y : bodySystem.obj (F.obj (Opposite.op (n ⊔ 0))).1)
  (yc : consistent y ((LvlStratHom.system p).map (limConeStr hF (n ⊔ 0)) S)) :
  bodySystem.obj (limConePt hF).1 where
    res := fun k ↦
      have : Tree.Fixing k (limConeπMap hF (n ⊔ k)) := by (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))
      inv ((resEq k).map (limConeπMap hF (n ⊔ k)))
      ((limConeBodyLifts hF S _ yc k).1.res k)
    con := by
      intro k; simp only [Set.mem_setOf_eq]; rw [← limCone_body_is_lift]
      have hnat := congr_arg (resEq k).map <| limConeπMap_nat hF (ineq_rec n k)
      simp_rw [Functor.map_comp] at hnat
      have htr : Tree.Fixing (k + 1) (limConeπMap hF (n ⊔ (k + 1))) := by (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))
      have : Tree.Fixing k (limConeπMap hF (n ⊔ (k + 1))) := by (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))
      have : Tree.Fixing k (limConeπMap hF (n ⊔ k)) := by (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))
      rw [mapIneqRec, iso_cancel_comp _ _ _ _ hnat]
      simp_rw [List.prefix_iff_eq_take, resEq_len]
      -- Regression: the second rewrite needs the explicit fixing proof.
      simp_rw [inv_val_eq_pInv_val', inv_val_eq_pInv_val' _ _ htr]
      simp_rw [← take_apply_pInv_val]
      congr; simp_rw [bodySystem_take]
      simp only [le_add_iff_nonneg_right, zero_le, inf_of_le_right]

lemma consistent_cast {S T : Trees} (h : S = T)
  {S' : StrategySystem S p} {S'' : StrategySystem T p} (h' : HEq S' S'')
  (y : bodySystem.obj S) (hc : consistent y S') :
  consistent (cast (by rw [h]) y : bodySystem.obj T) S'' := by
  subst h h'; exact hc
lemma cancel_resEq_inv_cast {m n} (h : n = m) (h' : k ≤ m) (x : (resEq k).obj _) :
  have : FixingEq k (limConeπMap hF n) := by
    subst h; exact fixingEq_of_fixing (h := by (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
  ((resEq k).map (limConeπMap hF m)) (inv ((resEq k).map (limConeπMap hF n)) x)
  = cast (by simp [h]) x := by
    subst h
    have : FixingEq k (limConeπMap hF n) := fixingEq_of_fixing (h := by (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega))))
    apply cancel_inv_right_types
lemma cancel_pInv_cast {m n} (h : m = n) x [Tree.Fixing x.val.length (limConeπMap hF n)] :
  (limConeπMap hF m (pInv (limConeπMap hF n) x)) = cast (by rw [h]) x :=
  by subst h; simp
lemma cast_lifts' {m n} (h : m = n) {S : (LvlStratHom.system p).obj ⟨limConePt hF⟩} {y} hy :
  (⟨((limConeBodyLifts hF S y hy n).1.res m).val, by apply resEq_mem⟩ :
    (F.obj (Opposite.op (k ⊔ n))).1)
  = ⟨((limConeBodyLifts hF S y hy n).1.res n).val, by apply resEq_mem⟩ :=
  by subst h; rfl

lemma take_apply_val_resEq {S T} (f : S ⟶ T) (k n : ℕ) (x : (resEq k).obj S) :
  (f ⟨x.val.take n, take_mem (resEq.val' x)⟩).val = (f (resEq.val' x)).val.take n :=
  by apply take_apply_val (x := resEq.val' x)

lemma limCone_body_is_lift' (S : (LvlStratHom.system p).obj ⟨limConePt hF⟩)
  (y : bodySystem.obj (F.obj (Opposite.op (n ⊔ 0))).1)
  (yc : consistent y ((LvlStratHom.system p).map (limConeStr hF (n ⊔ 0)) S)) k m :
  ((mapIneqRec n k).toHom
    (resEq.val' ((limConeBodyLifts hF S y yc (k + 1)).1.res m)))
  = resEq.val' ((limConeBodyLifts hF S y yc k).1.res m) := by
  ext1
  apply congr_arg Subtype.val (limCone_body_is_lift hF S y yc k m)

lemma limConeBodySystem_map_contains (S : (LvlStratHom.system p).obj ⟨limConePt hF⟩)
  (y : bodySystem.obj (F.obj (Opposite.op (n ⊔ 0))).1)
  (yc : consistent y ((LvlStratHom.system p).map (limConeStr hF (n ⊔ 0)) S))
  (x : (limConePt hF).1)
  (hc : (BodySystemObj.ofObj (limConeBodySystem hF S y yc)).containsTree x) :
  (BodySystemObj.ofObj (limConeBodyLifts hF S y yc (x.val.length + 1)).1).containsTree
    ((limConeπMap hF (n ⊔ (x.val.length + 1))) x) := by
  unfold BodySystemObj.containsTree at hc ⊢
  simp only [LenHom.h_length_simp]
  have hfix : Tree.Fixing x.val.length (mapIneqRec (F := F) n x.val.length).toHom := by
    exact (transition_fixing hF (ineq_rec n x.val.length)).1.mon (by simp)
  apply Tree.Fixing.inj (mapIneqRec (F := F) n x.val.length).toHom
    (ht := by simpa only [LenHom.h_length_simp] using hfix)
  rw [← CategoryTheory.comp_apply]
  change
    (ConcreteCategory.hom
      (limConeπMap hF (n ⊔ (x.val.length + 1)) ≫
        (F.map (homOfLE (ineq_rec n x.val.length)).op).toHom)) x =
    (mapIneqRec (F := F) n x.val.length).toHom
      (resEq.val' ((limConeBodyLifts hF S y yc (x.val.length + 1)).1.res x.val.length))
  rw [limConeπMap_nat hF (ineq_rec n x.val.length)]
  rw [limCone_body_is_lift' hF S y yc x.val.length x.val.length]
  change (limConeπMap hF (n ⊔ x.val.length)) x =
    resEq.val' ((limConeBodyLifts hF S y yc x.val.length).1.res x.val.length)
  conv_lhs =>
    arg 2
    rw [hc]
  change
    resEq.val'
      (((resEq x.val.length).map (limConeπMap hF (n ⊔ x.val.length)))
        ((limConeBodySystem hF S y yc).res x.val.length)) =
    resEq.val' ((limConeBodyLifts hF S y yc x.val.length).1.res x.val.length)
  simp [limConeBodySystem]

lemma limConeBodySystem_project (S : (LvlStratHom.system p).obj ⟨limConePt hF⟩)
  (y : bodySystem.obj (F.obj (Opposite.op (n ⊔ 0))).1)
  (yc : consistent y ((LvlStratHom.system p).map (limConeStr hF (n ⊔ 0)) S)) k :
  (limConeπMap hF (n ⊔ k)) (resEq.val' ((limConeBodySystem hF S y yc).res k)) =
    resEq.val' ((limConeBodyLifts hF S y yc k).1.res k) := by
  change
    resEq.val'
      (((resEq k).map (limConeπMap hF (n ⊔ k)))
        ((limConeBodySystem hF S y yc).res k)) =
    resEq.val' ((limConeBodyLifts hF S y yc k).1.res k)
  simp [limConeBodySystem]

lemma limCone_body_consistent (S : (LvlStratHom.system p).obj ⟨limConePt hF⟩)
    (y : bodySystem.obj (F.obj (Opposite.op (n ⊔ 0))).1)
    (yc : consistent y ((LvlStratHom.system p).map (limConeStr hF (n ⊔ 0)) S)) :
    consistent (limConeBodySystem hF S y yc) S := by
  intro x hp hc; rw [BodySystemObj.bodySystem_contains_iff']
  apply Tree.Fixing.inj (limConeπMap hF (n ⊔ (x.val.length + 1))) _
  unfold resEq.val'
  rw [← limConeStr_large (h := by simp_rw [le_sup_iff, le_add_iff_nonneg_right, zero_le, or_true])]
  simp only [limConeBodySystem, ExtensionsAt.valT'_coe, ExtensionsAt.val'_length]
  have :
      Tree.Fixing (x.val.length + 1) (limConeπMap hF (n ⊔ (x.val.length + 1))) := by
    (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))
  change _ = (limConeπMap hF (n ⊔ (x.val.length + 1)))
    (resEq.val' ((limConeBodySystem hF S y yc).res (x.val.length + 1)))
  rw [limConeBodySystem_project hF S y yc (x.val.length + 1)]
  have h :=
    ((limConeBodyLifts hF S _ yc) (x.val.length + 1)).2
      ((limConeπMap hF (n ⊔ (x.val.length + 1))) x)
      (by simpa only [IsPosition.iff_lenHom] using hp)
      (by
        rw [BodySystemObj.bodySystem_contains_iff] at hc ⊢
        exact limConeBodySystem_map_contains hF S y yc x hc)
  rw [BodySystemObj.bodySystem_contains_iff'] at h
  simp_rw [BodySystemObj.containsTree] at h
  unfold resEq.val' at h ⊢
  simp_rw [ExtensionsAt.valT'_coe, ExtensionsAt.val'_length, LenHom.h_length_simp] at h
  exact h

lemma cast_apply_F (h : n ≤ m) (hn : n = n') (x : (resEq k).obj (F.obj (Opposite.op m)).1)
  hpr2 (hpr1 : (x : (resEq k).obj (F.obj (Opposite.op m)).1).val ∈ (F.obj (Opposite.op m)).1.2) :
  ((F.map (homOfLE h).op).toHom
    ⟨(x : (resEq k).obj (F.obj (Opposite.op m)).1).val, hpr1⟩ :
      (F.obj (Opposite.op n)).1).val
    = cast (by subst hn; rfl)
      ((F.map (homOfLE (by subst hn; exact h)).op).toHom ⟨x.val, hpr2⟩ :
        (F.obj (Opposite.op n')).1).val := by
  subst hn; rfl
lemma lifts_cast_lifts (hm : m = m') (hn : n = n') (y : bodySystem.obj (F.obj (Opposite.op m)).1) :
  cast (by rw [hm]) ((cast (by rw [hm]) y : bodySystem.obj (F.obj (Opposite.op m')).1).res n).val
  = (y.res n').val := by subst hm hn; rfl

lemma limCone_body_is_lift_fin (S : (LvlStratHom.system p).obj ⟨limConePt hF⟩)
  (y : bodySystem.obj (F.obj (Opposite.op (n ⊔ 0))).1)
  (yc : consistent y ((LvlStratHom.system p).map (limConeStr hF (n ⊔ 0)) S)) k m :
  ((F.map (homOfLE (by simp)).op).toHom
    (resEq.val' ((limConeBodyLifts hF S y yc k).1.res m))).val
  = (y.res m).val := by
  change _ = (resEq.val' (y.res m)).val
  congr 1
  induction k with
  | zero => simp [limConeBodyLifts]
  | succ k ih =>
    have h : F.map (homOfLE (by simp)).op
      = mapIneqRec n k ≫ F.map (homOfLE (by simp : n ⊔ 0 ≤ n ⊔ k)).op := by
      rw [mapIneqRec, ← Functor.map_comp]; congr
    rwa [h, comp_covering_toHom, CategoryTheory.comp_apply, limCone_body_is_lift']

lemma limConeBodySystem_lift (S : (LvlStratHom.system p).obj ⟨limConePt hF⟩)
  (y : bodySystem.obj (F.obj (Opposite.op n)).1)
  (yc : consistent (cast (by simp) y) ((LvlStratHom.system p).map (limConeStr hF (n ⊔ 0)) S)) :
  bodySystem.map (limConeπMap hF n) (limConeBodySystem hF S _ yc) = y := by
  apply BodySystemObj.obj_ext
  apply BodySystemObj.ext
  funext k
  apply resEq_ext
  rw [← bodySystem_take' (BodySystemObj.ofObj y) (by simp : k ≤ n ⊔ k),
    limConeBodySystem, bodySystem_take_val,
    inf_of_le_right (by apply le_sup_right), ← limConeπMap_nat hF (by simp : n ≤ n ⊔ k)]
  have hfix : Tree.Fixing k (limConeπMap hF (n ⊔ k)) := by (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))
  dsimp [BodySystemObj.ofObj, bodySystem, resEq_map]
  change
    ((limConeπMap hF (n ⊔ k) ≫
        (F.map (homOfLE (by simp : n ≤ n ⊔ k)).op).toHom)
      (resEq.val'
        (inv ((resEq k).map (limConeπMap hF (n ⊔ k)))
          ((limConeBodyLifts hF S (cast (by simp) y) yc k).1.res k)))).val =
      (y.res k).val
  rw [CategoryTheory.comp_apply]
  have hcancel :
      (limConeπMap hF (n ⊔ k))
        (resEq.val' (inv ((resEq k).map (limConeπMap hF (n ⊔ k)))
          ((limConeBodyLifts hF S (cast (by simp) y) yc k).1.res k))) =
        resEq.val' ((limConeBodyLifts hF S (cast (by simp) y) yc k).1.res k) := by
    exact congrArg (resEq.val' (S := (F.obj (Opposite.op (n ⊔ k))).1))
      (cancel_inv_right_types ((resEq k).map (limConeπMap hF (n ⊔ k)))
        ((limConeBodyLifts hF S (cast (by simp) y) yc k).1.res k))
  rw [hcancel]
  erw [cast_apply_F (n := n) (n' := n ⊔ 0)]
  · change cast (by simp)
        (((F.map (homOfLE (by simp : n ⊔ 0 ≤ n ⊔ k)).op).toHom
          (resEq.val' ((limConeBodyLifts hF S (cast (by simp) y) yc k).1.res k))).val) =
        (y.res k).val
    rw [limCone_body_is_lift_fin hF S (cast (by simp) y) yc k k]
    simpa using
      (lifts_cast_lifts (F := F) (hm := (by simp : n = n ⊔ 0)) (hn := rfl) y)
  · simp

/-- Auxiliary declaration for the Borel determinacy formalization. -/
def limConeπ n : limConePt hF ⟶ F.obj (Opposite.op n) where
  toHom := limConeπMap hF n
  str := limConeStr hF n
  h_body := by
    have : ∀ k, FixingEq k (limConeπMap hF (n ⊔ k)) :=
      fun k ↦ (fixing_iff_fixingEq (n ⊔ k) _).mp (by (first | done | (simp (config := {failIfUnchanged := false}) only [mfld_simps] at * <;> (try exact fixing_iso) <;> (apply Fixing.mon inferInstance; simp (config := {failIfUnchanged := false}) only [mfld_simps] <;> omega)))) k (by simp)
    rw [bodyLiftExists_iff_system]
    intro p S y yc
    have yc' : consistent (cast (by simp) y : bodySystem.obj (F.obj (Opposite.op (n ⊔ 0))).1)
      ((LvlStratHom.system p).map (limConeStr hF (n ⊔ 0)) S) :=
      consistent_cast (by simp) (by
        have hn : n ⊔ 0 = n := by simp
        rw [hn]
        simp [LvlStratHom.systemToObj, LvlStratHom.systemOfObj]
        rfl) y yc
    use limConeBodySystem hF S _ yc'
    exact ⟨limCone_body_consistent hF S _ yc', limConeBodySystem_lift hF S _ yc'⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def limCone : Limits.Cone F where
  pt := limConePt hF
  π := {
    app := fun ⟨n⟩ ↦ limConeπ hF n
    naturality := fun ⦃_ _⦄ f ↦
      Covering.ext ((Tree.limCone _).π.naturality f) ((limConeStr_nat hF _).symm)
  }
lemma limCone_fixing n : Fixing (K + n) ((limCone hF).π.app (Opposite.op n)) := by
  use limConeπ_fixing_full hF n; intro p; ext S
  simp_rw [limCone, limConeπ, limConeStr,
    (transition_fixing_full hF (by simp : n ≤ (K + n) ⊔ n)).2 p,
    ← ResStrategy.fromMap_comp', limConeπMap_nat]
  rfl

end «Section1»
end GaleStewartGame.Covering

end

section

/- From BorelGraphMission.KernelDeterminacyPool.Proof.BorelDeterminacy. -/
set_option autoImplicit true

/-
Copyright (c) 2026 Sven Manthe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Manthe
-/


/-!
# BorelGraphMission.KernelDeterminacyPool.Proof.BorelDeterminacy

Auxiliary declarations for the Borel determinacy formalization.
-/


namespace GaleStewartGame
open Descriptive Tree Covering Stream'.Discrete
open MeasureTheory CategoryTheory
noncomputable section «Section1»

namespace BorelDet
variable {A : Type} {G : Game A} {k : ℕ} (hyp : Hyp G k)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev Gh : Games := ⟨A, G, hyp.pruned, hyp.nonempty⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
abbrev G'h : Games :=
  ⟨A' (hyp := hyp), G' (hyp := hyp), gameTree_isPruned (hyp := hyp),
    gameTree_ne (hyp := hyp)⟩
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def treeCov : (G'h hyp).tree ⟶ (Gh hyp).tree where
  toHom := π (hyp := hyp)
  str := {
    toFun := by rintro (_ | _) <;> [apply Zero.stratMap; apply One.stratMap]
    con := by rintro (_ | _) _ _ _ _ <;> rfl
  }
  h_body := by
    rintro (_ | _)
    · apply Zero.body_stratMap
    · apply One.body_stratMap
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def gameCov : Games.Covering (G'h hyp) (Gh hyp) where
  toCovering := treeCov hyp
  hpre := game_payoff hyp
lemma main_lemma {G : Games} (hC : IsClosed G.2.1.payoff) : G.IsUnravelable :=
  fun k ↦ ⟨G'h (k := k) ⟨hC, G.2.2.1, G.2.2.2⟩, gameCov _, by
    unfold gameCov treeCov
    let hyp' : Hyp G.2.1 k := ⟨hC, G.2.2.1, G.2.2.2⟩
    refine ⟨(treeHom_fixing (hyp := hyp')).mon (by omega), ?_⟩
    intro p
    cases p
    · funext R x hp hl
      apply ExtensionsAt.ext_valT'
      have hshort : x.val.length ≤ 2 * k := le_trans hl (by omega)
      conv => simp [Zero.stratMap, hshort, ResStrategy.fromMap, ResStrategy.res, π]
      exact ExtensionsAt.map_valT' (f := treeHom hyp') _ _
    · funext R x hp hl
      apply ExtensionsAt.ext_valT'
      have hshort : x.val.length ≤ 2 * k := le_trans hl (by omega)
      conv => simp [One.stratMap, hshort, ResStrategy.fromMap, ResStrategy.res, π]
      exact ExtensionsAt.map_valT' (f := treeHom hyp') _ _, payoff_clopen⟩
end BorelDet
namespace BorelDet'

variable (T : PTrees) (W : Set (body T.1.2)) {n : ℕ}
/-- Auxiliary declaration for the Borel determinacy formalization. -/
@[simps] def extendToGame : Games where
  fst := T.1.1
  snd := {
    fst := {
      tree := T.1.2
      payoff := W
    }
    snd := T.2
  }

/-- a slight strengthening of Martin's notion of unravelable games to facilitate Borel induction -/
def UniversallyUnravelable :=
  ∀ ⦃T'⦄ (f : T' ⟶ T), (extendToGame T' <| (bodyFunctor.map f.toHom)⁻¹' W).IsUnravelable
lemma unravelable_complement (h : UniversallyUnravelable T W) :
  UniversallyUnravelable T Wᶜ := by
  intro _ f n; obtain ⟨G, f, ht, hc⟩ := h f n
  use extendToGame G.tree G.2.1.payoffᶜ
  use { toCovering := f.toCovering, hpre := (by
    rw [← f.hpre]
    ext x
    rfl) }, ht
  exact hc.compl
lemma closed_unravelable (h : IsClosed W) : UniversallyUnravelable T W := by
  intro T' f; apply BorelDet.main_lemma
  exact h.preimage (LenHom.bodyMap_continuous f.toHom)
lemma open_unravelable (h : IsOpen W) : UniversallyUnravelable T W := by
  rw [← compl_compl W]; apply unravelable_complement; apply closed_unravelable
  exact isClosed_compl_iff.mpr h
lemma unravelable_preimage {T' T : PTrees} (f : T' ⟶ T) W (h : UniversallyUnravelable T W) :
  UniversallyUnravelable T' ((bodyFunctor.map f.toHom)⁻¹' W) := by
  intro _ g
  convert h (g ≫ f) using 2
  ext x
  simp only [Set.mem_preimage, comp_covering_toHom, CategoryTheory.Functor.map_comp]
  rfl

/-- Auxiliary declaration for the Borel determinacy formalization. -/
structure PartiallyUnravelled (n : ℕ) where
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  carrier : PTrees
  /-- Auxiliary declaration for the Borel determinacy formalization. -/
  sets : ℕ → PSigma (UniversallyUnravelable carrier)
  unrav : ∀ m < n, IsOpen (sets m).1
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def PartiallyUnravelled.continue (G : PartiallyUnravelled n) (k : ℕ) :
  Σ' (G' : PartiallyUnravelled (n + 1)) (f : G'.carrier ⟶ G.carrier),
  Covering.Fixing (k + n) f ∧
  ∀ n, (G'.sets n).1 = (bodyFunctor.map f.toHom)⁻¹' (G.sets n).1 := by
  apply Classical.choice
  have ⟨car, ⟨f, ⟨hf, h⟩⟩⟩ := (G.sets n).2 (𝟙 G.carrier) (k + n)
  constructor
  use {
    carrier := car.tree
    sets := fun n ↦ ⟨(bodyFunctor.map f.toHom)⁻¹' (G.sets n).1,
      unravelable_preimage _ _ (G.sets n).2⟩
    unrav := by
      intro m hm; rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact (G.unrav m hm).preimage (LenHom.bodyMap_continuous f.toHom)
      · have hf := f.hpre
        have hfpre : (bodyFunctor.map f.toHom)⁻¹' (G.sets m).1 = car.2.1.payoff := by
          rw [← hf]
          ext x
          simp only [extendToGame, Set.mem_preimage, id_covering_toHom,
            CategoryTheory.Functor.map_id]
          rfl
        change IsOpen ((bodyFunctor.map f.toHom)⁻¹' (G.sets m).1)
        rw [hfpre]
        exact h.isOpen
  }, f.toCovering, hf, fun _ ↦ rfl
variable (G : PartiallyUnravelled 0) (k : ℕ)
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def unravelNth : ∀ n, PartiallyUnravelled n
  | 0 => G
  | n + 1 => ((unravelNth n).continue k).1
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def unravelFunctor : ℕᵒᵖ ⥤ PTrees :=
  natFreeCat.symm ⟨fun n ↦ (unravelNth G k n).carrier,
    fun n ↦ ((unravelNth G k n).continue k).2.1⟩
lemma unravelFunctor_succ n :
  (unravelFunctor G k).map (homOfLE (Nat.le_succ n)).op
    = ((unravelNth G k n).continue k).2.1 := by
  change (natFreeCat (unravelFunctor G k)).2 _ = _
  simp [unravelFunctor]
lemma unravelFunctor_fixing n :
  Covering.Fixing (k + n) ((unravelFunctor G k).map (homOfLE (Nat.le_succ n)).op) := by
  rw [unravelFunctor_succ]
  exact ((unravelNth G k n).continue k).2.2.1
lemma unravelFunctor_preimage m n :
  (Tree.bodyFunctor.map
    ((unravelFunctor G k).map (homOfLE (by simp : 0 ≤ n)).op).toHom)⁻¹' (G.sets m).1
  = ((unravelNth G k n).sets m).1 := by
  induction n with
  | zero =>
    ext x
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, id_covering_toHom]
    change x ∈ (G.sets m).1 ↔ x ∈ (G.sets m).1
    rfl
  | succ n ih =>
    have hcomp : (homOfLE (by simp : 0 ≤ n + 1)).op
      = (homOfLE (Nat.le_succ n)).op ≫ (homOfLE (by simp : 0 ≤ n)).op :=
      by apply Subsingleton.elim
    rw [hcomp, CategoryTheory.Functor.map_comp]
    simp_rw [unravelFunctor_succ]
    rw [comp_covering_toHom, CategoryTheory.Functor.map_comp]
    let f' := bodyFunctor.map ((unravelNth G k n).continue k).2.1.toHom
    let g' := bodyFunctor.map ((unravelFunctor G k).map (homOfLE (by simp : 0 ≤ n)).op).toHom
    change (f' ≫ g')⁻¹' (G.sets m).1 = _
    rw [cat_preimage_comp]
    have hg : (ConcreteCategory.hom g')⁻¹' (G.sets m).1 =
        ((unravelNth G k n).sets m).1 := by
      simpa [g'] using ih
    exact hg ▸ (((unravelNth G k n).continue k).2.2.2 m).symm
/-- Auxiliary declaration for the Borel determinacy formalization. -/
def unravelLim : Limits.Cone (unravelFunctor G k) :=
  limCone (unravelFunctor_fixing G k)
lemma unravelLim_fixing : Covering.Fixing k ((unravelLim G k).π.app ⟨0⟩) :=
  limCone_fixing (unravelFunctor_fixing G k) 0

/-- the σ-algebra of universally unravelable sets -/
@[reducible]
def unravelableAsMeasurable : MeasurableSpace (Tree.body T.1.2) where
  MeasurableSet' := UniversallyUnravelable T
  measurableSet_empty := open_unravelable T ∅ isOpen_empty
  measurableSet_compl := unravelable_complement T
  measurableSet_iUnion := by
    intro W hW T' f k
    let G0: PartiallyUnravelled 0 := {
      carrier := T'
      sets := fun n ↦ ⟨(Tree.bodyFunctor.map f.toHom)⁻¹' (W n), unravelable_preimage _ _ (hW n)⟩
      unrav := by simp
    }
    let F := unravelFunctor G0 k
    let G := (unravelLim G0 k).pt; let π := (unravelLim G0 k).π
    have hO : IsOpen ((Tree.bodyFunctor.map (π.app ⟨0⟩).toHom)⁻¹'
      ((Tree.bodyFunctor.map f.toHom)⁻¹' (⋃i, W i))) := by
      simp_rw [Set.preimage_iUnion]; apply isOpen_iUnion; intro n
      have hnat : π.app ⟨0⟩ = π.app ⟨n + 1⟩ ≫ F.map (homOfLE (by omega)).op := by
        rw [← CategoryTheory.Category.id_comp (π.app ⟨0⟩)]
        exact π.naturality (homOfLE (by omega : 0 ≤ n + 1)).op
      rw [hnat, comp_covering_toHom]
      change IsOpen
        ((ConcreteCategory.hom (bodyFunctor.map
          ((π.app ⟨n + 1⟩).toHom ≫ (F.map (homOfLE (by omega : 0 ≤ n + 1)).op).toHom)))⁻¹'
        ((Tree.bodyFunctor.map f.toHom)⁻¹' W n))
      rw [bodyFunctor.map_comp]
      let a := bodyFunctor.map (π.app ⟨n + 1⟩).toHom
      let b := bodyFunctor.map (F.map (homOfLE (by omega : 0 ≤ n + 1)).op).toHom
      change IsOpen ((ConcreteCategory.hom a)⁻¹'
        ((ConcreteCategory.hom b)⁻¹' ((Tree.bodyFunctor.map f.toHom)⁻¹' W n)))
      have hinner : (ConcreteCategory.hom b)⁻¹' ((Tree.bodyFunctor.map f.toHom)⁻¹' W n) =
          ((unravelNth G0 k (n + 1)).sets n).1 := by
        exact unravelFunctor_preimage G0 k n (n + 1)
      rw [hinner]
      exact ((unravelNth G0 k (n + 1)).unrav n (by omega)).preimage
        (Tree.LenHom.bodyMap_continuous _)
    obtain ⟨G', g, hgT, _⟩ := open_unravelable _ _ hO (𝟙 _) k
    let gc : G'.tree ⟶ G := g.toCovering
    use G', {
      toCovering := gc ≫ π.app ⟨0⟩
      hpre := by
        rw [← g.hpre]
        ext x
        simp only [gc, extendToGame, Set.mem_preimage, comp_covering_toHom,
          CategoryTheory.Functor.map_comp, id_covering_toHom, CategoryTheory.Functor.map_id]
        change (ConcreteCategory.hom (bodyFunctor.map f.toHom))
            ((ConcreteCategory.hom (bodyFunctor.map (π.app ⟨0⟩).toHom))
              ((ConcreteCategory.hom (bodyFunctor.map g.toHom)) x)) ∈ ⋃ i, W i ↔
          (ConcreteCategory.hom (bodyFunctor.map f.toHom))
            ((ConcreteCategory.hom (bodyFunctor.map (π.app ⟨0⟩).toHom))
              ((ConcreteCategory.hom
                (𝟙 (bodyFunctor.obj
                  (((Functor.const ℕᵒᵖ).obj (unravelLim G0 k).pt).obj (Opposite.op 0)).fst)))
                ((ConcreteCategory.hom (bodyFunctor.map g.toHom)) x))) ∈ ⋃ i, W i
        rw [ConcreteCategory.id_apply]
    }, fixing_comp k gc _ hgT <| unravelLim_fixing G0 k

lemma borel_unravelable : borel _ ≤ unravelableAsMeasurable T :=
  MeasurableSpace.generateFrom_le <| open_unravelable T
end BorelDet'

/-- Borel games are determined -/
lemma Games.borel_determinacy (G : Games.{0}) (h : MeasurableSet[borel _] G.2.1.payoff) :
  G.2.1.IsDetermined := by
  let Gid := BorelDet'.extendToGame G.tree
    ((ConcreteCategory.hom (bodyFunctor.map ((𝟙 G.tree : G.tree ⟶ G.tree).toHom)))⁻¹'
      G.2.1.payoff)
  have hgame : Gid.2.1 = G.2.1 := by
    ext1
    · rfl
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y, ?_, rfl⟩
        change y ∈
          (⇑(ConcreteCategory.hom
            (bodyFunctor.map ((𝟙 G.tree : G.tree ⟶ G.tree).toHom)))⁻¹' G.2.1.payoff) at hy
        change y ∈ G.2.1.payoff
        change (ConcreteCategory.hom
          (bodyFunctor.map ((𝟙 G.tree : G.tree ⟶ G.tree).toHom))) y ∈ G.2.1.payoff at hy
        simp only [id_covering_toHom, CategoryTheory.Functor.map_id,
          ConcreteCategory.id_apply] at hy
        exact hy
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y, ?_, rfl⟩
        change y ∈
          (⇑(ConcreteCategory.hom
            (bodyFunctor.map ((𝟙 G.tree : G.tree ⟶ G.tree).toHom)))⁻¹' G.2.1.payoff)
        change (ConcreteCategory.hom
          (bodyFunctor.map ((𝟙 G.tree : G.tree ⟶ G.tree).toHom))) y ∈ G.2.1.payoff
        simp only [id_covering_toHom, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
        exact hy
  rw [← hgame]
  change Gid.2.1.IsDetermined
  simpa [Gid] using (BorelDet'.borel_unravelable G.tree _ h (𝟙 G.tree)).isDetermined
theorem borel_determinacy {A : Type} {G : Game A}
  (hB : MeasurableSet[borel _] G.payoff) (hP : Tree.IsPruned G.tree) : G.IsDetermined := by
  by_cases h : [] ∈ G.tree
  · exact Games.borel_determinacy ⟨A, G, hP, h⟩ hB
  · rw [G.empty_of_tree (by simpa)]
    exact ⟨Player.zero, PreStrategy.existsWinning_empty⟩

end «Section1»
end GaleStewartGame

end

section

/- From BorelGraphMission.KernelRoundDeterminacy. -/

/-! Applying Borel determinacy to the synchronized round games. -/

set_option autoImplicit false

namespace BorelGraphMission.KernelShift

open Set Descriptive Descriptive.Tree GaleStewartGame
open scoped Stream'.Discrete

private def flatten {M : Type} (p : Rounds M) : Stream' M :=
  fun k => if k % 2 = 0 then (p (k / 2)).1 else (p (k / 2)).2

private def roundify {M : Type} (a : Stream' M) : Rounds M :=
  fun k => (a.get (2 * k), a.get (2 * k + 1))

@[simp] private theorem flatten_even {M : Type} (p : Rounds M) (k : ℕ) :
    (flatten p).get (2 * k) = (p k).1 := by
  have h₁ : (2 * k) % 2 = 0 := by omega
  have h₂ : 2 * k / 2 = k := by omega
  simp [flatten, Stream'.get, h₁, h₂]

@[simp] private theorem flatten_odd {M : Type} (p : Rounds M) (k : ℕ) :
    (flatten p).get (2 * k + 1) = (p k).2 := by
  have h₂ : (2 * k + 1) / 2 = k := by omega
  simp [flatten, Stream'.get, h₂]

@[simp] private theorem roundify_flatten {M : Type} (p : Rounds M) :
    roundify (flatten p) = p := by
  funext k
  simp [roundify]

private def history {M : Type} {k : ℕ} (h : Fin k → M × M) : List M :=
  List.ofFn fun j : Fin (2 * k) =>
    let v := h ⟨j.val / 2, by have hj := j.isLt; omega⟩
    if j.val % 2 = 0 then v.1 else v.2

@[simp] private theorem history_length {M : Type} {k : ℕ} (h : Fin k → M × M) :
    (history h).length = 2 * k := List.length_ofFn

private theorem history_take_even {M : Type} (p : Rounds M) (k : ℕ) :
    history (fun j : Fin k => p j.val) = (flatten p).take (2 * k) := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp only [history, List.getElem_ofFn, Stream'.take_get]
    rfl

private theorem history_take_odd {M : Type} (p : Rounds M) (k : ℕ) :
    history (fun j : Fin k => p j.val) ++ [(p k).1] =
      (flatten p).take (2 * k + 1) := by
  rw [history_take_even, Stream'.take_succ', flatten_even]

private def readFirst {M : Type} (s : Strategy (⊤ : tree M) Player.zero) :
    FirstStrategy M :=
  fun _ h => (s ⟨history h, CompleteSublattice.mem_top⟩
    (by simp [IsPosition])).val

private def readSecond {M : Type} (s : Strategy (⊤ : tree M) Player.one) :
    SecondStrategy M :=
  fun _ h a => (s ⟨history h ++ [a], CompleteSublattice.mem_top⟩
    (by simp [IsPosition])).val

private theorem response_eq_of_history_eq {M : Type} {p : Player}
    (s : Strategy (⊤ : tree M) p) {x y : List M} (h : x = y)
    (hx : IsPosition x p) (hy : IsPosition y p) :
    (s ⟨x, CompleteSublattice.mem_top⟩ hx).val =
      (s ⟨y, CompleteSublattice.mem_top⟩ hy).val := by
  subst y
  rfl

private theorem body_of_responses {M : Type} {p : Player} (s : Strategy (⊤ : tree M) p)
    (a : Stream' M) (h : ∀ k : ℕ, ∀ hk : IsPosition (a.take k) p,
      a.get k = (s ⟨a.take k, CompleteSublattice.mem_top⟩ hk).val) :
    a ∈ body s.pre.subtree := by
  apply mem_body_of_take 0
  intro m _
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hsub := ih (Nat.zero_le m)
    rw [Stream'.take_succ']
    by_cases hp : IsPosition (a.take m) p
    · rw [s.pre.subtree_compatible_iff ⟨_, hsub⟩ hp]
      refine ⟨CompleteSublattice.mem_top, ?_⟩
      exact Set.mem_singleton_iff.mpr (Subtype.ext (h m hp))
    · have h' : IsPosition (a.take m) p.swap := by
        cases p <;> simp only [IsPosition, Stream'.length_take, Player.swap_zero,
          Player.swap_one, Player.zero_toNat, Player.one_toNat] at hp ⊢ <;> omega
      exact (s.pre.subtree_fair ⟨_, hsub⟩ h').mpr CompleteSublattice.mem_top

private theorem body_of_first {M : Type} (s : Strategy (⊤ : tree M) Player.zero)
    (a : Rounds M) (h : PlaysFirst (readFirst s) a) :
    flatten a ∈ body s.pre.subtree := by
  apply body_of_responses
  intro k hk
  have hk' : k % 2 = 0 := by simpa [IsPosition] using hk
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
  subst k
  rw [flatten_even, h m]
  exact response_eq_of_history_eq s (history_take_even a m) _ _

private theorem body_of_second {M : Type} (s : Strategy (⊤ : tree M) Player.one)
    (a : Rounds M) (h : PlaysSecond (readSecond s) a) :
    flatten a ∈ body s.pre.subtree := by
  apply body_of_responses
  intro k hk
  have hk' : k % 2 = 1 := by simpa [IsPosition] using hk
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  subst k
  rw [flatten_odd, h m]
  exact response_eq_of_history_eq s (history_take_odd a m) _ _

private theorem continuous_decode_stream {n : ℕ} (i : Fin n) :
    Continuous (fun a : Stream' (Config n) => decode i (roundify a)) := by
  have hcoord (c : Coord n) : @Continuous (Config n) (Fin 3) ⊥ _
      (fun x : Config n => x c) := by
    letI : TopologicalSpace (Config n) := ⊥
    letI : DiscreteTopology (Config n) := ⟨rfl⟩
    exact continuous_of_discreteTopology
  have hmove (k : ℕ) : @Continuous (Stream' (Config n)) (Config n) _ ⊥
      (fun a : Stream' (Config n) => a.get k) := by
    letI : TopologicalSpace (Config n) := ⊥
    exact continuous_apply k
  have hboth (k : ℕ) (c : Coord n) : Continuous (fun a : Stream' (Config n) => a.get k c) := by
    letI : TopologicalSpace (Config n) := ⊥
    exact (hcoord c).comp (hmove k)
  apply continuous_pi_iff.mpr
  intro c
  by_cases h : owner c = i
  · simpa only [decode, roundify, if_pos h] using
      hboth (2 * level c) c
  · simpa only [decode, roundify, if_neg h] using
      hboth (2 * level c + 1) c

/-- Borel determinacy in round format, with payoff on the decoded configuration. -/
theorem borel_round_determinacy {n : ℕ} (i : Fin n) (P : Set (Config n))
    (hP : MeasurableSet P) : FirstWins i P ∨ SecondWins i P := by
  let ofPlay (a : body (⊤ : tree (Config n))) : Config n := decode i (roundify a.val)
  let G : Game (Config n) := ⟨⊤, ofPlay ⁻¹' Pᶜ⟩
  have hB : @MeasurableSet (body G.tree) (borel (body G.tree)) G.payoff := by
    letI : MeasurableSpace (body (⊤ : tree (Config n))) := borel _
    letI : BorelSpace (body (⊤ : tree (Config n))) := ⟨rfl⟩
    have hM : Measurable ofPlay :=
      ((continuous_decode_stream i).comp continuous_subtype_val).measurable
    exact hM hP.compl
  obtain ⟨p, s, hwin⟩ := GaleStewartGame.borel_determinacy (G := G) hB top_isPruned
  cases p with
  | zero =>
    refine Or.inl ⟨readFirst s, fun a h => ?_⟩
    have hOutcome := hwin (body_of_first s a h)
    rcases hOutcome with ⟨b, hb, hba⟩
    change ofPlay b ∉ P at hb
    change b.val = flatten a at hba
    simpa only [ofPlay, hba, roundify_flatten] using hb
  | one =>
    refine Or.inr ⟨readSecond s, fun a h => ?_⟩
    have hOutcome := hwin (body_of_second s a h)
    rcases hOutcome with ⟨b, hb, hba⟩
    have hb' : ofPlay b ∈ P := by simpa [Player.payoff_one, G] using hb
    change b.val = flatten a at hba
    simpa only [ofPlay, hba, roundify_flatten] using hb'

end BorelGraphMission.KernelShift

end


open BorelGraphMission
universe u

theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ (X : Type) (m : MeasurableSpace X),
      letI : MeasurableSpace X := m
      StandardBorelSpace X ∧
      ∃ D : Digraph X, D.IsBorel ∧ D.IsLocallyCountable ∧ D.OutdegreeLE n ∧
        (∀ x : X, Nat.card {y : X // D.Arc x y} = n) ∧ D.FinitelyColorable ∧
        ¬ D.HasBorelPartiteDominatingSet n :=
  KernelShift.sharp_of_borel_round_determinacy n hn KernelShift.borel_round_determinacy

#print axioms solution

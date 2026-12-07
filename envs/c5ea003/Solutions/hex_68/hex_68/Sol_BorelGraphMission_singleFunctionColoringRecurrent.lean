-- Prove2me | solution 1 for BorelGraphMission.singleFunctionColoringRecurrent
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-07T09:29:26.779672+00:00
-- url     : https://prove2.me/submissions/664591e1-20f1-4c03-8785-f5b98d0441f6

import Definitions.hex_df.hex_1e.Def_BorelGraphMissionDomination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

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


open BorelGraphMission
universe u

theorem solution {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] (f : X → X) (hf : Measurable f)
    (hCountable : ∀ y : X, (f ⁻¹' {y}).Countable) :
    let D := mapDigraph (fun _ : Fin 1 => f)
    (D.FinitelyColorable ↔ D.HasColoring 3) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∃ d : ℕ, ∀ x, D.ReachesWithin x A d) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsQuasiKernel A) ∧
    (D.FinitelyColorable ↔ ∃ A : Set X, MeasurableSet A ∧ D.IsIndependent A ∧
      ∀ x, D.Reaches x A) :=
  BorelGraphMission.singleFunctionColoringRecurrent f hf hCountable

#print axioms solution

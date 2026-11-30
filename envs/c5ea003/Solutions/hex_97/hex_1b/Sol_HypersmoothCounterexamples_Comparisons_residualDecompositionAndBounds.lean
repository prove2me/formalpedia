-- Prove2me | solution 1 for HypersmoothCounterexamples.Comparisons.residualDecompositionAndBounds
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-11-27T18:07:57.927295+00:00
-- url     : https://prove2.me/submissions/c40e0b17-8595-4e92-98f4-f215bcb30618

import Definitions.hex_10.hex_77.Def_Hypersmooth20261125
import Definitions.hex_0c.hex_ae.Def_QuadrantBenchmarks20261127
import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
import Definitions.hex_2c.hex_ea.Def_QuadrantShifts20261125
import Definitions.hex_50.hex_05.Def_QuadrantSlides20261127
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.NhdsWithin
import Theorems.hex_c4.hex_3e.Thm_HypersmoothCounterexamples_Comparisons_binaryProductToResidual
import Theorems.hex_bd.hex_eb.Thm_HypersmoothCounterexamples_Comparisons_cantorProductToBinary
import Theorems.hex_09.hex_1b.Thm_HypersmoothCounterexamples_Comparisons_freeReplacement
import Theorems.hex_83.hex_7f.Thm_HypersmoothCounterexamples_Comparisons_hypersmooth_of_planar_observations
import Theorems.hex_e7.hex_e1.Thm_HypersmoothCounterexamples_Comparisons_missingPlaneReduction
import Theorems.hex_89.hex_c9.Thm_HypersmoothCounterexamples_Comparisons_stabilize_displacements

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsBasic
section
                                               
                                 
                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def integralSite {d : ℕ} (a : Quadrant d) : Fin d → ℤ :=
  fun i => (a i : ℤ)

@[simp] theorem integralSite_zero {d : ℕ} : integralSite (0 : Quadrant d) = 0 := rfl

@[simp] theorem integralSite_add {d : ℕ} (a b : Quadrant d) :
    integralSite (a + b) = integralSite a + integralSite b := by
  funext i
  change ((a i + b i : ℕ) : ℤ) = (a i : ℤ) + (b i : ℤ)
  norm_cast

theorem integralSite_injective (d : ℕ) :
    Function.Injective (@integralSite d) := fun a b h => funext fun i =>
  Int.ofNat_inj.mp (congrFun h i)

theorem signedCrop_eq_sub {d : ℕ} (a b : Quadrant d) :
    cropDifference a b = integralSite a - integralSite b := rfl

theorem signedCrop_add {d : ℕ} (a b p q : Quadrant d) :
    cropDifference (a + p) (b + q) = cropDifference a b + cropDifference p q := by
  simp only [signedCrop_eq_sub, integralSite_add]
  abel

@[simp] theorem signedCrop_same {d : ℕ} (a : Quadrant d) :
    cropDifference a a = 0 := sub_self _

theorem signedCrop_swap {d : ℕ} (a b : Quadrant d) :
    cropDifference b a = -cropDifference a b := by
  simp [signedCrop_eq_sub]

theorem signedCrop_eq_zero_iff {d : ℕ} (a b : Quadrant d) :
    cropDifference a b = 0 ↔ a = b := by
  rw [signedCrop_eq_sub, sub_eq_zero, (integralSite_injective d).eq_iff]

theorem signedCrop_eq_iff_add {d : ℕ} (a b p q : Quadrant d) :
    cropDifference a b = cropDifference p q ↔ a + q = p + b := by
  rw [signedCrop_eq_sub, signedCrop_eq_sub, sub_eq_sub_iff_add_eq_add,
    ← integralSite_add, ← integralSite_add, (integralSite_injective d).eq_iff]

theorem quadrantForward_add {d : ℕ} {A : Type u} (p q : Quadrant d) (x : Quadrant d → A) :
    forward p (forward q x) = forward (p + q) x := by
  funext v
  simp only [forward, add_assoc]

@[simp] theorem quadrantForward_zero {d : ℕ} {A : Type u} (x : Quadrant d → A) :
    forward (0 : Quadrant d) x = x := by
  funext v
  simp [forward]

theorem measurable_quadrantForward {d : ℕ} {A : Type u} [MeasurableSpace A] (a : Quadrant d) :
    Measurable (forward (A := A) a) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (v + a)

theorem quadrantFuture_trans {d : ℕ} {A : Type u} {x y z : Quadrant d → A}
    (hxy : CommonFuture x y) (hyz : CommonFuture y z) : CommonFuture x z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨p, q, hpq⟩ := hyz
  refine ⟨p + a, b + q, ?_⟩
  rw [← quadrantForward_add, hab, quadrantForward_add, add_comm p b,
    ← quadrantForward_add, hpq, quadrantForward_add]

theorem quadrantFuture_symm {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    (hxy : CommonFuture x y) : CommonFuture y x := by
  obtain ⟨a, b, hab⟩ := hxy
  exact ⟨b, a, hab.symm⟩

theorem quadrantFuture_shift {d : ℕ} {A : Type u} (x : Quadrant d → A) (a : Quadrant d) :
    CommonFuture x (forward a x) :=
  ⟨a, 0, (quadrantForward_zero _).symm⟩

/-- The subgroup of integral differences between two equal forward crops. -/
def periodGroup {d : ℕ} {A : Type u} (x : Quadrant d → A) : AddSubgroup (Fin d → ℤ) where
  carrier := {h | ∃ a b : Quadrant d, forward a x = forward b x ∧ cropDifference a b = h}
  zero_mem' := ⟨0, 0, rfl, signedCrop_same 0⟩
  add_mem' := by
    rintro h k ⟨a, b, hab, rfl⟩ ⟨p, q, hpq, rfl⟩
    refine ⟨a + p, b + q, ?_, signedCrop_add _ _ _ _⟩
    rw [← quadrantForward_add, hpq, quadrantForward_add, add_comm a q,
      ← quadrantForward_add, hab, quadrantForward_add, add_comm q b]
  neg_mem' := by
    rintro h ⟨a, b, hab, rfl⟩
    exact ⟨b, a, hab.symm, signedCrop_swap _ _⟩

theorem mem_periodGroup {d : ℕ} {A : Type u} {x : Quadrant d → A} {h : Fin d → ℤ} :
    h ∈ periodGroup x ↔
      ∃ a b : Quadrant d, forward a x = forward b x ∧ cropDifference a b = h :=
  Iff.rfl

theorem periodGroup_forward {d : ℕ} {A : Type u} (x : Quadrant d → A) (s : Quadrant d) :
    periodGroup (forward s x) = periodGroup x := by
  ext h
  simp only [mem_periodGroup, quadrantForward_add]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a + s, b + s, hab, by simp [signedCrop_add]⟩
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a, b, ?_, rfl⟩
    simpa only [quadrantForward_add, add_comm s] using congrArg (forward s) hab

theorem periodGroup_eq_of_commonFuture {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    (h : CommonFuture x y) : periodGroup x = periodGroup y := by
  obtain ⟨a, b, hab⟩ := h
  rw [← periodGroup_forward x a, ← periodGroup_forward y b, hab]

theorem periodGroup_eq_bot_iff {d : ℕ} {A : Type u} (x : Quadrant d → A) :
    periodGroup x = ⊥ ↔ HasFreeTranslates x := by
  constructor
  · intro h a b hab
    have ha : cropDifference a b ∈ periodGroup x := ⟨a, b, hab, rfl⟩
    exact (signedCrop_eq_zero_iff a b).mp (by simpa [h] using ha)
  · intro h
    apply le_antisymm _ bot_le
    rintro _ ⟨a, b, hab, rfl⟩
    rw [h hab, signedCrop_same]
    exact AddSubgroup.zero_mem _

theorem periodGroup_eq_iff_stratum {d : ℕ} {A : Type u} (P : AddSubgroup (Fin d → ℤ))
    (x : Quadrant d → A) :
    periodGroup x = P ↔ ∀ h, h ∈ P ↔
      ∃ a b : Quadrant d, forward a x = forward b x ∧ cropDifference a b = h := by
  constructor
  · rintro rfl h
    exact mem_periodGroup
  · intro h
    ext k
    exact (h k).symm

theorem measurableSet_periodGroup_mem {d : ℕ} {A : Type u} [MeasurableSpace A]
    [MeasurableEq A] (h : Fin d → ℤ) :
    MeasurableSet {x : Quadrant d → A | h ∈ periodGroup x} := by
  classical
  rw [show {x : Quadrant d → A | h ∈ periodGroup x} =
      ⋃ a : Quadrant d, ⋃ b : Quadrant d, {x | forward a x = forward b x} ∩
      {x | cropDifference a b = h} by
    ext x
    simp [mem_periodGroup]]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  rw [show {x : Quadrant d → A | forward a x = forward b x} =
      ⋂ v : Quadrant d, {x | x (v + a) = x (v + b)} by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun e v => congrFun e v, fun e => funext e⟩]
  exact MeasurableSet.iInter fun v =>
    measurableSet_eq_fun (measurable_pi_apply (v + a)) (measurable_pi_apply (v + b))

theorem measurableSet_periodGroup_eq {d : ℕ} {A : Type u} [MeasurableSpace A]
    [MeasurableEq A] (P : AddSubgroup (Fin d → ℤ)) :
    MeasurableSet {x : Quadrant d → A | periodGroup x = P} := by
  classical
  rw [show {x : Quadrant d → A | periodGroup x = P} =
      ⋂ h : Fin d → ℤ, {x | h ∈ periodGroup x ↔ h ∈ P} by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun e h => e ▸ Iff.rfl, AddSubgroup.ext⟩]
  apply MeasurableSet.iInter
  intro h
  by_cases hh : h ∈ P
  · simpa only [hh, iff_true] using measurableSet_periodGroup_mem (A := A) h
  · simpa only [hh, iff_false] using (measurableSet_periodGroup_mem (A := A) h).compl

theorem countable_periodSubgroups (d : ℕ) : Countable (AddSubgroup (Fin d → ℤ)) := by
  classical
  let code (s : Finset (Fin d → ℤ)) :=
    (Submodule.span ℤ (s : Set (Fin d → ℤ))).toAddSubgroup
  have hcode : Function.Surjective code := by
    intro P
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian P.toIntSubmodule
    exact ⟨s, congrArg Submodule.toAddSubgroup hs⟩
  exact hcode.countable

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsBasic

-- BEGIN COMPLETE MODULE HypersmoothProof.Foundations
section
                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem Smooth.equivalence {X : Type*} [MeasurableSpace X] {E : X → X → Prop}
    (hE : Smooth E) : Equivalence E := by
  obtain ⟨q, _, hq⟩ := hE
  exact ⟨fun x => (hq x x).mpr rfl, fun h => (hq _ _).mpr ((hq _ _).mp h).symm,
    fun h h' => (hq _ _).mpr (((hq _ _).mp h).trans ((hq _ _).mp h'))⟩

theorem Smooth.pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {D : Y → Y → Prop} (hD : Smooth D) :
    Smooth (fun x y => D (f x) (f y)) := by
  obtain ⟨q, hq, hclass⟩ := hD
  exact ⟨q ∘ f, hq.comp hf, fun x y => hclass (f x) (f y)⟩

theorem hypersmooth_of_borelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : X → X → Prop} {D : Y → Y → Prop} (hED : BorelReducible E D)
    (hD : Hypersmooth D) : Hypersmooth E := by
  obtain ⟨f, hf, hred⟩ := hED
  obtain ⟨F, hF, hmono, hunion⟩ := hD
  exact ⟨fun n x y => F n (f x) (f y), fun n => (hF n).pullback hf,
    fun n x y => hmono n (f x) (f y), fun x y => (hred x y).trans (hunion (f x) (f y))⟩

theorem BorelReducible.trans {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {E : X → X → Prop} {D : Y → Y → Prop} {F : Z → Z → Prop}
    (hED : BorelReducible E D) (hDF : BorelReducible D F) : BorelReducible E F := by
  obtain ⟨f, hf, hred⟩ := hED
  obtain ⟨g, hg, hred'⟩ := hDF
  exact ⟨g ∘ f, hg.comp hf, fun x y => (hred x y).trans (hred' (f x) (f y))⟩

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.Foundations

-- BEGIN COMPLETE MODULE ComparisonProof.Core
section
                                               
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem forward_add_eq {I A : Type*} [AddSemigroup I] (a b : I) (x : I → A) :
    forward a (forward b x) = forward (a + b) x := by
  funext v
  exact congrArg x (add_assoc v a b)

theorem commonFuture_refl {I A : Type*} [AddZeroClass I] (x : I → A) :
    CommonFuture x x :=
  ⟨0, 0, rfl⟩

theorem commonFuture_symm {I A : Type*} [Add I] {x y : I → A}
    (h : CommonFuture x y) : CommonFuture y x := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, hab.symm⟩

theorem commonFuture_trans {I A : Type*} [AddCommSemigroup I] {x y z : I → A}
    (hxy : CommonFuture x y) (hyz : CommonFuture y z) : CommonFuture x z := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨c, d, hcd⟩ := hyz
  refine ⟨c + a, b + d, ?_⟩
  calc
    forward (c + a) x = forward c (forward a x) := (forward_add_eq c a x).symm
    _ = forward c (forward b y) := congrArg (forward c) hab
    _ = forward b (forward c y) := by rw [forward_add_eq, forward_add_eq, add_comm c b]
    _ = forward b (forward d z) := congrArg (forward b) hcd
    _ = forward (b + d) z := forward_add_eq b d z

theorem commonFuture_of_forward {I A : Type*} [AddMonoid I] (a : I) (x : I → A) :
    CommonFuture x (forward a x) := by
  refine ⟨a, 0, ?_⟩
  funext i
  simp [forward]

theorem commonFuture_pad {I A : Type*} [AddCommSemigroup I] {a b : I} {x y : I → A}
    (h : forward a x = forward b y) (v : I) :
    forward (a + v) x = forward (b + v) y := by
  rw [add_comm a v, add_comm b v, ← forward_add_eq, ← forward_add_eq, h]

theorem forward_continuous {I A : Type*} [Add I] [TopologicalSpace A] (a : I) :
    Continuous (forward (A := A) a) :=
  continuous_pi fun v => continuous_apply (v + a)

theorem forward_measurable {I A : Type*} [Add I] [MeasurableSpace A] (a : I) :
    Measurable (forward (A := A) a) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (v + a)

theorem commonFuture_measurableSet {I A : Type*} [Add I] [Countable I]
    [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {p : (I → A) × (I → A) | CommonFuture p.1 p.2} := by
  classical
  let sets (a b : I) : Set ((I → A) × (I → A)) :=
    ⋂ v : I, {p | p.1 (v + a) = p.2 (v + b)}
  have key : {p : (I → A) × (I → A) | CommonFuture p.1 p.2} = ⋃ a, ⋃ b, sets a b := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, sets, Set.mem_iInter]
    exact ⟨fun ⟨a, b, hab⟩ => ⟨a, b, congrFun hab⟩, fun ⟨a, b, hab⟩ => ⟨a, b, funext hab⟩⟩
  rw [key]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iInter fun v =>
      measurableSet_eq_fun ((measurable_pi_apply (v + a)).comp measurable_fst)
        ((measurable_pi_apply (v + b)).comp measurable_snd)

theorem shiftRel_letterMap_iff {d : ℕ} {A B : Type*} {code : A → B}
    (hinj : Function.Injective code) (x y : Quadrant d → A) :
    ShiftRel d B (code ∘ x) (code ∘ y) ↔ ShiftRel d A x y := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, funext fun v => hinj (congrFun h v)⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, funext fun v => congrArg code (congrFun h v)⟩

theorem shiftRel_letterMap_reduces {d : ℕ} {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {code : A → B} (hinj : Function.Injective code) (hm : Measurable code) :
    BorelReducible (ShiftRel d A) (ShiftRel d B) :=
  ⟨fun x => code ∘ x, measurable_pi_lambda _ fun _ => hm.comp (measurable_pi_apply _),
    fun x y => (shiftRel_letterMap_iff hinj x y).symm⟩

theorem borelReducible_product_left {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {E : X → X → Prop} {F : Y → Y → Prop} (G : Z → Z → Prop)
    (h : BorelReducible E F) : BorelReducible (ProdRel E G) (ProdRel F G) := by
  obtain ⟨f, hmf, hred⟩ := h
  exact ⟨fun p => (f p.1, p.2), (hmf.comp measurable_fst).prodMk measurable_snd,
    fun x y => and_congr (hred x.1 y.1) Iff.rfl⟩

theorem borelReducible_to_product_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) (y : Y) (hy : F y y) :
    BorelReducible E (ProdRel E F) := by
  refine ⟨fun x => (x, y), measurable_id.prodMk measurable_const, ?_⟩
  intro a b
  exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩

theorem borelReducible_from_subtype {X : Type*} [MeasurableSpace X] (P : Set X)
    (E : X → X → Prop) :
    BorelReducible (fun x y : P => E x.val y.val) E :=
  ⟨Subtype.val, measurable_subtype_coe, fun _ _ => Iff.rfl⟩

theorem borelReducible_sum_map {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    {E : X → X → Prop} {F : Y → Y → Prop} {E' : X' → X' → Prop} {F' : Y' → Y' → Prop}
    (hE : BorelReducible E E') (hF : BorelReducible F F') :
    BorelReducible (SumRel E F) (SumRel E' F') := by
  obtain ⟨f, hf, hrf⟩ := hE
  obtain ⟨g, hg, hrg⟩ := hF
  refine ⟨Sum.elim (Sum.inl ∘ f) (Sum.inr ∘ g),
    (measurable_inl.comp hf).sumElim (measurable_inr.comp hg), ?_⟩
  intro a b
  cases a <;> cases b
  · exact hrf _ _
  · exact Iff.rfl
  · exact Iff.rfl
  · exact hrg _ _

theorem shiftRel_nat_to_cantor (d : ℕ) : BorelReducible (ShiftRel d ℕ) (ShiftRel d Cantor) := by
  let code (n : ℕ) : Cantor := fun k => decide (k = n)
  have hInj : Function.Injective code := by
    intro n m h
    have h' := congrFun h n
    simp [code] at h'
    exact h'
  exact shiftRel_letterMap_reduces hInj (measurable_of_countable code)

theorem shiftRel_bool_to_nat (d : ℕ) : BorelReducible (ShiftRel d Bool) (ShiftRel d ℕ) := by
  let code : Bool → ℕ := fun x => if x then 1 else 0
  have hInj : Function.Injective code := by
    intro a b
    cases a <;> cases b <;> simp [code]
  exact shiftRel_letterMap_reduces hInj (measurable_of_countable code)

theorem strongResidual_disagreements_of_disagreements
    {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasStrongResidualDisagreements x) : HasResidualDisagreements x := by
  intro normal hn h hh _
  exact hx normal hn h hh

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.Core

-- BEGIN COMPLETE MODULE ComparisonProof.LatticeBasics
section
                           
                                                      
                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def natLattice {d : ℕ} (a : Quadrant d) : Fin d → ℤ :=
  fun i => (a i : ℤ)

def positivePart {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => (h i).toNat

theorem natLattice_add {d : ℕ} (a b : Quadrant d) :
    natLattice (a + b) = natLattice a + natLattice b := by
  funext i
  exact Int.natCast_add (a i) (b i)

theorem natLattice_injective (d : ℕ) : Function.Injective (@natLattice d) := by
  intro a b h
  funext i
  exact Int.ofNat.inj (congrFun h i)

theorem positivePart_sub_negativePart {d : ℕ} (h : Fin d → ℤ) :
    natLattice (positivePart h) - natLattice (positivePart (-h)) = h := by
  funext i
  change ((h i).toNat : ℤ) - ((-h i).toNat : ℤ) = h i
  omega

theorem cropDifference_ne_zero {d : ℕ} {a b : Quadrant d} (hab : a ≠ b) :
    cropDifference a b ≠ 0 := by
  intro he
  apply hab
  funext i
  have hi := congrFun he i
  change (a i : ℤ) - (b i : ℤ) = 0 at hi
  omega

theorem positivePart_cropDifference {d : ℕ} (a b : Quadrant d) :
    (fun i => min (a i) (b i)) + positivePart (cropDifference a b) = a := by
  funext i
  change min (a i) (b i) + ((a i : ℤ) - (b i : ℤ)).toNat = a i
  omega

theorem negativePart_cropDifference {d : ℕ} (a b : Quadrant d) :
    (fun i => min (a i) (b i)) + positivePart (-cropDifference a b) = b := by
  funext i
  change min (a i) (b i) + (-((a i : ℤ) - (b i : ℤ))).toNat = b i
  omega

theorem not_disagrees_past_crops {d : ℕ} {A : Type*} {x : Quadrant d → A}
    {a b u : Quadrant d} (h : forward a x = forward b x) (hu : ∀ i, min (a i) (b i) ≤ u i) :
    ¬ Disagrees x (cropDifference a b) u := by
  let v : Quadrant d := fun i => u i - min (a i) (b i)
  have hbase : v + (fun i => min (a i) (b i)) = u := by
    funext i
    exact Nat.sub_add_cancel (hu i)
  have ha : v + a = u + positivePart (cropDifference a b) := by
    calc
      v + a = v + ((fun i => min (a i) (b i)) + positivePart (cropDifference a b)) :=
        congrArg (v + ·) (positivePart_cropDifference a b).symm
      _ = u + positivePart (cropDifference a b) := by rw [← add_assoc, hbase]
  have hb : v + b = u + positivePart (-cropDifference a b) := by
    calc
      v + b = v + ((fun i => min (a i) (b i)) + positivePart (-cropDifference a b)) :=
        congrArg (v + ·) (negativePart_cropDifference a b).symm
      _ = u + positivePart (-cropDifference a b) := by rw [← add_assoc, hbase]
  exact not_not_intro (by simpa only [forward, ha, hb] using congrFun h v)

theorem free_cofinal_disagreements {d : ℕ} {A : Type*} {x : Quadrant d → A}
    (hx : HasFreeTranslates x) {h : Fin d → ℤ} (hh : h ≠ 0) :
    IsCofinal (Disagrees x h) := by
  classical
  intro n
  by_contra! hnone
  let start : Quadrant d := fun _ => n
  have he : forward (start + positivePart h) x = forward (start + positivePart (-h)) x := by
    funext v
    have hv : ∀ i, n ≤ (v + start) i := fun i => Nat.le_add_left n (v i)
    have eq : x ((v + start) + positivePart h) = x ((v + start) + positivePart (-h)) :=
      not_ne_iff.mp (hnone (v + start) hv)
    simpa only [forward, add_assoc] using eq
  have parts : positivePart h = positivePart (-h) :=
    add_left_cancel (hx he)
  apply hh
  rw [← positivePart_sub_negativePart h, parts, sub_self]

theorem exists_twoSidedNormal {d : ℕ} (hd : 2 ≤ d) :
    ∃ L : Fin d → ℤ, TwoSidedNormal L := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  refine ⟨fun k => if k = i then 1 else if k = j then -1 else 0, ?_, ?_⟩
  · exact ⟨i, by simp⟩
  · exact ⟨j, by simp [hij.symm]⟩

theorem strongResidual_free {d : ℕ} {A : Type*} (hd : 2 ≤ d)
    {x : Quadrant d → A} (hx : HasStrongResidualDisagreements x) :
    HasFreeTranslates x := by
  intro a b he
  by_contra hne
  obtain ⟨L, hL⟩ := exists_twoSidedNormal hd
  obtain ⟨m, hm⟩ := hx L hL _ (cropDifference_ne_zero hne)
  let n := Finset.univ.sup fun i => min (a i) (b i)
  obtain ⟨u, hu, _, hud⟩ := hm n
  have hmin (i : Fin d) : min (a i) (b i) ≤ n :=
    Finset.le_sup (f := fun j => min (a j) (b j)) (Finset.mem_univ i)
  exact not_disagrees_past_crops he (fun i => le_trans (hmin i) (hu i)) hud

theorem strongResidual_to_residual {d : ℕ} (hd : 2 ≤ d) :
    BorelReducible (StrongResidualRel d) (ResidualRel d) := by
  refine ⟨fun x => ⟨x.val, strongResidual_free hd x.property,
    strongResidual_disagreements_of_disagreements x.property⟩, ?_, fun _ _ => Iff.rfl⟩
  exact measurable_subtype_coe.subtype_mk

theorem normalValue_add {d : ℕ} (L a b : Fin d → ℤ) :
    NormalValue L (a + b) = NormalValue L a + NormalValue L b := by
  simp [NormalValue, mul_add, Finset.sum_add_distrib]

theorem normalValue_mul {d : ℕ} (L a : Fin d → ℤ) (k : ℤ) :
    NormalValue L (fun i => k * a i) = k * NormalValue L a := by
  rw [NormalValue, NormalValue, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem twoSidedNormal_positive_ray {d : ℕ} {L : Fin d → ℤ}
    (hL : TwoSidedNormal L) :
    ∃ p : Quadrant d, (∀ i, 0 < p i) ∧ NormalValue L (natLattice p) = 0 := by
  classical
  let pos (i : Fin d) : ℤ := max (L i) 0
  let neg (i : Fin d) : ℤ := max (-L i) 0
  let P := ∑ i, pos i
  let N := ∑ i, neg i
  have hP : 0 < P := by
    obtain ⟨i, hi⟩ := hL.1
    exact lt_of_lt_of_le (lt_of_lt_of_le hi (le_max_left _ _))
      (Finset.single_le_sum (fun j _ => le_max_right (L j) 0) (Finset.mem_univ i))
  have hN : 0 < N := by
    obtain ⟨i, hi⟩ := hL.2
    have hni : 0 < -L i := by omega
    exact lt_of_lt_of_le (lt_of_lt_of_le hni (le_max_left _ _))
      (Finset.single_le_sum (fun j _ => le_max_right (-L j) 0) (Finset.mem_univ i))
  let v : Fin d → ℤ := fun i => if 0 < L i then N else P
  have hv (i : Fin d) : 0 < v i := by
    dsimp [v]
    split <;> assumption
  have hvNat (i : Fin d) : 0 < (v i).toNat := by
    have h := hv i
    omega
  refine ⟨fun i => (v i).toNat, hvNat, ?_⟩
  have cast : natLattice (fun i => (v i).toNat) = v :=
    funext fun i => Int.toNat_of_nonneg (le_of_lt (hv i))
  rw [cast]
  calc
    NormalValue L v = ∑ i, (pos i * N - neg i * P) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : 0 < L i
      · have h' : -L i ≤ 0 := by omega
        simp [v, h, pos, neg, max_eq_left (le_of_lt h), max_eq_right h']
      · have h0 : L i ≤ 0 := by omega
        have h' : 0 ≤ -L i := by omega
        simp [v, h, pos, neg, max_eq_right h0, max_eq_left h']
    _ = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      change P * N - N * P = 0
      ring

theorem cofinal_finite_disjunction {d : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → Quadrant d → Prop} (h : IsCofinal fun u => ∃ i, P i u) :
    ∃ i, IsCofinal (P i) := by
  classical
  by_contra hn
  have bounds (i : ι) : ∃ b : ℕ, ∀ u : Quadrant d, (∀ j, b ≤ u j) → ¬ P i u := by
    have hi : ¬ IsCofinal (P i) := fun hp => hn ⟨i, hp⟩
    unfold IsCofinal at hi
    push_neg at hi
    exact hi
  choose b hb using bounds
  obtain ⟨u, hu, i, hui⟩ := h (Finset.univ.sup b)
  exact hb i u (fun j => le_trans (Finset.le_sup (Finset.mem_univ i)) (hu j)) hui

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.LatticeBasics

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMarks
section
                                   
                                    

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

def periodPositivePart {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => (h i).toNat

def periodNegativePart {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => (-h i).toNat

theorem signedCrop_positive_negative {d : ℕ} (h : Fin d → ℤ) :
    cropDifference (periodPositivePart h) (periodNegativePart h) = h := by
  funext i
  simp only [cropDifference, periodPositivePart, periodNegativePart]
  omega

theorem exists_diagonal_bound {d : ℕ} (a : Quadrant d) : ∃ n : ℕ, ∀ i, a i ≤ n :=
  ⟨Finset.univ.sup a, fun i => Finset.le_sup (Finset.mem_univ i)⟩

theorem isCofinal_add_iff {d : ℕ} (a : Quadrant d) (P : Quadrant d → Prop) :
    (IsCofinal fun v => P (a + v)) ↔ IsCofinal P := by
  constructor
  · intro h n
    obtain ⟨v, hv, hp⟩ := h n
    exact ⟨a + v, fun i => Nat.le_trans (hv i) (Nat.le_add_left _ _), hp⟩
  · intro h n
    obtain ⟨k, hk⟩ := exists_diagonal_bound a
    obtain ⟨u, hu, hp⟩ := h (n + k)
    have hs : a + (u - a) = u := by
      funext i
      change a i + (u i - a i) = u i
      exact Nat.add_sub_of_le (by have := hu i; have := hk i; omega)
    refine ⟨u - a, fun i => ?_, ?_⟩
    · change n ≤ u i - a i
      have := hu i
      have := hk i
      omega
    · change P (a + (u - a))
      rw [hs]
      exact hp

theorem disagrees_forward_iff {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (h : Fin d → ℤ) (u a : Quadrant d) :
    Disagrees (forward a x) h u ↔ Disagrees x h (a + u) := by
  change (x ((u + periodPositivePart h) + a) ≠ x ((u + periodNegativePart h) + a)) ↔
    (x ((a + u) + periodPositivePart h) ≠ x ((a + u) + periodNegativePart h))
  rw [show (u + periodPositivePart h) + a = a + u + periodPositivePart h by abel,
    show (u + periodNegativePart h) + a = a + u + periodNegativePart h by abel]

theorem isCofinal_disagrees_of_free {d : ℕ} {A : Type u} {x : Quadrant d → A}
    (hx : HasFreeTranslates x) {h : Fin d → ℤ} (hn : h ≠ 0) :
    IsCofinal (Disagrees x h) := by
  classical
  intro n
  by_contra! hc
  let b : Quadrant d := fun _ => n
  have he : forward (periodPositivePart h + b) x = forward (periodNegativePart h + b) x := by
    funext v
    have hnv : ∀ i, n ≤ (v + b) i := fun i => Nat.le_add_left _ _
    have hnod := hc (v + b) hnv
    simp only [Disagrees, not_ne_iff] at hnod
    have he' : x ((v + b) + periodPositivePart h) = x ((v + b) + periodNegativePart h) := hnod
    change x (v + (periodPositivePart h + b)) = x (v + (periodNegativePart h + b))
    rw [show v + (periodPositivePart h + b) = (v + b) + periodPositivePart h by abel,
      show v + (periodNegativePart h + b) = (v + b) + periodNegativePart h by abel]
    exact he'
  have hz : periodPositivePart h = periodNegativePart h := add_right_cancel (hx he)
  apply hn
  rw [← signedCrop_positive_negative h, hz, signedCrop_same]

theorem hasCofinalLevelDisagreements_forward_iff {d : ℕ} {A : Type u}
    (x : Quadrant d → A) (L h : Fin d → ℤ) (a : Quadrant d) :
    HasCofinalLevelDisagreements (forward a x) L h ↔ HasCofinalLevelDisagreements x L h := by
  let c := NormalValue L (integralSite a)
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨c + m, (isCofinal_add_iff a _).mp ?_⟩
    unfold IsCofinal at hm ⊢
    intro n
    obtain ⟨v, hv, hval, hd⟩ := hm n
    exact ⟨v, hv, by
      change NormalValue L (integralSite (a + v)) = c + m
      change NormalValue L (integralSite v) = m at hval
      rw [integralSite_add, normalValue_add, hval],
      (disagrees_forward_iff x h v a).mp hd⟩
  · rintro ⟨m, hm⟩
    refine ⟨m - c, ?_⟩
    have hc := (isCofinal_add_iff a _).mpr hm
    intro n
    obtain ⟨v, hv, hval, hd⟩ := hc n
    refine ⟨v, hv, ?_, (disagrees_forward_iff x h v a).mpr hd⟩
    change NormalValue L (integralSite (a + v)) = m at hval
    rw [integralSite_add, normalValue_add] at hval
    change NormalValue L (integralSite v) = m - c
    change c + NormalValue L (integralSite v) = m at hval
    omega

theorem hasCofinalLevelDisagreements_commonFuture_iff {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    (L h : Fin d → ℤ) (hxy : CommonFuture x y) :
    HasCofinalLevelDisagreements x L h ↔ HasCofinalLevelDisagreements y L h := by
  obtain ⟨a, b, he⟩ := hxy
  rw [← hasCofinalLevelDisagreements_forward_iff x L h a,
    ← hasCofinalLevelDisagreements_forward_iff y L h b, he]

theorem measurableSet_disagrees {d : ℕ} {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (h : Fin d → ℤ) (u : Quadrant d) :
    MeasurableSet {x : Quadrant d → A | Disagrees x h u} :=
  (measurableSet_eq_fun (measurable_pi_apply (u + periodPositivePart h))
    (measurable_pi_apply (u + periodNegativePart h))).compl

theorem measurableSet_isCofinal {d : ℕ} {X : Type u} [MeasurableSpace X]
    {P : X → Quadrant d → Prop} (hP : ∀ u, MeasurableSet {x : X | P x u}) :
    MeasurableSet {x : X | IsCofinal (P x)} := by
  rw [show {x : X | IsCofinal (P x)} =
      ⋂ n : ℕ, ⋃ u : Quadrant d, {x : X | ∀ i, n ≤ u i} ∩ {x : X | P x u} by
    ext x
    simp [IsCofinal]]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u =>
    (MeasurableSet.const _).inter (hP u)

theorem measurableSet_hasCofinalLevelDisagreements {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (L h : Fin d → ℤ) :
    MeasurableSet {x : Quadrant d → A | HasCofinalLevelDisagreements x L h} := by
  rw [show {x : Quadrant d → A | HasCofinalLevelDisagreements x L h} =
      ⋃ m : ℤ, {x | IsCofinal fun u => NormalValue L (integralSite u) = m ∧ Disagrees x h u} by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    rfl]
  exact MeasurableSet.iUnion fun _ => measurableSet_isCofinal fun u =>
    (MeasurableSet.const _).inter (measurableSet_disagrees h u)

/-- The quadrant action restricted to the free arrays. Use as a local instance. -/
@[reducible] def periodFreeArrayAction (d : ℕ) (A : Type u) :
    AddAction (Quadrant d) (FreeArray d A) where
  vadd a x :=
    ⟨forward a x.val, (periodGroup_eq_bot_iff _).mp
      ((periodGroup_forward x.val a).trans ((periodGroup_eq_bot_iff _).mpr x.property))⟩
  zero_vadd x := Subtype.ext (quadrantForward_zero x.val)
  add_vadd a b x := Subtype.ext (quadrantForward_add a b x.val).symm

theorem periodFreeArrayAction_measurable {d : ℕ} {A : Type u} [MeasurableSpace A]
    (a : Quadrant d) :
    @Measurable (FreeArray d A) (FreeArray d A) _ _
      (fun x => @VAdd.vadd (Quadrant d) (FreeArray d A) (periodFreeArrayAction d A).toVAdd a x) :=
  ((measurable_quadrantForward a).comp measurable_subtype_coe).subtype_mk

theorem periodFreeArrayAction_free {d : ℕ} {A : Type u} (x : FreeArray d A) :
    Function.Injective
      (fun a : Quadrant d => @VAdd.vadd (Quadrant d) (FreeArray d A)
        (periodFreeArrayAction d A).toVAdd a x) :=
  fun _ _ h => x.property (congrArg Subtype.val h)

theorem measurableSet_hasFreeTranslates {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : Quadrant d → A | HasFreeTranslates x} := by
  simpa only [periodGroup_eq_bot_iff] using
    measurableSet_periodGroup_eq (A := A) (⊥ : AddSubgroup (Fin d → ℤ))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMarks

-- BEGIN COMPLETE MODULE ComparisonProof.FreshTable
section
                            
                                      
                                    
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private structure Prescription (K A : Type*) where
  used : Finset K
  value : K → A

private noncomputable def prescribe {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) : Prescription K A := by
  classical
  exact {
    used := old.used ∪ Finset.univ.image sites
    value := fun x => if h : ∃ i, sites i = x then labels (Classical.choose h) else old.value x
  }

private theorem prescribe_preserves {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) (hfresh : ∀ i, sites i ∉ old.used) :
    ∀ x ∈ old.used, x ∈ (prescribe old sites labels).used ∧
      (prescribe old sites labels).value x = old.value x := by
  classical
  intro x hx
  have h : ¬ ∃ i, sites i = x := by
    rintro ⟨i, rfl⟩
    exact hfresh i hx
  exact ⟨by simp [prescribe, hx], by simp [prescribe, h]⟩

private theorem prescribe_contains {K A : Type*} {r : ℕ} (old : Prescription K A)
    (sites : Fin r → K) (labels : Fin r → A) (hinj : Function.Injective sites) (i : Fin r) :
    sites i ∈ (prescribe old sites labels).used ∧
      (prescribe old sites labels).value (sites i) = labels i := by
  classical
  have ex : ∃ j, sites j = sites i := ⟨i, rfl⟩
  have choose_eq : Classical.choose ex = i := hinj (Classical.choose_spec ex)
  exact ⟨by simp [prescribe], by simp [prescribe, ex, choose_eq]⟩

private theorem exists_fresh_index {K : Type*} {r : ℕ} (sites : ℕ → Fin r → K)
    (his : ∀ i, Function.Injective (fun n => sites n i))
    (used : Finset K) (bound : ℕ) :
    ∃ n ≥ bound, ∀ i, sites n i ∉ used := by
  classical
  let bad : Set ℕ := ⋃ i : Fin r, (fun n => sites n i) ⁻¹' (used : Set K)
  have hf : bad.Finite := by
    exact Set.finite_iUnion (fun i => used.finite_toSet.preimage (his i).injOn)
  let N := max bound (hf.toFinset.sup id + 1)
  refine ⟨N, le_max_left _ _, ?_⟩
  intro i hi
  have hN : N ∈ bad := Set.mem_iUnion.mpr ⟨i, hi⟩
  have hsup : N ≤ hf.toFinset.sup id := Finset.le_sup (f := id) (hf.mem_toFinset.mpr hN)
  have hn : hf.toFinset.sup id + 1 ≤ N := le_max_right _ _
  omega

set_option maxHeartbeats 600000 in
/-- Realize countably many requirements arbitrarily far along their rays.
Each request prescribes finitely many labels at distinct sites, with every
one of those sites visiting each fixed location at most once along the ray. -/
theorem exists_table_of_fresh_requests {K D A : Type*} [Countable D] [Nonempty A]
    {r : ℕ} (sites : D → ℕ → Fin r → K) (labels : D → Fin r → A)
    (distinct : ∀ d n, Function.Injective (sites d n))
    (injRay : ∀ d i, Function.Injective (fun n => sites d n i)) :
    ∃ read : K → A, ∀ d b, ∃ n ≥ b, ∀ i, read (sites d n i) = labels d i := by
  classical
  letI : Encodable D := Encodable.ofCountable D
  let dflt : A := Classical.choice (inferInstance : Nonempty A)
  let request : ℕ → Option (D × ℕ) := Encodable.decode
  let pick (state : Prescription K A) (q : D × ℕ) :=
    Classical.choose (exists_fresh_index (sites q.1) (injRay q.1) state.used q.2)
  have pick_ok (state : Prescription K A) (q : D × ℕ) :
      q.2 ≤ pick state q ∧ ∀ i, sites q.1 (pick state q) i ∉ state.used :=
    Classical.choose_spec (exists_fresh_index (sites q.1) (injRay q.1) state.used q.2)
  let advance (k : ℕ) (state : Prescription K A) : Prescription K A :=
    match request k with
    | none => state
    | some q => prescribe state (sites q.1 (pick state q)) (labels q.1)
  let stage : ℕ → Prescription K A := Nat.rec ⟨∅, fun _ => dflt⟩ advance
  have extend (k : ℕ) {x : K} (hx : x ∈ (stage k).used) :
      x ∈ (stage (k + 1)).used ∧ (stage (k + 1)).value x = (stage k).value x := by
    change x ∈ (advance k (stage k)).used ∧
      (advance k (stage k)).value x = (stage k).value x
    cases h : request k with
    | none => simp [advance, h, hx]
    | some q =>
      simpa [advance, h] using
        prescribe_preserves (stage k) (sites q.1 (pick (stage k) q)) (labels q.1)
          (pick_ok (stage k) q).2 x hx
  have stable {k l : ℕ} (hkl : k ≤ l) {x : K} (hx : x ∈ (stage k).used) :
      x ∈ (stage l).used ∧ (stage l).value x = (stage k).value x := by
    induction hkl with
    | refl => exact ⟨hx, rfl⟩
    | @step n hkn ih =>
      obtain ⟨hn, eq⟩ := ih
      obtain ⟨hn', eq'⟩ := extend n hn
      exact ⟨hn', eq'.trans eq⟩
  let read (x : K) : A :=
    if h : ∃ k, x ∈ (stage k).used then (stage (Classical.choose h)).value x else dflt
  have read_eq {k : ℕ} {x : K} (hx : x ∈ (stage k).used) :
      read x = (stage k).value x := by
    have hsome : ∃ i, x ∈ (stage i).used := ⟨k, hx⟩
    change (if h : ∃ i, x ∈ (stage i).used then (stage (Classical.choose h)).value x
      else dflt) = (stage k).value x
    rw [dif_pos hsome]
    let i := Classical.choose hsome
    have hi : x ∈ (stage i).used := Classical.choose_spec hsome
    exact (le_total k i).elim (fun h => (stable h hx).2) (fun h => (stable h hi).2.symm)
  refine ⟨read, ?_⟩
  intro d b
  let q : D × ℕ := (d, b)
  let k := Encodable.encode q
  have hk : request k = some q := Encodable.encodek q
  refine ⟨pick (stage k) q, (pick_ok (stage k) q).1, ?_⟩
  intro i
  obtain ⟨hi, hs⟩ := prescribe_contains (stage k)
    (sites d (pick (stage k) q)) (labels d) (distinct d _) i
  have hstage : stage (k + 1) =
      prescribe (stage k) (sites d (pick (stage k) q)) (labels d) := by
    change advance k (stage k) = _
    simp only [advance, hk]
    rfl
  have hmem : sites d (pick (stage k) q) i ∈ (stage (k + 1)).used := by
    rw [hstage]
    exact hi
  exact (read_eq (k := k + 1) hmem).trans (by rw [hstage]; exact hs)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.FreshTable

-- BEGIN COMPLETE MODULE ComparisonProof.MarkerPack
section
                           
                             

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def markerHalf (m : ℕ) : ℕ := 2 * m + 1

def markerPeriod (m : ℕ) : ℕ := 2 * markerHalf m

def markerPayload {m : ℕ} (j : Fin m) : ℕ := markerHalf m + 1 + 2 * j.val

theorem markerPeriod_pos (m : ℕ) : 0 < markerPeriod m := by
  simp [markerPeriod, markerHalf]

theorem markerPayload_lt {m : ℕ} (j : Fin m) : markerPayload j < markerPeriod m := by
  have := j.isLt
  unfold markerPayload markerPeriod markerHalf
  omega

theorem markerPayload_injective (m : ℕ) : Function.Injective (@markerPayload m) := by
  intro i j h
  apply Fin.ext
  unfold markerPayload at h
  omega

/-- A run of ones, one mandatory zero, then isolated payload bits. -/
noncomputable def markerWord {m : ℕ} (word : Fin m → Bool) (r : ℕ) : Bool :=
  if r < markerHalf m then true
  else if h : ∃ j, r = markerPayload j then word (Classical.choose h)
  else false

theorem markerWord_ones {m : ℕ} (word : Fin m → Bool) {r : ℕ} (hr : r < markerHalf m) :
    markerWord word r = true := by
  simp [markerWord, hr]

theorem markerWord_separator {m : ℕ} (word : Fin m → Bool) :
    markerWord word (markerHalf m) = false := by
  have h : ¬ ∃ j : Fin m, markerHalf m = markerPayload j := by
    rintro ⟨j, hj⟩
    unfold markerPayload at hj
    omega
  simp [markerWord, h]

theorem markerWord_payload {m : ℕ} (word : Fin m → Bool) (j : Fin m) :
    markerWord word (markerPayload j) = word j := by
  have hnot : ¬ markerPayload j < markerHalf m := by
    unfold markerPayload
    omega
  have h : ∃ i : Fin m, markerPayload j = markerPayload i := ⟨j, rfl⟩
  rw [markerWord, if_neg hnot, dif_pos h]
  rw [← markerPayload_injective m (Classical.choose_spec h)]

theorem exists_phase_shift {P : ℕ} (hP : 0 < P) (a r : ℕ) (hr : r < P) :
    ∃ t : ℕ, t < P ∧ (t + a) % P = r := by
  let ar := a % P
  have ha : ar < P := Nat.mod_lt _ hP
  by_cases h : ar ≤ r
  · refine ⟨r - ar, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show r - ar < P by omega)]
    change (r - ar + ar) % P = r
    rw [Nat.sub_add_cancel h, Nat.mod_eq_of_lt hr]
  · refine ⟨P + r - ar, by omega, ?_⟩
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show P + r - ar < P by omega)]
    change (P + r - ar + ar) % P = r
    have he : P + r - ar + ar = P + r := by omega
    rw [he, Nat.add_mod, Nat.mod_self, Nat.mod_eq_of_lt hr, zero_add, Nat.mod_eq_of_lt hr]

private theorem marker_phase_separation_ordered (m a b : ℕ)
    (hab : a % markerPeriod m < b % markerPeriod m) :
    ∃ t : ℕ, t < markerPeriod m ∧
      (((t + a) % markerPeriod m < markerHalf m ∧
        (t + b) % markerPeriod m = markerHalf m) ∨
       (((t + a) % markerPeriod m = markerHalf m) ∧
        (t + b) % markerPeriod m < markerHalf m)) := by
  let P := markerPeriod m
  let L := markerHalf m
  let δ := b % P - a % P
  have hP : 0 < P := markerPeriod_pos m
  have eP : P = 2 * L := rfl
  have ha := Nat.mod_lt a hP
  have hb := Nat.mod_lt b hP
  have hδ : 0 < δ := Nat.sub_pos_of_lt hab
  have hδP : δ < P := lt_of_le_of_lt (Nat.sub_le ..) hb
  have eδ : a % P + δ = b % P := by
    dsimp [δ]
    omega
  have mod_translate (t : ℕ) : (t + b) % P = ((t + a) % P + δ) % P := by
    calc
      (t + b) % P = (t + b % P) % P := (Nat.add_mod_mod t b P).symm
      _ = (t + (a % P + δ)) % P := by rw [eδ]
      _ = (t + a + δ) % P := by rw [← add_assoc, Nat.add_mod_eq_add_mod_right δ (Nat.add_mod_mod t a P)]
      _ = ((t + a) % P + δ) % P := (Nat.mod_add_mod (t + a) P δ).symm
  by_cases hle : δ ≤ L
  · obtain ⟨t, ht, hta⟩ := exists_phase_shift hP a (L - δ) (by omega)
    refine ⟨t, ht, Or.inl ⟨by change (t + a) % P < L; rw [hta]; omega, ?_⟩⟩
    change (t + b) % P = L
    rw [mod_translate, hta, Nat.sub_add_cancel hle, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨t, ht, hta⟩ := exists_phase_shift hP a L (by omega)
    refine ⟨t, ht, Or.inr ⟨hta, ?_⟩⟩
    change (t + b) % P < L
    rw [mod_translate, hta, Nat.add_mod_eq_ite]
    rw [Nat.mod_eq_of_lt (show L < P by omega), Nat.mod_eq_of_lt hδP]
    rw [if_pos (show P ≤ L + δ by omega)]
    omega

/-- Different phases force opposite bits at some common offset. -/
theorem marker_phase_separation (m a b : ℕ) (hab : a % markerPeriod m ≠ b % markerPeriod m) :
    ∃ t : ℕ, t < markerPeriod m ∧
      (((t + a) % markerPeriod m < markerHalf m ∧
        (t + b) % markerPeriod m = markerHalf m) ∨
       (((t + a) % markerPeriod m = markerHalf m) ∧
        (t + b) % markerPeriod m < markerHalf m)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact marker_phase_separation_ordered m a b h
  · obtain ⟨t, ht, hh⟩ := marker_phase_separation_ordered m b a h
    exact ⟨t, ht, hh.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩

def blockSite {d : ℕ} (axis : Fin d) (period : ℕ) (u : Quadrant d) (r : ℕ) : Quadrant d :=
  fun i => if i = axis then period * u i + r else u i

def blockBase {d : ℕ} (axis : Fin d) (period : ℕ) (a : Quadrant d) : Quadrant d :=
  fun i => if i = axis then a i / period else a i

theorem blockSite_axis {d : ℕ} (axis : Fin d) (P : ℕ) (u : Quadrant d) (r : ℕ) :
    blockSite axis P u r axis = P * u axis + r := by simp [blockSite]

theorem blockSite_other {d : ℕ} {axis i : Fin d} (hi : i ≠ axis) (P : ℕ) (u : Quadrant d) (r : ℕ) :
    blockSite axis P u r i = u i := by simp [blockSite, hi]

theorem blockSite_add {d : ℕ} (axis : Fin d) (P : ℕ) (u v : Quadrant d) (r s : ℕ) :
    blockSite axis P u r + blockSite axis P v s = blockSite axis P (u + v) (r + s) := by
  funext i
  change blockSite axis P u r i + blockSite axis P v s i = blockSite axis P (u + v) (r + s) i
  by_cases hi : i = axis
  · subst i
    simp only [blockSite_axis, Pi.add_apply, Nat.mul_add]
    omega
  · simp [blockSite, hi]

theorem blockBase_site {d : ℕ} (axis : Fin d) {P : ℕ} (hP : 0 < P)
    (u : Quadrant d) {r : ℕ} (hr : r < P) :
    blockBase axis P (blockSite axis P u r) = u := by
  funext i
  by_cases hi : i = axis
  · subst i
    simp [blockBase, blockSite_axis, Nat.mul_add_div hP, Nat.div_eq_of_lt hr]
  · simp [blockBase, blockSite, hi]

theorem blockSite_decompose {d : ℕ} (axis : Fin d) (P : ℕ) (u : Quadrant d) :
    blockSite axis P (blockBase axis P u) (u axis % P) = u := by
  funext i
  by_cases hi : i = axis
  · subst i
    simpa [blockSite_axis, blockBase, add_comm] using Nat.mod_add_div (u axis) P
  · simp [blockSite, blockBase, hi]

/-- Scale along one axis and pack a finite alphabet into binary markers. -/
noncomputable def markerPack {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A) (u : Quadrant d) : Bool :=
  markerWord (code (x (blockBase axis (markerPeriod m) u))) (u axis % markerPeriod m)

theorem markerPack_site {d m : ℕ} {A : Type*} (axis : Fin d)
    (code : A → Fin m → Bool) (x : Quadrant d → A) (u : Quadrant d)
    {r : ℕ} (hr : r < markerPeriod m) :
    markerPack axis code x (blockSite axis (markerPeriod m) u r) = markerWord (code (x u)) r := by
  simp only [markerPack, blockSite_axis, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    blockBase_site axis (markerPeriod_pos m) u hr]

theorem markerPack_continuous {d m : ℕ} {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (axis : Fin d) (code : A → Fin m → Bool) : Continuous (markerPack axis code) :=
  continuous_pi fun u => (continuous_of_discreteTopology
    (f := fun a : A => markerWord (code a) (u axis % markerPeriod m))).comp (continuous_apply _)

theorem markerPack_measurable {d m : ℕ} {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (axis : Fin d) (code : A → Fin m → Bool) :
    Measurable (markerPack axis code) :=
  measurable_pi_lambda _ fun u => (measurable_of_countable
    (fun a : A => markerWord (code a) (u axis % markerPeriod m))).comp (measurable_pi_apply _)

theorem markerPack_injective {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) :
    Function.Injective (markerPack axis code) := by
  intro x y h
  funext u
  apply hcode
  funext j
  have h' := congrFun h (blockSite axis (markerPeriod m) u (markerPayload j))
  simpa only [markerPack_site _ _ _ _ (markerPayload_lt j), markerWord_payload] using h'

theorem markerPack_forward {d m : ℕ} {A : Type*} (axis : Fin d) (code : A → Fin m → Bool)
    (x : Quadrant d → A) (a : Quadrant d) :
    forward (blockSite axis (markerPeriod m) a 0) (markerPack axis code x) =
      markerPack axis code (forward a x) := by
  funext u
  let P := markerPeriod m
  have hr := Nat.mod_lt (u axis) (markerPeriod_pos m)
  let b := blockBase axis P u
  let r := u axis % P
  have h : blockSite axis P b r = u := blockSite_decompose axis P u
  calc
    forward (blockSite axis P a 0) (markerPack axis code x) u =
      markerPack axis code x (blockSite axis P (b + a) r) := by
        change markerPack axis code x (u + blockSite axis P a 0) = _
        rw [← h, blockSite_add, add_zero]
    _ = markerWord (code (x (b + a))) r := markerPack_site axis code x (b + a) hr
    _ = markerPack axis code (forward a x) u := by
      exact (markerPack_site axis code (forward a x) b hr).symm.trans (congrArg _ h)

theorem markerPack_equal_phase {d m : ℕ} {A : Type*} (axis : Fin d) (code : A → Fin m → Bool)
    {x y : Quadrant d → A} {a b : Quadrant d}
    (h : forward a (markerPack axis code x) = forward b (markerPack axis code y)) :
    a axis % markerPeriod m = b axis % markerPeriod m := by
  classical
  by_contra hne
  obtain ⟨t, _, hphase⟩ := marker_phase_separation m (a axis) (b axis) hne
  let v : Quadrant d := fun i => if i = axis then t else 0
  have he := congrFun h v
  change markerPack axis code x (v + a) = markerPack axis code y (v + b) at he
  have ha : (v + a) axis = t + a axis := by simp [v]
  have hb : (v + b) axis = t + b axis := by simp [v]
  unfold markerPack at he
  rw [ha, hb] at he
  rcases hphase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [markerWord_ones _ h1, h2, markerWord_separator] at he
    contradiction
  · rw [h1, markerWord_separator, markerWord_ones _ h2] at he
    contradiction

theorem markerPack_commonFuture_iff {d m : ℕ} {A : Type*} (axis : Fin d)
    {code : A → Fin m → Bool} (hcode : Function.Injective code) (x y : Quadrant d → A) :
    CommonFuture (markerPack axis code x) (markerPack axis code y) ↔ CommonFuture x y := by
  classical
  constructor
  · rintro ⟨a, b, h⟩
    have same := markerPack_equal_phase axis code h
    let P := markerPeriod m
    obtain ⟨t, _, ht⟩ := exists_phase_shift (markerPeriod_pos m) (a axis) 0 (markerPeriod_pos m)
    let v : Quadrant d := fun i => if i = axis then t else 0
    have av : (a + v) axis % P = 0 := by simpa [v, add_comm] using ht
    have bv : (b + v) axis % P = 0 := by
      exact (Nat.add_mod_eq_add_mod_right (v axis) same.symm).trans av
    have hp := commonFuture_pad h v
    have ea := blockSite_decompose axis P (a + v)
    have eb := blockSite_decompose axis P (b + v)
    rw [av] at ea
    rw [bv] at eb
    rw [← ea, ← eb, markerPack_forward, markerPack_forward] at hp
    exact ⟨blockBase axis P (a + v), blockBase axis P (b + v), markerPack_injective axis hcode hp⟩
  · rintro ⟨a, b, h⟩
    exact ⟨blockSite axis (markerPeriod m) a 0, blockSite axis (markerPeriod m) b 0,
      by rw [markerPack_forward, markerPack_forward, h]⟩

theorem markerPack_reduces {d m : ℕ} {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] (axis : Fin d) {code : A → Fin m → Bool}
    (hcode : Function.Injective code) :
    BorelReducible (ShiftRel d A) (ShiftRel d Bool) :=
  ⟨markerPack axis code, markerPack_measurable axis code,
    fun x y => (markerPack_commonFuture_iff axis hcode x y).symm⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.MarkerPack

-- BEGIN COMPLETE MODULE ComparisonProof.TwoTracks
section
                                 
                                 
                               
                              

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- A binary word that separates any two shifted tracks arbitrarily far along every
positive arithmetic progression. -/
def SeparatingWord (word : ℕ → Bool) : Prop :=
  ∀ a b step : ℕ, a ≠ b → 0 < step → ∀ lower : ℕ,
    ∃ n ≥ lower, word (a + n * step) ≠ word (b + n * step)

private structure WordRequest where
  a : ℕ
  b : ℕ
  step : ℕ
  different : a ≠ b
  positive : 0 < step

private instance : Countable WordRequest := by
  let f (q : WordRequest) := (q.a, q.b, q.step)
  apply Function.Injective.countable (f := f)
  intro x y h
  cases x
  cases y
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  subst_vars
  rfl

theorem exists_separatingWord : ∃ word : ℕ → Bool, SeparatingWord word := by
  let indices (q : WordRequest) (n : ℕ) (i : Fin 2) :=
    (if i = 0 then q.a else q.b) + n * q.step
  let labels (_ : WordRequest) (i : Fin 2) : Bool := decide (i = 0)
  have hslots (q : WordRequest) (n : ℕ) : Function.Injective (indices q n) := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · simp [indices] at h
      exact (q.different h).elim
    · simp [indices] at h
      exact (q.different h.symm).elim
    · rfl
  have hray (q : WordRequest) (i : Fin 2) : Function.Injective (fun n => indices q n i) := by
    intro n m h
    change (if i = 0 then q.a else q.b) + n * q.step =
      (if i = 0 then q.a else q.b) + m * q.step at h
    exact (Nat.mul_right_cancel q.positive (Nat.add_left_cancel h))
  obtain ⟨word, hword⟩ := exists_table_of_fresh_requests indices labels hslots hray
  refine ⟨word, ?_⟩
  intro a b step hab hs lower
  let q : WordRequest := ⟨a, b, step, hab, hs⟩
  obtain ⟨n, hn, h⟩ := hword q lower
  refine ⟨n, hn, ?_⟩
  have ha : word (a + n * step) = true := by simpa [q, indices, labels] using h 0
  have hb : word (b + n * step) = false := by simpa [q, indices, labels] using h 1
  rw [ha, hb]
  decide

def frontSite {d : ℕ} (u : Quadrant (d + 1)) : Quadrant d :=
  fun i => u i.castSucc

def lastSite {d : ℕ} (u : Quadrant (d + 1)) : ℕ :=
  u (Fin.last d)

def joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) : Quadrant (d + 1) :=
  Fin.snoc u n

@[simp] theorem frontSite_joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) :
    frontSite (joinSite u n) = u := by
  funext i
  simp [frontSite, joinSite]

@[simp] theorem lastSite_joinSite {d : ℕ} (u : Quadrant d) (n : ℕ) :
    lastSite (joinSite u n) = n := by
  simp [lastSite, joinSite]

@[simp] theorem frontSite_add {d : ℕ} (u v : Quadrant (d + 1)) :
    frontSite (u + v) = frontSite u + frontSite v := rfl

@[simp] theorem lastSite_add {d : ℕ} (u v : Quadrant (d + 1)) :
    lastSite (u + v) = lastSite u + lastSite v := rfl

def bitSchedule (t : ℕ) : ℕ := (Nat.unpair t).1

theorem bitSchedule_unbounded (j bound : ℕ) : ∃ t ≥ bound, bitSchedule t = j := by
  refine ⟨Nat.pair j bound, ?_, ?_⟩
  · simpa using Nat.unpair_right_le (Nat.pair j bound)
  · simp [bitSchedule, Nat.unpair_pair]

def cantorTwoTracks {d : ℕ} (word : ℕ → Bool) (x : Quadrant d → Cantor)
    (u : Quadrant (d + 1)) : Bool × Bool :=
  (x (frontSite u) (bitSchedule (lastSite u)), word (lastSite u))

theorem cantorTwoTracks_continuous {d : ℕ} (word : ℕ → Bool) :
    Continuous (cantorTwoTracks (d := d) word) :=
  continuous_pi fun u => ((continuous_apply (bitSchedule (lastSite u))).comp
    (continuous_apply (frontSite u))).prodMk continuous_const

theorem cantorTwoTracks_recovers_crops {d : ℕ} {word : ℕ → Bool}
    (hw : SeparatingWord word) {x y : Quadrant d → Cantor} {a b : Quadrant (d + 1)}
    (h : forward a (cantorTwoTracks word x) = forward b (cantorTwoTracks word y)) :
    lastSite a = lastSite b ∧ forward (frontSite a) x = forward (frontSite b) y := by
  have lastSame : lastSite a = lastSite b := by
    by_contra hn
    obtain ⟨n, _, nh⟩ := hw _ _ 1 hn (by simp) 0
    have e := congrArg Prod.snd (congrFun h (joinSite 0 n))
    apply nh
    simpa [forward, cantorTwoTracks, Nat.add_comm] using e
  refine ⟨lastSame, ?_⟩
  funext u j
  obtain ⟨t, ht, hj⟩ := bitSchedule_unbounded j (lastSite a)
  have ha : t - lastSite a + lastSite a = t := Nat.sub_add_cancel ht
  have hb : t - lastSite a + lastSite b = t := by simpa [lastSame] using ha
  have e := congrArg Prod.fst (congrFun h (joinSite u (t - lastSite a)))
  simpa only [forward, cantorTwoTracks, frontSite_add, lastSite_add,
    frontSite_joinSite, lastSite_joinSite, ha, hb, hj] using e

theorem cantorTwoTracks_commonFuture_iff {d : ℕ} {word : ℕ → Bool}
    (hw : SeparatingWord word) (x y : Quadrant d → Cantor) :
    CommonFuture (cantorTwoTracks word x) (cantorTwoTracks word y) ↔ CommonFuture x y := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨frontSite a, frontSite b, (cantorTwoTracks_recovers_crops hw h).2⟩
  · rintro ⟨a, b, h⟩
    refine ⟨joinSite a 0, joinSite b 0, ?_⟩
    funext u
    change cantorTwoTracks word x (u + joinSite a 0) = cantorTwoTracks word y (u + joinSite b 0)
    simp only [cantorTwoTracks, frontSite_add, frontSite_joinSite, lastSite_add, lastSite_joinSite,
      Nat.add_zero, Prod.mk.injEq, and_true]
    exact congrFun (congrFun h (frontSite u)) (bitSchedule (lastSite u))

def twoBitCode (pair : Bool × Bool) (i : Fin 2) : Bool :=
  if i = 0 then pair.1 else pair.2

theorem twoBitCode_injective : Function.Injective twoBitCode := by
  intro x y h
  exact Prod.ext (by simpa [twoBitCode] using congrFun h (0 : Fin 2))
    (by simpa [twoBitCode] using congrFun h (1 : Fin 2))

theorem cantorShift_to_successorBinary (d : ℕ) :
    BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) Bool) := by
  obtain ⟨word, hw⟩ := exists_separatingWord
  have track : BorelReducible (ShiftRel d Cantor) (ShiftRel (d + 1) (Bool × Bool)) :=
    ⟨cantorTwoTracks word, (cantorTwoTracks_continuous word).measurable,
      fun x y => (cantorTwoTracks_commonFuture_iff hw x y).symm⟩
  exact track.trans (markerPack_reduces (Fin.last d) twoBitCode_injective)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.TwoTracks

-- BEGIN COMPLETE MODULE ComparisonProof.CountableSelection
section
                                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem measurableSet_countable_choice_test {X I : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {chooseIndex : X → I} (hIndex : Measurable chooseIndex) {P : I → X → Prop}
    (hP : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | P (chooseIndex x) x} := by
  have eq : {x | P (chooseIndex x) x} = ⋃ i, (chooseIndex ⁻¹' {i}) ∩ {x | P i x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨_, rfl, hx⟩, fun ⟨_, h, hp⟩ => h.symm ▸ hp⟩
  rw [eq]
  exact MeasurableSet.iUnion fun i => ((MeasurableSet.singleton i).preimage hIndex).inter (hP i)

theorem least_index_eq_of_iff {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∃ n, P n) (hQ : ∃ n, Q n) (h : ∀ n, P n ↔ Q n) :
    Nat.find hP = Nat.find hQ :=
  le_antisymm (Nat.find_min' hP ((h _).mpr (Nat.find_spec hQ)))
    (Nat.find_min' hQ ((h _).mp (Nat.find_spec hP)))

theorem measurable_countable_eval {X I A : Type*}
    [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [MeasurableSpace A] {f : X → I → A} {index : X → I}
    (hf : Measurable f) (hi : Measurable index) : Measurable fun x => f x (index x) := by
  intro s hs
  exact measurableSet_countable_choice_test hi
    (fun i => ((measurable_pi_apply i).comp hf) hs)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.CountableSelection

-- BEGIN COMPLETE MODULE ComparisonProof.PartitionGluing
section
                                
                                         

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem borelReducible_complement_split {X : Type*} [MeasurableSpace X] (E : X → X → Prop)
    (P : Set X) (hP : MeasurableSet P)
    (same : ∀ x y, E x y → (x ∈ P ↔ y ∈ P)) :
    BorelReducible E (SumRel (fun x y : P => E x.val y.val)
      (fun x y : (Pᶜ : Set X) => E x.val y.val)) := by
  classical
  let split (x : X) : P ⊕ (Pᶜ : Set X) :=
    if hx : x ∈ P then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
  refine ⟨split, ?_, ?_⟩
  · intro S hS
    have e : split ⁻¹' S =
        Subtype.val '' ((Sum.inl : P → P ⊕ (Pᶜ : Set X)) ⁻¹' S) ∪
        Subtype.val '' ((Sum.inr : (Pᶜ : Set X) → P ⊕ (Pᶜ : Set X)) ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
      constructor
      · intro hx
        by_cases hp : x ∈ P
        · exact Or.inl ⟨⟨x, hp⟩, by simpa [split, hp] using hx, rfl⟩
        · exact Or.inr ⟨⟨x, hp⟩, by simpa [split, hp] using hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · simpa [split, x.property] using hx
        · have hp : (x : X) ∉ P := x.property
          simpa [split, hp] using hx
    rw [e]
    exact ((MeasurableEmbedding.subtype_coe hP).measurableSet_image.mpr
      (hS.preimage measurable_inl)).union
      ((MeasurableEmbedding.subtype_coe hP.compl).measurableSet_image.mpr
        (hS.preimage measurable_inr))
  · intro x y
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp [split, hx, hy, SumRel]
    · exact fun h => hy ((same x y h).mp hx)
    · exact fun h => hx ((same x y h).mpr hy)

private def binaryTag {d : ℕ} (b : Bool) (x : Quadrant d → Bool) (v : Quadrant d) : Bool × Bool :=
  (b, x v)

private theorem binaryTag_related_iff {d : ℕ} (a b : Bool) (x y : Quadrant d → Bool) :
    CommonFuture (binaryTag a x) (binaryTag b y) ↔ a = b ∧ CommonFuture x y := by
  constructor
  · rintro ⟨p, q, h⟩
    exact ⟨congrArg Prod.fst (congrFun h 0), p, q,
      funext fun v => congrArg Prod.snd (congrFun h v)⟩
  · rintro ⟨rfl, p, q, h⟩
    exact ⟨p, q, funext fun v => congrArg (fun b => (a, b)) (congrFun h v)⟩

theorem binaryShift_absorbs_sum {d : ℕ} (axis : Fin d) :
    BorelReducible (SumRel (ShiftRel d Bool) (ShiftRel d Bool)) (ShiftRel d Bool) := by
  let tag := Sum.elim (binaryTag (d := d) false) (binaryTag true)
  have htag (b : Bool) : Measurable (binaryTag (d := d) b) :=
    measurable_pi_lambda _ fun u => measurable_const.prodMk (measurable_pi_apply u)
  have h : BorelReducible (SumRel (ShiftRel d Bool) (ShiftRel d Bool)) (ShiftRel d (Bool × Bool)) := by
    refine ⟨tag, (htag false).sumElim (htag true), ?_⟩
    intro x y
    cases x <;> cases y <;>
      simp [tag, ShiftRel, SumRel, binaryTag_related_iff]
  exact h.trans (markerPack_reduces axis twoBitCode_injective)

theorem tagged_partition_reduces {X Y I : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Countable I]
    {E : X → X → Prop} {F : Y → Y → Prop} (i : X → I)
    (fits : ∀ j, MeasurableSet {x | i x = j}) (invariant : ∀ x y, E x y → i x = i y)
    (reductions : ∀ j, BorelReducible (fun x y : {x // i x = j} => E x.val y.val) F)
    (tag : I → Y → Y) (htag : ∀ j, Measurable (tag j))
    (isolates : ∀ j k x y, F (tag j x) (tag k y) ↔ j = k ∧ F x y) :
    BorelReducible E F := by
  classical
  choose g hg hred using reductions
  let branch (j : I) (x : {x // i x = j}) := tag j (g j x)
  let f (x : X) := branch (i x) ⟨x, rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro S hS
    have eq : f ⁻¹' S = ⋃ j : I, Subtype.val '' ((branch j) ⁻¹' S) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hx
        exact ⟨i x, ⟨x, rfl⟩, hx, rfl⟩
      · rintro ⟨j, ⟨z, hz⟩, hm, rfl⟩
        subst j
        exact hm
    rw [eq]
    exact MeasurableSet.iUnion fun j => (MeasurableEmbedding.subtype_coe (fits j)).measurableSet_image.mpr
      (hS.preimage ((htag j).comp (hg j)))
  · intro x y
    have same {j k : I} (x' : {x // i x = j}) (y' : {x // i x = k}) (e : j = k) :
        E x'.val y'.val ↔ F (branch j x') (branch k y') := by
      subst k
      exact (hred j x' y').trans ((isolates j j _ _).trans (and_iff_right rfl)).symm
    constructor
    · intro h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (invariant x y h)).mp h
    · intro h
      have hj : i x = i y := ((isolates (i x) (i y) _ _).mp h).1
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ hj).mpr h


theorem countable_partition_to_cantorShift {d : ℕ} {X : Type*} [MeasurableSpace X]
    {E : X → X → Prop} (index : X → ℕ) (hindex : Measurable index)
    (invariant : ∀ x y, E x y → index x = index y)
    (branch : ∀ j, BorelReducible (fun x y : {x // index x = j} => E x.val y.val)
      (ShiftRel d Cantor)) :
    BorelReducible E (ShiftRel d Cantor) := by
  obtain ⟨code, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ × Cantor)
  let addTag (n : ℕ) (x : Quadrant d → Cantor) : Quadrant d → Cantor :=
    fun u => code (n, x u)
  refine tagged_partition_reduces index
    (fun j => (MeasurableSet.singleton j).preimage hindex) invariant branch addTag
    (fun j => measurable_pi_lambda _ fun u => hc.comp (measurable_const.prodMk
      (measurable_pi_apply u))) ?_
  intro j k x y
  constructor
  · rintro ⟨a, b, eq⟩
    have pairs (u : Quadrant d) : (j, x (u + a)) = (k, y (u + b)) :=
      hinj (congrFun eq u)
    exact ⟨congrArg Prod.fst (pairs 0), a, b, funext fun u => congrArg Prod.snd (pairs u)⟩
  · rintro ⟨rfl, a, b, eq⟩
    exact ⟨a, b, funext fun u => congrArg (fun z => code (j, z)) (congrFun eq u)⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.PartitionGluing

-- BEGIN COMPLETE MODULE ComparisonProof.ResidualDefects
section
                                   
                                      
                                                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem free_of_commonFuture_iff {d : ℕ} {A : Type*} {x y : Quadrant d → A}
    (h : CommonFuture x y) : HasFreeTranslates x ↔ HasFreeTranslates y := by
  rw [← periodGroup_eq_bot_iff, ← periodGroup_eq_bot_iff, periodGroup_eq_of_commonFuture h]

theorem residual_of_commonFuture_iff {d : ℕ} {A : Type*} {x y : Quadrant d → A}
    (hxy : CommonFuture x y) :
    HasResidualDisagreements x ↔ HasResidualDisagreements y := by
  constructor
  · intro h L hL t ht hzero
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mp (h L hL t ht hzero)
  · intro h L hL t ht hzero
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mpr (h L hL t ht hzero)

theorem strongResidual_of_commonFuture_iff {d : ℕ} {A : Type*} {x y : Quadrant d → A}
    (hxy : CommonFuture x y) :
    HasStrongResidualDisagreements x ↔ HasStrongResidualDisagreements y := by
  constructor
  · intro h L hL t ht
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mp (h L hL t ht)
  · intro h L hL t ht
    exact (hasCofinalLevelDisagreements_commonFuture_iff L t hxy).mpr (h L hL t ht)

abbrev MarkTest (d : ℕ) := (Fin d → ℤ) → (Fin d → ℤ) → Prop

abbrev MarkDefectIndex (d : ℕ) := Option ((Fin d → ℤ) × (Fin d → ℤ))

/-- In the marked complement, a nonfree array has the distinguished defect.
A free array has a defect indexed by one affine-level test that it fails. -/
def markDefect {d : ℕ} (test : MarkTest d) (x : Quadrant d → Bool) :
    MarkDefectIndex d → Prop
  | none => ¬ HasFreeTranslates x
  | some (L, h) => HasFreeTranslates x ∧ TwoSidedNormal L ∧ h ≠ 0 ∧ test L h ∧
      ¬ HasCofinalLevelDisagreements x L h

def defectiveArrays {d : ℕ} (test : MarkTest d) : Set (Quadrant d → Bool) :=
  {x | ∃ i, markDefect test x i}

theorem markDefect_commonFuture {d : ℕ} (test : MarkTest d) {x y : Quadrant d → Bool}
    (h : CommonFuture x y) (i : MarkDefectIndex d) :
    markDefect test x i ↔ markDefect test y i := by
  cases i with
  | none => exact not_congr (free_of_commonFuture_iff h)
  | some pair =>
    rcases pair with ⟨L, t⟩
    simp only [markDefect, free_of_commonFuture_iff h,
      hasCofinalLevelDisagreements_commonFuture_iff L t h]

theorem measurableSet_markDefect {d : ℕ} (test : MarkTest d) (i : MarkDefectIndex d) :
    MeasurableSet {x | markDefect test x i} := by
  cases i with
  | none => exact (measurableSet_hasFreeTranslates (A := Bool)).compl
  | some pair =>
    rcases pair with ⟨L, h⟩
    exact (measurableSet_hasFreeTranslates (A := Bool)).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((MeasurableSet.const _).inter
          (measurableSet_hasCofinalLevelDisagreements (A := Bool) L h).compl)))

theorem measurableSet_defectiveArrays {d : ℕ} (test : MarkTest d) :
    MeasurableSet (defectiveArrays test) := by
  rw [show defectiveArrays test = ⋃ i : MarkDefectIndex d, {x | markDefect test x i} by
    ext x
    simp [defectiveArrays]]
  exact MeasurableSet.iUnion (measurableSet_markDefect test)

theorem residual_defective_iff {d : ℕ} (x : Quadrant d → Bool) :
    x ∈ defectiveArrays (fun L h => NormalValue L h = 0) ↔
      ¬ (HasFreeTranslates x ∧ HasResidualDisagreements x) := by
  classical
  change (∃ i, markDefect (fun L h => NormalValue L h = 0) x i) ↔ _
  by_cases hfree : HasFreeTranslates x
  · simp only [hfree, true_and]
    constructor
    · rintro ⟨i, hi⟩ hr
      cases i with
      | none => exact hi hfree
      | some p =>
        rcases p with ⟨L, h⟩
        exact hi.2.2.2.2 (hr L hi.2.1 h hi.2.2.1 hi.2.2.2.1)
    · intro hr
      unfold HasResidualDisagreements at hr
      push_neg at hr
      obtain ⟨L, hL, h, hn, hz, hnC⟩ := hr
      exact ⟨some (L, h), hfree, hL, hn, hz, hnC⟩
  · exact ⟨fun _ h => hfree h.1, fun _ => ⟨none, hfree⟩⟩

theorem strong_defective_iff {d : ℕ} (hd : 2 ≤ d) (x : Quadrant d → Bool) :
    x ∈ defectiveArrays (fun _ _ => True) ↔ ¬ HasStrongResidualDisagreements x := by
  classical
  change (∃ i, markDefect (fun _ _ => True) x i) ↔ _
  by_cases hfree : HasFreeTranslates x
  · constructor
    · rintro ⟨i, hi⟩ hr
      cases i with
      | none => exact hi hfree
      | some p =>
        rcases p with ⟨L, h⟩
        exact hi.2.2.2.2 (hr L hi.2.1 h hi.2.2.1)
    · intro hr
      unfold HasStrongResidualDisagreements at hr
      push_neg at hr
      obtain ⟨L, hL, h, hn, hnC⟩ := hr
      exact ⟨some (L, h), hfree, hL, hn, True.intro, hnC⟩
  · exact ⟨fun _ h => hfree (strongResidual_free hd h), fun _ => ⟨none, hfree⟩⟩

abbrev FailedLevelArray {d : ℕ} (L h : Fin d → ℤ) :=
  {x : Quadrant d → Bool // HasFreeTranslates x ∧ ¬ HasCofinalLevelDisagreements x L h}

def FailedLevelRel {d : ℕ} (L h : Fin d → ℤ) (x y : FailedLevelArray L h) : Prop :=
  CommonFuture x.val y.val


/-- Reduction of the complement by its first failing affine-level test.
The level-reduction theorem is needed only on the free branches. -/
theorem defectiveArrays_reduce {D : ℕ} (hD : 2 ≤ D) (test : MarkTest D)
    (plane : ∀ L h : Fin D → ℤ, TwoSidedNormal L → h ≠ 0 →
      BorelReducible (FailedLevelRel L h) (ShiftRel (D - 1) Cantor)) :
    BorelReducible (fun x y : defectiveArrays test => CommonFuture x.val y.val)
      (ShiftRel (D - 1) Cantor) := by
  classical
  let X := defectiveArrays test
  let I := MarkDefectIndex D
  letI : Encodable I := Encodable.ofCountable I
  let pick (x : X) (n : ℕ) : Prop :=
    ∃ q : I, (Encodable.decode n : Option I) = some q ∧ markDefect test x.val q
  have exist (x : X) : ∃ n, pick x n := by
    obtain ⟨q, hq⟩ := x.property
    exact ⟨Encodable.encode q, q, Encodable.encodek q, hq⟩
  let index (x : X) := Nat.find (exist x)
  have hm : Measurable index := by
    refine measurable_find exist fun n => ?_
    cases h : (Encodable.decode n : Option I) with
    | none =>
      simpa [pick, h] using (MeasurableSet.empty : MeasurableSet (∅ : Set X))
    | some q =>
      simpa [pick, h] using (measurableSet_markDefect test q).preimage
        (measurable_subtype_coe : Measurable (Subtype.val : X → _))
  refine countable_partition_to_cantorShift index hm ?_ ?_
  · intro x y h
    refine least_index_eq_of_iff (exist x) (exist y) fun n => ?_
    change (∃ q, (Encodable.decode n : Option I) = some q ∧ markDefect test x.val q) ↔
      (∃ q, (Encodable.decode n : Option I) = some q ∧ markDefect test y.val q)
    exact exists_congr fun q => and_congr_right fun _ => markDefect_commonFuture test h q
  · intro n
    let S := {x : X // index x = n}
    have spec (x : X) (k : ℕ) (hk : index x = k) : pick x k :=
      hk ▸ Nat.find_spec (exist x)
    have hpick (x : S) : pick x.val n := spec x.val n x.property
    have valMeas : Measurable (fun x : S => x.val.val) :=
      measurable_subtype_coe.comp measurable_subtype_coe
    cases hdec : (Encodable.decode n : Option I) with
    | none =>
      exact ⟨fun _ => fun _ _ => false, measurable_const, fun x _ =>
        (by simpa [pick, hdec] using hpick x : False).elim⟩
    | some q =>
      have condition (x : S) : markDefect test x.val.val q := by
        simpa [pick, hdec] using hpick x
      cases q with
      | none =>
        let f (x : S) : NonfreeArray D Bool := ⟨x.val.val, condition x⟩
        have h : BorelReducible (fun x y : S => CommonFuture x.val.val y.val)
            (NonfreeRel D Bool) := ⟨f, valMeas.subtype_mk, fun _ _ => Iff.rfl⟩
        exact h.trans ((freeReplacement Bool).2 D hD)
      | some pair =>
        obtain ⟨L, h⟩ := pair
        by_cases both : TwoSidedNormal L ∧ h ≠ 0
        · let f (x : S) : FailedLevelArray L h := ⟨x.val.val,
            (condition x).1, (condition x).2.2.2.2⟩
          have hf : BorelReducible (fun x y : S => CommonFuture x.val.val y.val)
              (FailedLevelRel L h) := ⟨f, valMeas.subtype_mk, fun _ _ => Iff.rfl⟩
          exact hf.trans (plane L h both.1 both.2)
        · exact ⟨fun _ => fun _ _ => false, measurable_const, fun x _ =>
            (both ⟨(condition x).2.1, (condition x).2.2.1⟩).elim⟩

theorem residualDisjointSum_of_levelReduction (d : ℕ) (hd : 2 ≤ d)
    (plane : ∀ L h : Fin (d + 1) → ℤ, TwoSidedNormal L → h ≠ 0 →
      BorelReducible (FailedLevelRel L h) (ShiftRel d Cantor)) :
    BorelEquiv (ShiftRel (d + 1) Bool) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) := by
  let test : MarkTest (d + 1) := fun L h => NormalValue L h = 0
  let P := defectiveArrays test
  have hp : MeasurableSet P := measurableSet_defectiveArrays test
  have inv (x y : Quadrant (d + 1) → Bool) (h : ShiftRel (d + 1) Bool x y) :
      x ∈ P ↔ y ∈ P :=
    exists_congr (markDefect_commonFuture test h)
  have left : BorelReducible (fun x y : P => CommonFuture x.val y.val) (ShiftRel d Cantor) :=
    defectiveArrays_reduce (by omega) test plane
  have right : BorelReducible (fun x y : (Pᶜ : Set _) => CommonFuture x.val y.val)
      (ResidualRel (d + 1)) := by
    let f (x : (Pᶜ : Set _)) : ResidualArray (d + 1) := ⟨x.val, Classical.not_not.mp
      (fun hf => x.property ((residual_defective_iff x.val).mpr hf))⟩
    exact ⟨f, measurable_subtype_coe.subtype_mk, fun _ _ => Iff.rfl⟩
  refine ⟨(borelReducible_complement_split _ P hp inv).trans (borelReducible_sum_map left right), ?_⟩
  have after : BorelReducible (ResidualRel (d + 1)) (ShiftRel (d + 1) Bool) :=
    borelReducible_from_subtype _ _
  exact (borelReducible_sum_map (cantorShift_to_successorBinary d) after).trans
    (binaryShift_absorbs_sum (Fin.last d))

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.ResidualDefects

-- BEGIN COMPLETE MODULE ComparisonProof.ResidualSplit
section
                                      
                                                                                

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem failedLevel_reduce {D : ℕ} (hD : 2 ≤ D) (L h : Fin D → ℤ)
    (hL : TwoSidedNormal L) (hn : h ≠ 0) :
    BorelReducible (FailedLevelRel L h) (ShiftRel (D - 1) Cantor) := by
  let X := FreeArray D Bool
  letI : StandardBorelSpace X := (measurableSet_hasFreeTranslates (A := Bool)).standardBorel
  letI : AddAction (Quadrant D) X := periodFreeArrayAction D Bool
  let M (x : X) : Set (Quadrant D) := {u | Disagrees x.val h u}
  have hM (u : Quadrant D) : MeasurableSet {x : X | u ∈ M x} :=
    (measurableSet_disagrees h u).preimage measurable_subtype_coe
  have cov (a : Quadrant D) (x : X) : M (a +ᵥ x) = {u | a + u ∈ M x} := by
    ext u
    exact disagrees_forward_iff x.val h u a
  let Y := {x : X // IsCofinal (M x) ∧
    ∀ m : ℤ, ¬ IsCofinal {u ∈ M x | NormalValue L (fun i => (u i : ℤ)) = m}}
  let f (x : FailedLevelArray L h) : Y := ⟨⟨x.val, x.property.1⟩,
    isCofinal_disagrees_of_free x.property.1 hn,
    fun m hm => x.property.2 ⟨m, fun n => by
      obtain ⟨u, hu, hdis, hlevel⟩ := hm n
      exact ⟨u, hu, hlevel, hdis⟩⟩⟩
  have hf : BorelReducible (FailedLevelRel L h) (fun x y : Y => ActionRel (d := D) x.val y.val) := by
    refine ⟨f, measurable_subtype_coe.subtype_mk.subtype_mk, ?_⟩
    intro x y
    constructor
    · rintro ⟨a, b, eq⟩
      exact ⟨a, b, Subtype.ext eq⟩
    · rintro ⟨a, b, eq⟩
      exact ⟨a, b, congrArg Subtype.val eq⟩
  exact hf.trans (missingPlaneReduction D hD X periodFreeArrayAction_measurable
    periodFreeArrayAction_free M hM cov L hL)

theorem residualDisjointSum_proof (d : ℕ) (hd : 2 ≤ d) :
    BorelEquiv (ShiftRel (d + 1) Bool) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) :=
  residualDisjointSum_of_levelReduction d hd (failedLevel_reduce (by omega))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.ResidualSplit

-- BEGIN COMPLETE MODULE ComparisonProof.AffineChartSubsequence
section
                           
                                           
                                      

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Filter

namespace HypersmoothCounterexamples.Comparisons

def realSite {d : ℕ} (u : Quadrant d) : Fin d → ℝ := fun i => (u i : ℝ)

theorem realChart_apply_sum {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (v : Fin r → ℝ)
    (i : Fin D) : realChart W v i = ∑ j, (W i j : ℝ) * v j := by
  rfl

theorem realChart_add {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (u v : Fin r → ℝ) :
    realChart W (u + v) = realChart W u + realChart W v := by
  funext i
  simp [realChart_apply_sum, mul_add, Finset.sum_add_distrib]

theorem realChart_smul {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (a : ℝ) (v : Fin r → ℝ) :
    realChart W (a • v) = a • realChart W v := by
  funext i
  simp only [realChart_apply_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem realChart_sub {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (u v : Fin r → ℝ) :
    realChart W (u - v) = realChart W u - realChart W v := by
  funext i
  simp [realChart_apply_sum, mul_sub, Finset.sum_sub_distrib]

theorem realChart_natChart {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (u : Quadrant r) :
    realChart W (realSite u) = realSite (natChart W u) := by
  funext i
  change (∑ j, (W i j : ℝ) * (u j : ℝ)) = ((∑ j, W i j * u j : ℕ) : ℝ)
  push_cast
  rfl

theorem exists_strictMono_const_fiber {A : Type*} [Finite A] (f : ℕ → A) :
    ∃ a : A, ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ n, f (s n) = a := by
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber f
  have ha' : (f ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha
  have existsNext (n : ℕ) : ∃ m : ℕ, f m = a ∧ n < m := ha'.exists_gt n
  choose next hnext using existsNext
  let s (n : ℕ) := Nat.rec (motive := fun _ => ℕ) (next 0) (fun _ m => next m) n
  refine ⟨a, s, strictMono_nat_of_lt_succ fun n => (hnext (s n)).2, ?_⟩
  intro n
  cases n with
  | zero => exact (hnext 0).1
  | succ n => exact (hnext (s n)).1

theorem orthantBuffer {D : ℕ} (p b : Quadrant D) (z : ℕ → Quadrant D)
    (hBase : ∀ n i, b i ≤ z n i) (hGrow : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ i, m ≤ z n i) :
    ∃ k : ℕ → ℕ, (∀ n i, b i + k n * p i ≤ z n i) ∧ Tendsto k atTop atTop := by
  classical
  let candidates (n : ℕ) := (Finset.range (n + 1)).filter (fun m => ∀ i, b i + m * p i ≤ z n i)
  let k (n : ℕ) := (candidates n).sup id
  have hk (n : ℕ) : k n ∈ candidates n := by
    have hn : (candidates n).Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), fun i => by simpa using hBase n i⟩⟩
    obtain ⟨m, hm, heq⟩ := Finset.sup_mem_of_nonempty (f := id) hn
    change m = k n at heq
    exact heq ▸ hm
  refine ⟨k, fun n => (Finset.mem_filter.mp (hk n)).2, ?_⟩
  apply tendsto_atTop.mpr
  intro m
  let bound := Finset.univ.sup (fun i => b i + m * p i)
  filter_upwards [hGrow bound, eventually_ge_atTop m] with n hn hm
  apply Finset.le_sup (s := candidates n) (f := id)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), fun i =>
    (Finset.le_sup (f := fun i => b i + m * p i) (Finset.mem_univ i)).trans (hn i)⟩

theorem floorChartResidue {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ)
    (z b : Quadrant D) (v : Fin r → ℝ) (hv : ∀ j, 0 ≤ v j)
    (h : realSite z = realSite b + realChart W v) :
    ∃ o : Quadrant D, z = o + natChart W (fun j => ⌊v j⌋₊) ∧
      ∀ i, o i ≤ b i + ∑ j, W i j := by
  let u : Quadrant r := fun j => ⌊v j⌋₊
  let rem := v - realSite u
  have hrLo (j : Fin r) : 0 ≤ rem j := by
    change 0 ≤ v j - ((u j : ℕ) : ℝ)
    exact sub_nonneg.mpr (Nat.floor_le (hv j))
  have hrHi (j : Fin r) : rem j ≤ 1 := by
    have h := Nat.lt_floor_add_one (v j)
    change v j - ((u j : ℕ) : ℝ) ≤ 1
    change v j < (u j : ℝ) + 1 at h
    linarith
  have hbnd (i : Fin D) : 0 ≤ realChart W rem i ∧ realChart W rem i ≤ ∑ j, (W i j : ℝ) := by
    rw [realChart_apply_sum]
    constructor
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hrLo j)
    · apply Finset.sum_le_sum
      intro j _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hrHi j) (Nat.cast_nonneg (W i j))
  have heq (i : Fin D) : (z i : ℝ) =
      (b i : ℝ) + (natChart W u i : ℝ) + realChart W rem i := by
    have hp := congrFun h i
    change (z i : ℝ) = (b i : ℝ) + realChart W v i at hp
    have hs := congrFun (realChart_sub W v (realSite u)) i
    rw [realChart_natChart] at hs
    change realChart W rem i = realChart W v i - (natChart W u i : ℝ) at hs
    linarith
  have hz (i : Fin D) : natChart W u i ≤ z i := by
    have hx := heq i
    have hLo := (hbnd i).1
    have hBase : (0 : ℝ) ≤ (b i : ℝ) := Nat.cast_nonneg _
    exact_mod_cast (show (natChart W u i : ℝ) ≤ (z i : ℝ) by linarith)
  let o := z - natChart W u
  refine ⟨o, ?_, fun i => ?_⟩
  · funext i
    change z i = z i - natChart W u i + natChart W u i
    exact (Nat.sub_add_cancel (hz i)).symm
  · have hsum := (hbnd i).2
    have hh := heq i
    change z i - natChart W u i ≤ b i + ∑ j, W i j
    have hNat : z i ≤ b i + (∑ j, W i j) + natChart W u i := by
      exact_mod_cast (show (z i : ℝ) ≤ (b i : ℝ) + (∑ j, (W i j : ℝ)) + (natChart W u i : ℝ) by
        linarith)
    omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.AffineChartSubsequence

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesRationalDensity
section
                                             
                                                 
                                  
                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

def dotFinite {ι K : Type*} [Fintype ι] [CommRing K] (a x : ι → K) : K :=
  ∑ i, a i * x i

def castRatVector {ι : Type*} (a : ι → ℚ) : ι → ℝ := fun i => a i

theorem dotFinite_sub_smul {ι K : Type*} [Fintype ι] [CommRing K]
    (a x z : ι → K) (t : K) :
    dotFinite a (x - t • z) = dotFinite a x - t * dotFinite a z := by
  simp [dotFinite,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_left_comm]

theorem cast_dotFinite {ι : Type*} [Fintype ι] (a x : ι → ℚ) :
    ((dotFinite a x : ℚ) : ℝ) = dotFinite (castRatVector a) (castRatVector x) := by
  simp [dotFinite,castRatVector,Rat.cast_sum,Rat.cast_mul]

theorem continuous_dotFinite {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Continuous (dotFinite a) := by
  unfold dotFinite
  fun_prop

/-- Rational solutions are dense in the real solution space of finitely many
homogeneous equations over the rationals. The induction adds one equation
at a time and projects along a rational solution on which its row is nonzero. -/
theorem rationalSolutions_dense {ι ρ : Type*} [Fintype ι]
    (R : ρ → ι → ℚ) (rows : Finset ρ) {x : ι → ℝ}
    (hx : ∀ r ∈ rows, dotFinite (castRatVector (R r)) x = 0) :
    x ∈ closure (castRatVector '' {z | ∀ r ∈ rows, dotFinite (R r) z = 0}) := by
  classical
  induction rows using Finset.induction with
  | empty =>
    have hDense : DenseRange (castRatVector (ι := ι)) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    simpa using hDense x
  | insert a s ha ih =>
    have hxOld : ∀ r ∈ s, dotFinite (castRatVector (R r)) x = 0 :=
      fun r hr => hx r (Finset.mem_insert_of_mem hr)
    have hxA := hx a (Finset.mem_insert_self a s)
    have hxClose := ih hxOld
    by_cases hPivot : ∃ z : ι → ℚ, (∀ r ∈ s, dotFinite (R r) z = 0) ∧ dotFinite (R a) z ≠ 0
    · obtain ⟨z,hz,hzA⟩ := hPivot
      let p (u : ι → ℚ) := u - (dotFinite (R a) u / dotFinite (R a) z) • z
      let q (u : ι → ℝ) :=
        u - (dotFinite (castRatVector (R a)) u / dotFinite (castRatVector (R a)) (castRatVector z)) •
          castRatVector z
      have hq : Continuous q := by
        exact continuous_id.sub (((continuous_dotFinite _).div_const _).smul continuous_const)
      have hFix : q x = x := by
        simp [q,hxA]
      have hCast (u : ι → ℚ) : castRatVector (p u) = q (castRatVector u) := by
        funext i
        simp only [p,q,castRatVector,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
          Rat.cast_sub,Rat.cast_mul,Rat.cast_div]
        rw [cast_dotFinite,cast_dotFinite]
      have hImage : q '' (castRatVector '' {u | ∀ r ∈ s, dotFinite (R r) u = 0}) ⊆
          castRatVector '' {u | ∀ r ∈ insert a s, dotFinite (R r) u = 0} := by
        rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
        refine ⟨p u,?_,hCast u⟩
        intro r hra
        rw [show p u = u - (dotFinite (R a) u / dotFinite (R a) z) • z from rfl,dotFinite_sub_smul]
        rcases Finset.mem_insert.mp hra with rfl | hr
        · rw [div_mul_cancel₀ _ hzA,sub_self]
        · rw [hu r hr,hz r hr,mul_zero,sub_zero]
      rw [← hFix]
      exact closure_mono hImage (mem_closure_image hq.continuousAt hxClose)
    · refine closure_mono ?_ hxClose
      rintro _ ⟨u,hu,rfl⟩
      refine ⟨u,?_,rfl⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · by_contra hn
        exact hPivot ⟨u,hu,hn⟩
      · exact hu r hr

theorem exists_rationalSolution_in_open {ι ρ : Type*} [Fintype ι]
    (R : ρ → ι → ℚ) (rows : Finset ρ) {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ}
    (hx : ∀ r ∈ rows, dotFinite (castRatVector (R r)) x = 0) (hxU : x ∈ U) :
    ∃ z : ι → ℚ, (∀ r ∈ rows, dotFinite (R r) z = 0) ∧ castRatVector z ∈ U := by
  obtain ⟨_,⟨hmem,z,hz,rfl⟩⟩ :=
    (mem_closure_iff_nhds.mp (rationalSolutions_dense R rows hx)) U (hU.mem_nhds hxU)
  exact ⟨z,hz,hmem⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SlidesRationalDensity

-- BEGIN COMPLETE MODULE ComparisonProof.AffineChartRational
section
                                             
                                            
                                                    
                                           
                                                      

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

theorem castRatVector_add {d : ℕ} (x y : Fin d → ℚ) :
    castRatVector (x + y) = castRatVector x + castRatVector y := by
  funext i
  exact Rat.cast_add (x i) (y i)

theorem castRatVector_smul {d : ℕ} (c : ℚ) (x : Fin d → ℚ) :
    castRatVector (c • x) = (c : ℝ) • castRatVector x := by
  funext i
  exact Rat.cast_mul c (x i)

theorem castRatVector_sum {ι : Type*} [Fintype ι] {d : ℕ} (x : ι → Fin d → ℚ) :
    castRatVector (∑ j, x j) = ∑ j, castRatVector (x j) := by
  funext i
  simp [castRatVector, Finset.sum_apply, Rat.cast_sum]

theorem realSpan_eq_span_rationalGenerators {D : ℕ} {ι : Type*} [Fintype ι]
    {H : Submodule ℚ (Fin D → ℚ)} (v : ι → Fin D → ℚ)
    (hv : Submodule.span ℚ (Set.range v) = H) :
    realSpan H = Submodule.span ℝ (Set.range (fun j => castRatVector (v j))) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    change q ∈ H at hq
    rw [← hv] at hq
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hq
    change castRatVector q ∈ Submodule.span ℝ (Set.range fun j => castRatVector (v j))
    rw [← hc, castRatVector_sum]
    apply Submodule.sum_mem
    intro j _
    rw [castRatVector_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Submodule.subset_span
    refine ⟨v j, ?_, rfl⟩
    rw [← hv]
    exact Submodule.subset_span ⟨j, rfl⟩

theorem rationalGenerators_cast_independent {D : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Fin D → ℚ) (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun j => castRatVector (v j)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hcj
  let rows (i : Fin D) (t : ι) := v t i
  have he (i : Fin D) (_ : i ∈ Finset.univ) : dotFinite (castRatVector (rows i)) c = 0 := by
    simpa [dotFinite, rows, castRatVector, Finset.sum_apply, mul_comm] using congrFun hc i
  let U : Set (ι → ℝ) := {a | a j ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (continuous_apply j) continuous_const
  obtain ⟨b, hb, hbj⟩ := exists_rationalSolution_in_open rows Finset.univ hU he hcj
  have dep : ∑ t, b t • v t = 0 := by
    funext i
    simpa [rows, dotFinite, Finset.sum_apply, mul_comm] using hb i (Finset.mem_univ i)
  have hj := Fintype.linearIndependent_iff.mp hv b dep j
  exact hbj (by simp [castRatVector, hj])

theorem rationalSubmodule_generators {D : ℕ} (H : Submodule ℚ (Fin D → ℚ)) :
    ∃ v : Fin (Module.finrank ℚ H) → Fin D → ℚ,
      LinearIndependent ℚ v ∧ Submodule.span ℚ (Set.range v) = H := by
  let b := Module.finBasis ℚ H
  refine ⟨fun j => (b j).val, ?_, ?_⟩
  · exact b.linearIndependent.map' H.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  · change Submodule.span ℚ (Set.range (H.subtype ∘ b)) = H
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem realSpan_finrank {D : ℕ} (H : Submodule ℚ (Fin D → ℚ)) :
    Module.finrank ℝ (realSpan H) = Module.finrank ℚ H := by
  obtain ⟨v, hv, hs⟩ := rationalSubmodule_generators H
  rw [realSpan_eq_span_rationalGenerators v hs,
    finrank_span_eq_card (rationalGenerators_cast_independent v hv), Fintype.card_fin]

/-- Real coordinate faces in a rational subspace have rational points with the same support. -/
theorem rationalPoint_same_support {D : ℕ} (H : Submodule ℚ (Fin D → ℚ))
    (s : Finset (Fin D)) (x : Fin D → ℝ) (hx : x ∈ realSpan H)
    (hPos : ∀ i ∈ s, 0 < x i) (hZero : ∀ i ∉ s, x i = 0) :
    ∃ q ∈ H, (∀ i ∈ s, 0 < q i) ∧ ∀ i ∉ s, q i = 0 := by
  classical
  obtain ⟨v, _, hvSpan⟩ := rationalSubmodule_generators H
  rw [realSpan_eq_span_rationalGenerators v hvSpan] at hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  let rows (i : Fin D) (j : Fin (Module.finrank ℚ H)) := v j i
  have rowsValue (i : Fin D) : dotFinite (castRatVector (rows i)) c = x i := by
    simpa [dotFinite, rows, castRatVector, Finset.sum_apply, mul_comm] using congrFun hc i
  let eqs := Finset.univ.filter (fun i => i ∉ s)
  have rowsZero (i : Fin D) (hi : i ∈ eqs) : dotFinite (castRatVector (rows i)) c = 0 :=
    (rowsValue i).trans (hZero i (Finset.mem_filter.mp hi).2)
  let U : Set (Fin (Module.finrank ℚ H) → ℝ) :=
    ⋂ i ∈ s, {w | 0 < dotFinite (castRatVector (rows i)) w}
  have openU : IsOpen U := isOpen_biInter_finset fun i _ =>
    isOpen_lt continuous_const (continuous_dotFinite _)
  have cinU : c ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_setOf_eq, rowsValue]
    exact hPos
  obtain ⟨a, ha, hU⟩ := exists_rationalSolution_in_open rows eqs openU rowsZero cinU
  let q := ∑ j, a j • v j
  have hq : q ∈ H := by
    rw [← hvSpan]
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨a, rfl⟩
  have qValue (i : Fin D) : dotFinite (rows i) a = q i := by
    simp [dotFinite, rows, q, Finset.sum_apply, mul_comm]
  refine ⟨q, hq, ?_, ?_⟩
  · intro i hi
    have hh := (Set.mem_iInter.mp (Set.mem_iInter.mp hU i) hi :
      0 < dotFinite (castRatVector (rows i)) (castRatVector a))
    change 0 < dotFinite (castRatVector (rows i)) (castRatVector a) at hh
    rw [← cast_dotFinite, qValue] at hh
    exact_mod_cast hh
  · intro i hi
    exact (qValue i).symm.trans (ha i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.AffineChartRational

-- BEGIN COMPLETE MODULE ComparisonProof.AffineChartGeneration
section
                                          

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

open Set Submodule

noncomputable def orthantSupport {D : ℕ} (x : Fin D → ℝ) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter fun i => 0 < x i

@[simp] theorem mem_orthantSupport {D : ℕ} {x : Fin D → ℝ} {i : Fin D} :
    i ∈ orthantSupport x ↔ 0 < x i := by
  classical
  simp [orthantSupport]

theorem orthantSupport_zero_of_nonneg {D : ℕ} {x : Fin D → ℝ} {i : Fin D}
    (h : ∀ j, 0 ≤ x j) (hi : i ∉ orthantSupport x) : x i = 0 :=
  le_antisymm (le_of_not_gt (fun h' => hi (mem_orthantSupport.mpr h'))) (h i)

structure RationalSupportRays {D : ℕ} (H : Submodule ℚ (Fin D → ℚ)) where
  ray : Finset (Fin D) → Fin D → ℚ
  mem : ∀ s, ray s ∈ H
  nonnegative : ∀ s i, 0 ≤ ray s i
  vanishes : ∀ s i, i ∉ s → ray s i = 0
  positive_of_feasible :
    ∀ s, (∃ x ∈ realSpan H, (∀ i ∈ s, 0 < x i) ∧ ∀ i ∉ s, x i = 0) →
      ∀ i ∈ s, 0 < ray s i

noncomputable def makeRationalSupportRays {D : ℕ} (H : Submodule ℚ (Fin D → ℚ)) :
    RationalSupportRays H := by
  classical
  have possible (s : Finset (Fin D)) : ∃ q ∈ H, (∀ i, 0 ≤ q i) ∧
      (∀ i ∉ s, q i = 0) ∧ ((∃ x ∈ realSpan H, (∀ i ∈ s, 0 < x i) ∧ ∀ i ∉ s, x i = 0) →
        ∀ i ∈ s, 0 < q i) := by
    by_cases h : ∃ x ∈ realSpan H, (∀ i ∈ s, 0 < x i) ∧ ∀ i ∉ s, x i = 0
    · obtain ⟨x, hx, hPos, hZero⟩ := h
      obtain ⟨q, hq, hqPos, hqZero⟩ := rationalPoint_same_support H s x hx hPos hZero
      refine ⟨q, hq, ?_, hqZero, fun _ => hqPos⟩
      intro i
      by_cases hi : i ∈ s
      · exact (hqPos i hi).le
      · rw [hqZero i hi]
    · exact ⟨0, H.zero_mem, fun _ => le_rfl, fun _ _ => rfl, fun h' => False.elim (h h')⟩
  choose q hq hnon hvan hpos using possible
  exact ⟨q, hq, hnon, hvan, hpos⟩

abbrev RationalSupportRays.realRay {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) (s : Finset (Fin D)) : Fin D → ℝ :=
  castRatVector (R.ray s)

theorem RationalSupportRays.realMem {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) (s : Finset (Fin D)) : R.realRay s ∈ realSpan H :=
  Submodule.subset_span ⟨R.ray s, R.mem s, rfl⟩

theorem RationalSupportRays.realVanishes {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) {s : Finset (Fin D)} {i : Fin D} (hi : i ∉ s) :
    R.realRay s i = 0 := by simp [castRatVector, R.vanishes s i hi]

theorem RationalSupportRays.realNonnegative {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) (s : Finset (Fin D)) (i : Fin D) : 0 ≤ R.realRay s i := by
  change (0 : ℝ) ≤ (R.ray s i : ℝ)
  exact_mod_cast R.nonnegative s i

theorem rayOutsideSpanAtCoordinate {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) {s : Finset (Fin D)} {A : Finset (Finset (Fin D))}
    {i : Fin D} (hp : 0 < R.realRay s i) (hOff : ∀ t ∈ A, i ∉ t) :
    R.realRay s ∉ Submodule.span ℝ (R.realRay '' (A : Set (Finset (Fin D)))) := by
  intro h
  let eval : (Fin D → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have leKer : Submodule.span ℝ (R.realRay '' (A : Set (Finset (Fin D)))) ≤ eval.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    exact LinearMap.mem_ker.mpr (R.realVanishes (hOff t ht))
  exact hp.ne' (LinearMap.mem_ker.mp (leKer h))

/-- Subtract as much of the ray as possible while staying in the coordinate face. -/
theorem peelOrthantRay {D : ℕ} (x p : Fin D → ℝ) (s : Finset (Fin D)) (hs : s.Nonempty)
    (hx : ∀ i, 0 ≤ x i) (hxOff : ∀ i ∉ s, x i = 0)
    (hp : ∀ i ∈ s, 0 < p i) (hpOff : ∀ i ∉ s, p i = 0) :
    ∃ a : ℝ, 0 ≤ a ∧ (∀ i, 0 ≤ (x - a • p) i) ∧ orthantSupport (x - a • p) ⊂ s := by
  classical
  let f (i : Fin D) := x i / p i
  let a := s.inf' hs f
  obtain ⟨i, hi, hai⟩ := Finset.exists_mem_eq_inf' hs f
  have ha : 0 ≤ a := Finset.le_inf' _ _ fun j hj => div_nonneg (hx j) (hp j hj).le
  have hnon (j : Fin D) : 0 ≤ (x - a • p) j := by
    by_cases hj : j ∈ s
    · have hle : a ≤ x j / p j := Finset.inf'_le f hj
      exact sub_nonneg.mpr ((le_div_iff₀ (hp j hj)).mp hle)
    · simp [hxOff j hj, hpOff j hj]
  have sub : orthantSupport (x - a • p) ⊆ s := by
    intro j hj
    by_contra hj'
    simp only [mem_orthantSupport, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hxOff j hj', hpOff j hj', mul_zero, sub_zero, lt_self_iff_false] at hj
  have gone : i ∉ orthantSupport (x - a • p) := by
    have hmul : a * p i = x i := (eq_div_iff (hp i hi).ne').mp hai
    simp [mem_orthantSupport, hmul]
  refine ⟨a, ha, hnon, Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩⟩
  intro e
  exact gone (e.symm ▸ hi)

/-- Nested supports give a nonnegative independent expansion in the finite rays. -/
theorem RationalSupportRays.expandOrthant {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) (x : Fin D → ℝ) (hx : x ∈ realSpan H) (hxNonneg : ∀ i, 0 ≤ x i) :
    ∃ A : Finset (Finset (Fin D)),
      (∀ t ∈ A, t ⊆ orthantSupport x) ∧ LinearIndepOn ℝ R.realRay (A : Set (Finset (Fin D))) ∧
      ∃ c : Finset (Fin D) → ℝ, (∀ t ∈ A, 0 ≤ c t) ∧ ∑ t ∈ A, c t • R.realRay t = x := by
  classical
  generalize hcard : (orthantSupport x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    let s := orthantSupport x
    by_cases hn : s.Nonempty
    · have hPos (i : Fin D) (hi : i ∈ s) : 0 < R.realRay s i := by
        change (0 : ℝ) < (R.ray s i : ℝ)
        exact_mod_cast R.positive_of_feasible s ⟨x, hx, fun j hj => mem_orthantSupport.mp hj,
          fun j hj => orthantSupport_zero_of_nonneg hxNonneg hj⟩ i hi
      obtain ⟨a, ha, hyNonneg, hySub⟩ := peelOrthantRay x (R.realRay s) s hn hxNonneg
        (fun i hi => orthantSupport_zero_of_nonneg hxNonneg hi) hPos (fun _ => R.realVanishes)
      let y := x - a • R.realRay s
      have hyMem : y ∈ realSpan H := (realSpan H).sub_mem hx
        ((realSpan H).smul_mem _ (R.realMem s))
      have hyCard : (orthantSupport y).card < n := hcard ▸ Finset.card_lt_card hySub
      obtain ⟨A, hA, hInd, c, hc, hsum⟩ := ih _ hyCard y hyMem hyNonneg rfl
      obtain ⟨i, hi, hyi⟩ := Finset.exists_of_ssubset hySub
      have hsi (t : Finset (Fin D)) (ht : t ∈ A) : i ∉ t := fun hit => hyi (hA t ht hit)
      have hsOff : s ∉ A := fun h => hsi s h hi
      let coeff (t : Finset (Fin D)) := if t = s then a else c t
      refine ⟨insert s A, ?_, ?_, coeff, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact Finset.Subset.refl _
        · exact (hA t ht).trans hySub.1
      · rw [Finset.coe_insert]
        exact hInd.insert (rayOutsideSpanAtCoordinate R (hPos i hi) hsi)
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simpa [coeff] using ha
        · have hts : t ≠ s := fun e => hsOff (e ▸ ht)
          simpa [coeff, hts] using hc t ht
      · rw [Finset.sum_insert hsOff]
        have hh : ∑ t ∈ A, coeff t • R.realRay t = ∑ t ∈ A, c t • R.realRay t := by
          apply Finset.sum_congr rfl
          intro t ht
          have hts : t ≠ s := fun e => hsOff (e ▸ ht)
          simp [coeff, hts]
        rw [hh, hsum]
        simp only [coeff, if_pos rfl, y]
        abel
    · have hx0 : x = 0 := by
        funext i
        exact orthantSupport_zero_of_nonneg hxNonneg (fun h => hn ⟨_, h⟩)
      refine ⟨∅, by simp, by simp, 0, by simp, ?_⟩
      simp [hx0]

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.AffineChartGeneration

-- BEGIN COMPLETE MODULE ComparisonProof.AffineChartBasis
section
                                            

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

theorem RationalSupportRays.span_eq {D : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    (R : RationalSupportRays H) (hP : ∀ i, 0 < R.realRay Finset.univ i) :
    Submodule.span ℝ (Set.range R.realRay) = realSpan H := by
  classical
  let V := Submodule.span ℝ (Set.range R.realRay)
  apply le_antisymm
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr R.realMem)
  · intro x hx
    have extract (y : Fin D → ℝ) (hy : y ∈ realSpan H) (hyNonneg : ∀ i, 0 ≤ y i) : y ∈ V := by
      obtain ⟨A, _, _, c, _, hsum⟩ := R.expandOrthant y hy hyNonneg
      rw [← hsum]
      apply V.sum_mem
      intro t _
      exact V.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
    have chooseBound (i : Fin D) : ∃ n : ℕ, -x i ≤ (n : ℝ) * R.realRay Finset.univ i := by
      obtain ⟨n, hn⟩ := exists_nat_ge ((-x i) / R.realRay Finset.univ i)
      exact ⟨n, (div_le_iff₀ (hP i)).mp hn⟩
    choose k hk using chooseBound
    let n := Finset.univ.sup k
    have hnon (i : Fin D) : 0 ≤ (x + (n : ℝ) • R.realRay Finset.univ) i := by
      have hkN : k i ≤ n := Finset.le_sup (f := k) (Finset.mem_univ i)
      have cast : (k i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkN
      have h := (hk i).trans (mul_le_mul_of_nonneg_right cast (hP i).le)
      change 0 ≤ x i + (n : ℝ) * R.realRay Finset.univ i
      linarith
    have hpV : R.realRay Finset.univ ∈ V := Submodule.subset_span ⟨_, rfl⟩
    have hyV := extract _ ((realSpan H).add_mem hx ((realSpan H).smul_mem _ (R.realMem _))) hnon
    have h := V.sub_mem hyV (V.smul_mem (n : ℝ) hpV)
    simpa only [add_sub_cancel_right] using h

def rationalConeBlend {D r : ℕ} (v : Fin r → Fin D → ℝ) (c : Fin r → ℝ) : Fin D → ℝ :=
  ∑ j, c j • v j

/-- Extend the nested-support cone through the positive ray to a full basis of rational rays. -/
theorem RationalSupportRays.basisCone {D r : ℕ} {H : Submodule ℚ (Fin D → ℚ)}
    [Nonempty (Fin D)] (R : RationalSupportRays H)
    (hrank : Module.finrank ℝ (realSpan H) = r) (hP : ∀ i, 0 < R.realRay Finset.univ i)
    (x : Fin D → ℝ) (hx : x ∈ realSpan H) (hxNonneg : ∀ i, 0 ≤ x i) :
    ∃ (f : Fin r → Finset (Fin D)) (j₀ : Fin r),
      f j₀ = Finset.univ ∧ LinearIndependent ℝ (R.realRay ∘ f) ∧
      Submodule.span ℝ (Set.range (R.realRay ∘ f)) = realSpan H ∧
      ∃ c : Fin r → ℝ, (∀ j, 0 ≤ c j) ∧ rationalConeBlend (R.realRay ∘ f) c = x := by
  classical
  obtain ⟨a, ha, hyNonneg, hs⟩ := peelOrthantRay x (R.realRay Finset.univ) Finset.univ
    Finset.univ_nonempty hxNonneg (by simp) (fun i _ => hP i) (by simp)
  let y := x - a • R.realRay Finset.univ
  have hy : y ∈ realSpan H := (realSpan H).sub_mem hx ((realSpan H).smul_mem _ (R.realMem _))
  obtain ⟨A, hA, hInd, c, hc, hsum⟩ := R.expandOrthant y hy hyNonneg
  obtain ⟨i, _, hi⟩ := Finset.exists_of_ssubset hs
  have hOff (t : Finset (Fin D)) (ht : t ∈ A) : i ∉ t := fun hit => hi (hA t ht hit)
  have hUniv : Finset.univ ∉ A := fun h => hOff _ h (Finset.mem_univ i)
  let B₀ := insert Finset.univ A
  have ind₀ : LinearIndepOn ℝ R.realRay (B₀ : Set (Finset (Fin D))) := by
    rw [show B₀ = insert Finset.univ A from rfl, Finset.coe_insert]
    exact hInd.insert (rayOutsideSpanAtCoordinate R (hP i) hOff)
  obtain ⟨B, _, hB₀B, hBspan, hBInd⟩ :=
    exists_linearIndepOn_extension (t := Set.univ) ind₀ (Set.subset_univ _)
  have hRange : Set.range (fun t : B => R.realRay t.val) = R.realRay '' B := by
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have hSpan : Submodule.span ℝ (Set.range (fun t : B => R.realRay t.val)) = realSpan H := by
    rw [hRange, ← R.span_eq hP]
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_subset_range _ _)
    · apply Submodule.span_le.mpr
      simpa only [Set.image_univ] using hBspan
  letI : Fintype B := Fintype.ofFinite _
  have hCard : Fintype.card B = r := by
    have he := finrank_span_eq_card (show LinearIndependent ℝ (fun t : B => R.realRay t.val) from hBInd)
    rw [hSpan, hrank] at he
    exact he.symm
  let e : Fin r ≃ B := (Fintype.equivFinOfCardEq hCard).symm
  let f (j : Fin r) := (e j).val
  let j₀ := e.symm ⟨Finset.univ, hB₀B (Finset.mem_insert_self _ _)⟩
  have hF : Set.range (R.realRay ∘ f) = Set.range (fun t : B => R.realRay t.val) := by
    ext w
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨e.symm t, ?_⟩
      change R.realRay (e (e.symm t)).val = R.realRay t.val
      rw [e.apply_symm_apply]
  refine ⟨f, j₀, ?_, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply _)
  · exact hBInd.comp e e.injective
  · rwa [hF]
  let d (t : Finset (Fin D)) : ℝ := if t = Finset.univ then a else if t ∈ A then c t else 0
  have hd (t : Finset (Fin D)) : 0 ≤ d t := by
    by_cases ht : t = Finset.univ
    · simpa [d, ht] using ha
    · by_cases ht' : t ∈ A
      · simpa [d, ht, ht'] using hc t ht'
      · simp [d, ht, ht']
  have hdA (t : Finset (Fin D)) (ht : t ∈ A) : d t = c t := by
    have ht' : t ≠ Finset.univ := fun e => hUniv (e ▸ ht)
    simp [d, ht', ht]
  refine ⟨d ∘ f, fun j => hd (f j), ?_⟩
  let Bs := B.toFinite.toFinset
  have sub : B₀ ⊆ Bs := fun t ht => B.toFinite.mem_toFinset.mpr (hB₀B ht)
  change (∑ j, d (f j) • R.realRay (f j)) = x
  calc
    (∑ j, d (f j) • R.realRay (f j)) = ∑ t ∈ Bs, d t • R.realRay t := by
      apply Finset.sum_bij (fun j _ => f j)
      · intro j _
        exact B.toFinite.mem_toFinset.mpr (e j).property
      · intro i _ j _ hij
        exact e.injective (Subtype.val_injective hij)
      · intro t ht
        let b : B := ⟨t, B.toFinite.mem_toFinset.mp ht⟩
        refine ⟨e.symm b, Finset.mem_univ _, ?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply b)
      · intro j _
        rfl
    _ = ∑ t ∈ B₀, d t • R.realRay t := by
      symm
      apply Finset.sum_subset sub
      intro t _ ht
      have htu : t ≠ Finset.univ := fun e => ht (e.symm ▸ Finset.mem_insert_self _ _)
      have htA : t ∉ A := fun h => ht (Finset.mem_insert_of_mem h)
      simp [d, htu, htA]
    _ = x := by
      rw [show B₀ = insert Finset.univ A from rfl, Finset.sum_insert hUniv]
      have htail : ∑ t ∈ A, d t • R.realRay t = ∑ t ∈ A, c t • R.realRay t :=
        Finset.sum_congr rfl fun t ht => congrArg (fun c => c • R.realRay t) (hdA t ht)
      rw [htail, hsum]
      simp only [d, if_pos rfl, y]
      abel

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.AffineChartBasis

-- BEGIN COMPLETE MODULE ComparisonProof.AffineChartPivot
section
                                       

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

theorem rationalConeBlend_range {D r : ℕ} (v : Fin r → Fin D → ℝ) :
    Set.range (rationalConeBlend v) = (Submodule.span ℝ (Set.range v) : Set (Fin D → ℝ)) := by
  ext x
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).symm

noncomputable def pivotConeColumn {D r : ℕ} (b : Fin r → Fin D → ℚ)
    (j₀ : Fin r) (N : ℕ) (j : Fin r) : Fin D → ℚ :=
  if j = j₀ then (N : ℚ) • b j₀ - ∑ k ∈ Finset.univ.erase j₀, b k else b j

def pivotConeCoordinates {r : ℕ} (j₀ : Fin r) (N : ℕ) (x : Fin r → ℝ) (j : Fin r) : ℝ :=
  if j = j₀ then (N : ℝ) * x j₀ else x j - x j₀

noncomputable def pivotConeInverse {r : ℕ} (j₀ : Fin r) (N : ℕ) (x : Fin r → ℝ) (j : Fin r) : ℝ :=
  if j = j₀ then x j₀ / N else x j + x j₀ / N

theorem pivotConeCoordinates_inverse {r : ℕ} (j₀ : Fin r) (N : ℕ) (hN : 0 < N) (x : Fin r → ℝ) :
    pivotConeCoordinates j₀ N (pivotConeInverse j₀ N x) = x := by
  funext j
  by_cases hj : j = j₀
  · subst j
    simp only [pivotConeCoordinates, pivotConeInverse, if_true]
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  · simp [pivotConeCoordinates, pivotConeInverse, hj]

theorem pivotConeCoordinates_injective {r : ℕ} (j₀ : Fin r) (N : ℕ) (hN : 0 < N) :
    Function.Injective (pivotConeCoordinates j₀ N) := by
  intro x y h
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have eq₀ : x j₀ = y j₀ := by
    have he := congrFun h j₀
    simp only [pivotConeCoordinates, if_true] at he
    exact (mul_right_inj' hn).mp he
  funext j
  by_cases hj : j = j₀
  · simpa [hj] using eq₀
  · have he := congrFun h j
    simp only [pivotConeCoordinates, if_neg hj, eq₀] at he
    exact sub_left_inj.mp he

theorem pivotCone_blend {D r : ℕ} (b : Fin r → Fin D → ℚ) (j₀ : Fin r) (N : ℕ)
    (c : Fin r → ℝ) :
    rationalConeBlend (fun j => castRatVector (pivotConeColumn b j₀ N j)) c =
      rationalConeBlend (fun j => castRatVector (b j)) (pivotConeCoordinates j₀ N c) := by
  classical
  funext i
  let value (j : Fin r) : ℝ := (b j i : ℝ)
  let other := Finset.univ.erase j₀
  have hpivot : castRatVector (pivotConeColumn b j₀ N j₀) i =
      (N : ℝ) * value j₀ - ∑ j ∈ other, value j := by
    simp [pivotConeColumn, castRatVector, Finset.sum_apply, Rat.cast_sum, value, other]
  have hOld : (∑ j ∈ other, c j * castRatVector (pivotConeColumn b j₀ N j) i) =
      ∑ j ∈ other, c j * value j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [pivotConeColumn, (Finset.mem_erase.mp hj).1, castRatVector, value]
  have hNew : (∑ j ∈ other, pivotConeCoordinates j₀ N c j * value j) =
      (∑ j ∈ other, c j * value j) - c j₀ * ∑ j ∈ other, value j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp [pivotConeCoordinates, (Finset.mem_erase.mp hj).1, sub_mul]
  simp only [rationalConeBlend, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀)]
  change (∑ j ∈ other, c j * castRatVector (pivotConeColumn b j₀ N j) i) +
    c j₀ * castRatVector (pivotConeColumn b j₀ N j₀) i =
    (∑ j ∈ other, pivotConeCoordinates j₀ N c j * value j) + pivotConeCoordinates j₀ N c j₀ * value j₀
  rw [hOld, hNew, hpivot]
  simp only [pivotConeCoordinates, if_true]
  ring

theorem rationalConeBlend_single {D r : ℕ} (b : Fin r → Fin D → ℝ) (j : Fin r) :
    rationalConeBlend b (Pi.single j 1) = b j := by
  classical
  unfold rationalConeBlend
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Move the pivot within the orthant so the old pivot has strictly positive chart coordinates. -/
theorem exists_positive_pivotCone {D r : ℕ} (b : Fin r → Fin D → ℚ) (j₀ : Fin r)
    (hPos : ∀ i, 0 < b j₀ i) (hB : ∀ j i, 0 ≤ b j i)
    (hInd : LinearIndependent ℝ (fun j => castRatVector (b j))) :
    ∃ w : Fin r → Fin D → ℚ,
      (∀ j i, 0 ≤ w j i) ∧ (∀ i, 0 < w j₀ i) ∧
      LinearIndependent ℝ (fun j => castRatVector (w j)) ∧
      Set.range (rationalConeBlend (fun j => castRatVector (w j))) =
        Set.range (rationalConeBlend (fun j => castRatVector (b j))) ∧
      (∀ c : Fin r → ℝ, (∀ j, 0 ≤ c j) → ∃ c' : Fin r → ℝ, (∀ j, 0 ≤ c' j) ∧
        rationalConeBlend (fun j => castRatVector (w j)) c' =
        rationalConeBlend (fun j => castRatVector (b j)) c) ∧
      ∃ c : Fin r → ℝ, (∀ j, 0 < c j) ∧
        rationalConeBlend (fun j => castRatVector (w j)) c = castRatVector (b j₀) := by
  classical
  let rest (i : Fin D) : ℚ := ∑ j ∈ Finset.univ.erase j₀, b j i
  have large (i : Fin D) : ∃ M : ℕ, rest i + 1 ≤ (M : ℚ) * b j₀ i := by
    obtain ⟨M, hM⟩ := exists_nat_ge ((rest i + 1) / b j₀ i)
    exact ⟨M, (div_le_iff₀ (hPos i)).mp hM⟩
  choose M hM using large
  let N := Finset.univ.sup M + 1
  have hN : 0 < N := Nat.zero_lt_succ _
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  let w := pivotConeColumn b j₀ N
  have hPivot (i : Fin D) : 0 < w j₀ i := by
    have hi : M i ≤ N := (Finset.le_sup (f := M) (Finset.mem_univ i)).trans (Nat.le_succ _)
    have hcast : (M i : ℚ) ≤ (N : ℚ) := by exact_mod_cast hi
    have hp := (hM i).trans (mul_le_mul_of_nonneg_right hcast (hPos i).le)
    change 0 < pivotConeColumn b j₀ N j₀ i
    simp only [pivotConeColumn, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    change 0 < (N : ℚ) * b j₀ i - rest i
    linarith
  refine ⟨w, ?_, hPivot, ?_, ?_, ?_, ?_⟩
  · intro j i
    by_cases h : j = j₀
    · exact (h ▸ hPivot i).le
    · simpa [w, pivotConeColumn, h] using hB j i
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hdep : rationalConeBlend (fun j => castRatVector (b j)) (pivotConeCoordinates j₀ N c) = 0 := by
      rw [← pivotCone_blend]
      exact hc
    have hzero : pivotConeCoordinates j₀ N c = pivotConeCoordinates j₀ N 0 := by
      funext t
      rw [Fintype.linearIndependent_iff.mp hInd _ hdep t]
      by_cases ht : t = j₀ <;> simp [pivotConeCoordinates, ht]
    have e := congrFun (pivotConeCoordinates_injective j₀ N hN hzero) j
    exact e
  · ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨pivotConeCoordinates j₀ N c, (pivotCone_blend b j₀ N c).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨pivotConeInverse j₀ N c, ?_⟩
      rw [show w = pivotConeColumn b j₀ N from rfl, pivotCone_blend, pivotConeCoordinates_inverse j₀ N hN]
  · intro c hc
    refine ⟨pivotConeInverse j₀ N c, ?_, ?_⟩
    · intro j
      by_cases hj : j = j₀
      · simpa [pivotConeInverse, hj] using div_nonneg (hc j₀) hNreal.le
      · simpa [pivotConeInverse, hj] using add_nonneg (hc j) (div_nonneg (hc j₀) hNreal.le)
    · rw [show w = pivotConeColumn b j₀ N from rfl, pivotCone_blend, pivotConeCoordinates_inverse j₀ N hN]
  · let c : Fin r → ℝ := Pi.single j₀ 1
    refine ⟨pivotConeInverse j₀ N c, ?_, ?_⟩
    · intro j
      by_cases hj : j = j₀
      · simp [pivotConeInverse, c, hj, hNreal]
      · simp [pivotConeInverse, c, hj, hNreal]
    · rw [show w = pivotConeColumn b j₀ N from rfl, pivotCone_blend,
        pivotConeCoordinates_inverse j₀ N hN, rationalConeBlend_single]

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.AffineChartPivot

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsRational
section
                                   
                                      
                                              
                                         
                                         

set_option autoImplicit false

open scoped BigOperators DirectSum

namespace HypersmoothCounterexamples.Comparisons

def rationalSite {d : ℕ} (x : Fin d → ℤ) : Fin d → ℚ := fun i => x i

@[simp] theorem rationalSite_zero {d : ℕ} :
    rationalSite (0 : Fin d → ℤ) = 0 := by
  funext i
  simp [rationalSite]

theorem rationalSite_injective (d : ℕ) : Function.Injective (@rationalSite d) := by
  intro x y h
  funext i
  have hi : (x i : ℚ) = (y i : ℚ) := congrFun h i
  exact_mod_cast hi

@[simp] theorem rationalSite_nat_smul {d : ℕ} (N : ℕ) (z : Fin d → ℤ) :
    rationalSite (N • z) = (N : ℚ) • rationalSite z := by
  funext i
  change ((N • z i : ℤ) : ℚ) = (N : ℚ) * (z i : ℚ)
  simp

theorem exists_clearRationalSite {d : ℕ} (x : Fin d → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : Fin d → ℤ, (N : ℚ) • x = rationalSite z := by
  classical
  let N := ∏ i : Fin d, (x i).den
  have hpos : 0 < N := Finset.prod_pos fun i _ => (x i).den_pos
  have hdvd (i : Fin d) : (x i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose k hk using hdvd
  refine ⟨N, hpos, fun i => (x i).num * (k i : ℤ), ?_⟩
  funext i
  change (N : ℚ) * x i = (((x i).num * (k i : ℤ) : ℤ) : ℚ)
  have hden : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast (x i).den_ne_zero
  have hnum : x i * ((x i).den : ℚ) = (x i).num :=
    (eq_div_iff hden).mp (x i).num_div_den.symm
  rw [hk i]
  push_cast
  linear_combination (k i : ℚ) * hnum

noncomputable def rationalExtend {d r : ℕ} (f : (Fin d → ℤ) →+ (Fin r → ℤ)) :
    (Fin d → ℚ) →ₗ[ℚ] (Fin r → ℚ) where
  toFun x i := ∑ j, x j * (f (Pi.single j (1 : ℤ)) i : ℚ)
  map_add' x y := by
    funext i
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [Finset.mul_sum, mul_assoc]

theorem rationalExtend_rationalSite {d r : ℕ} (f : (Fin d → ℤ) →+ (Fin r → ℤ))
    (z : Fin d → ℤ) :
    rationalExtend f (rationalSite z) = rationalSite (f z) := by
  classical
  have hsum : f z = ∑ j : Fin d, z j • f (Pi.single j (1 : ℤ)) := by
    calc
      f z = f (∑ j : Fin d, Pi.single j (z j)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [← map_zsmul]
        congr 1
        funext k
        by_cases h : k = j <;> simp [Pi.single_apply, h]
  funext i
  change (∑ j : Fin d, (z j : ℚ) * (f (Pi.single j (1 : ℤ)) i : ℚ)) = (f z i : ℚ)
  rw [hsum]
  simp [Finset.sum_apply, zsmul_eq_mul]

theorem rationalExtend_surjective {d r : ℕ} (f : (Fin d → ℤ) →+ (Fin r → ℤ))
    (hf : Function.Surjective f) : Function.Surjective (rationalExtend f) := by
  intro y
  obtain ⟨N, hN, z, hz⟩ := exists_clearRationalSite y
  obtain ⟨w, hw⟩ := hf z
  refine ⟨(N : ℚ)⁻¹ • rationalSite w, ?_⟩
  rw [map_smul, rationalExtend_rationalSite, hw, ← hz, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast hN.ne'

/-- The finite torsion factor and the free integral coordinates of a period quotient. -/
structure PeriodLatticeModel (D r : ℕ) (P : AddSubgroup (Fin D → ℤ)) where
  Torsion : Type
  [group : AddCommGroup Torsion]
  [finite : Finite Torsion]
  map : (Fin D → ℤ) →+ (Fin r → ℤ) × Torsion
  surjective : Function.Surjective map
  mem_ker : ∀ z, map z = 0 ↔ z ∈ P

attribute [instance] PeriodLatticeModel.group PeriodLatticeModel.finite

theorem periodLattice_rank_eq {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : periodQuotientRank D P = r := by
  let f : (Fin D → ℤ) →+ (Fin r → ℤ) := (AddMonoidHom.fst _ _).comp L.map
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨w, hw⟩ := L.surjective (z, 0)
    exact ⟨w, congrArg Prod.fst hw⟩
  let W := Submodule.span ℚ (rationalSite '' (P : Set (Fin D → ℤ)))
  have hk : LinearMap.ker (rationalExtend f) = W := by
    apply le_antisymm
    · intro x hx
      obtain ⟨N, hN, z, hNz⟩ := exists_clearRationalSite x
      have hz : f z = 0 := by
        apply rationalSite_injective r
        rw [← rationalExtend_rationalSite, ← hNz, map_smul, rationalSite_zero]
        exact smul_eq_zero_of_right _ (LinearMap.mem_ker.mp hx)
      letI : Fintype L.Torsion := Fintype.ofFinite _
      let M := Fintype.card L.Torsion
      have hM : 0 < M := Fintype.card_pos
      have hMz : M • z ∈ P := by
        apply (L.mem_ker _).mp
        rw [map_nsmul]
        exact Prod.ext (by change M • f z = 0; simp [hz]) card_nsmul_eq_zero
      have hmem : rationalSite (M • z) ∈ W := Submodule.subset_span ⟨M • z, hMz, rfl⟩
      rw [rationalSite_nat_smul, ← hNz, smul_smul] at hmem
      have hnz : (M : ℚ) * (N : ℚ) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hM.ne') (by exact_mod_cast hN.ne')
      have hinv := W.smul_mem (((M : ℚ) * (N : ℚ))⁻¹) hmem
      rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at hinv
    · apply Submodule.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [rationalExtend_rationalSite]
      have hfz : f z = 0 := congrArg Prod.fst ((L.mem_ker z).mpr hz)
      rw [hfz, rationalSite_zero]
  change Module.finrank ℚ ((Fin D → ℚ) ⧸ W) = r
  rw [← hk, (LinearMap.quotKerEquivOfSurjective _
    (rationalExtend_surjective f hsurj)).finrank_eq, Module.finrank_fin_fun]

theorem exists_periodLatticeModel (D : ℕ) (P : AddSubgroup (Fin D → ℤ)) :
    Nonempty (PeriodLatticeModel D (periodQuotientRank D P) P) := by
  classical
  let U := P.toIntSubmodule
  let G := (Fin D → ℤ) ⧸ U
  letI : Module.Finite ℤ (Fin D → ℤ) := Module.Finite.of_basis (Pi.basisFun ℤ (Fin D))
  letI : Module.Finite ℤ G := Module.Finite.of_surjective U.mkQ U.mkQ_surjective
  haveI : AddGroup.FG G := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨r, ι, hι, p, hp, e, ⟨iso⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let F := ⨁ i : ι, ZMod (p i ^ e i)
  letI (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  haveI : Finite F := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let split : G ≃+ (Fin r → ℤ) × F :=
    iso.trans (Finsupp.addEquivFunOnFinite.prodCongr (AddEquiv.refl _))
  let L : PeriodLatticeModel D r P := {
    Torsion := F
    map := split.toAddMonoidHom.comp U.mkQ.toAddMonoidHom
    surjective := split.surjective.comp U.mkQ_surjective
    mem_ker := fun z => by
      change split (U.mkQ z) = 0 ↔ z ∈ P
      rw [← split.map_zero, split.injective.eq_iff, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      rfl }
  rw [periodLattice_rank_eq L]
  exact ⟨L⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsRational

-- BEGIN COMPLETE MODULE ComparisonProof.AffineChartIntegralBasis
section
                                       
                                      

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

theorem integralScale_of_rationalOrthant {D : ℕ} (x : Fin D → ℚ) (hx : ∀ i, 0 ≤ x i) :
    ∃ (n : ℕ) (p : Quadrant D), 0 < n ∧ realSite p = (n : ℝ) • castRatVector x := by
  obtain ⟨n, hn, z, hz⟩ := exists_clearRationalSite x
  refine ⟨n, fun i => (z i).toNat, hn, ?_⟩
  funext i
  have eq := congrFun hz i
  change (n : ℚ) * x i = (z i : ℚ) at eq
  have hp : (0 : ℤ) ≤ z i := by
    have h : (0 : ℚ) ≤ (z i : ℚ) := by
      rw [← eq]
      exact mul_nonneg (Nat.cast_nonneg _) (hx i)
    exact_mod_cast h
  have e : (n : ℝ) * (x i : ℝ) = (z i : ℝ) := by
    exact_mod_cast eq
  have eNat : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg hp
  change ((z i).toNat : ℝ) = (n : ℝ) * (x i : ℝ)
  rw [e]
  exact_mod_cast eNat

theorem integralChart_of_columns {D r : ℕ} (b : Fin r → Fin D → ℚ)
    (hNonneg : ∀ j i, 0 ≤ b j i) :
    ∃ (W : Matrix (Fin D) (Fin r) ℕ) (N : Fin r → ℕ),
      (∀ j, 0 < N j) ∧ (∀ j i, (W i j : ℝ) = (N j : ℝ) * (b j i : ℝ)) ∧
      ∀ c : Fin r → ℝ, realChart W c =
        rationalConeBlend (fun j => castRatVector (b j)) (fun j => (N j : ℝ) * c j) := by
  choose N q hN hq using fun j => integralScale_of_rationalOrthant (b j) (hNonneg j)
  let W : Matrix (Fin D) (Fin r) ℕ := fun i j => q j i
  have hW (j : Fin r) (i : Fin D) : (W i j : ℝ) = (N j : ℝ) * (b j i : ℝ) :=
    congrFun (hq j) i
  refine ⟨W, N, hN, hW, ?_⟩
  intro c
  funext i
  rw [realChart_apply_sum]
  simp only [rationalConeBlend, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castRatVector]
  apply Finset.sum_congr rfl
  intro j _
  rw [hW]
  ring

theorem integralChart_of_basisCone {D r : ℕ} (b : Fin r → Fin D → ℚ) (j₀ : Fin r)
    (hPos : ∀ i, 0 < b j₀ i) (hB : ∀ j i, 0 ≤ b j i)
    (hInd : LinearIndependent ℝ (fun j => castRatVector (b j))) :
    ∃ W : Matrix (Fin D) (Fin r) ℕ,
      Function.Injective (realChart W) ∧
      Set.range (realChart W) = (Submodule.span ℝ (Set.range (fun j => castRatVector (b j))) :
        Set (Fin D → ℝ)) ∧
      (∀ i, ∃ j, 0 < W i j) ∧
      (∀ c : Fin r → ℝ, (∀ j, 0 ≤ c j) → ∃ c' : Fin r → ℝ, (∀ j, 0 ≤ c' j) ∧
        realChart W c' = rationalConeBlend (fun j => castRatVector (b j)) c) ∧
      ∃ c : Fin r → ℝ, (∀ j, 0 < c j) ∧ realChart W c = castRatVector (b j₀) := by
  obtain ⟨w, hwNonneg, hwPos, hwInd, hwRange, hwCover, c₀, hc₀, hc₀repr⟩ :=
    exists_positive_pivotCone b j₀ hPos hB hInd
  obtain ⟨W, N, hN, hW, hre⟩ := integralChart_of_columns w hwNonneg
  have hNReal (j : Fin r) : 0 < (N j : ℝ) := by exact_mod_cast hN j
  have hFunc : Function.Injective (rationalConeBlend (fun j => castRatVector (w j))) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hwInd
  have divide (v : Fin r → ℝ) :
      realChart W (fun j => v j / (N j : ℝ)) =
        rationalConeBlend (fun j => castRatVector (w j)) v := by
    rw [hre]
    congr 1
    funext j
    have ne := (hNReal j).ne'
    field_simp
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h
    rw [hre, hre] at h
    have he := hFunc h
    funext j
    exact (mul_right_inj' (hNReal j).ne').mp (congrFun he j)
  · rw [← rationalConeBlend_range, ← hwRange]
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨fun j => (N j : ℝ) * c j, (hre c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨fun j => c j / (N j : ℝ), divide c⟩
  · intro i
    refine ⟨j₀, ?_⟩
    have h : (0 : ℝ) < (W i j₀ : ℝ) := by
      rw [hW]
      exact mul_pos (hNReal _) (by exact_mod_cast hwPos i)
    exact_mod_cast h
  · intro c hc
    obtain ⟨v, hv, hvrepr⟩ := hwCover c hc
    exact ⟨fun j => v j / (N j : ℝ), fun j => div_nonneg (hv j) (hNReal j).le,
      (divide v).trans hvrepr⟩
  · exact ⟨fun j => c₀ j / (N j : ℝ), fun j => div_pos (hc₀ j) (hNReal j),
      (divide c₀).trans hc₀repr⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.AffineChartIntegralBasis

-- BEGIN COMPLETE MODULE ComparisonProof.AffineChartInteger
section
                                             

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open Filter

namespace HypersmoothCounterexamples.Comparisons

/-- Integral chart coordinates follow by rounding down and selecting a constant bounded remainder. -/
theorem affineChartSubsequence {D r : ℕ} (H : Submodule ℚ (Fin D → ℚ))
    (charts : Finset (Matrix (Fin D) (Fin r) ℕ)) (p : Quadrant D)
    (hRange : ∀ W ∈ charts, Set.range (realChart W) = (realSpan H : Set (Fin D → ℝ)))
    (hCover : ∀ x ∈ realSpan H, (∀ i, 0 ≤ x i) →
      ∃ W ∈ charts, ∃ v : Fin r → ℝ, (∀ j, 0 ≤ v j) ∧ realChart W v = x)
    (hP : ∀ W ∈ charts, ∃ v : Fin r → ℝ, (∀ j, 0 < v j) ∧ realChart W v = realSite p)
    (z : ℕ → Quadrant D)
    (hAffine : ∃ a : Fin D → ℝ, ∀ n, realSite (z n) - a ∈ realSpan H)
    (hGrow : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ i, m ≤ z n i) :
    ∃ W ∈ charts, ∃ (o : Quadrant D) (subseq : ℕ → ℕ) (u : ℕ → Quadrant r),
      StrictMono subseq ∧ (∀ n, z (subseq n) = o + natChart W (u n)) ∧
      (∀ m : ℕ, ∀ᶠ n in atTop, ∀ j, m ≤ u n j) := by
  classical
  have hp : realSite p ∈ realSpan H := by
    obtain ⟨W, hW, _⟩ := hCover 0 (Submodule.zero_mem _) (fun _ => le_rfl)
    obtain ⟨v, _, hv⟩ := hP W hW
    change realSite p ∈ (realSpan H : Set (Fin D → ℝ))
    rw [← hRange W hW]
    exact ⟨v, hv⟩
  obtain ⟨a, ha⟩ := hAffine
  let b := z 0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hGrow (Finset.univ.sup b))
  let z' (n : ℕ) := z (N + n)
  have base (n : ℕ) (i : Fin D) : b i ≤ z' n i :=
    (Finset.le_sup (f := b) (Finset.mem_univ i)).trans (hN (N + n) (Nat.le_add_right _ _) i)
  have grow' (m : ℕ) : ∀ᶠ n in atTop, ∀ i, m ≤ z' n i := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hGrow m)
    exact eventually_atTop.mpr ⟨k, fun n hn => hk _ (by omega)⟩
  obtain ⟨k, hk, hkGrow⟩ := orthantBuffer p b z' base grow'
  let y (n : ℕ) := realSite (z' n) - realSite b - (k n : ℝ) • realSite p
  have hySpan (n : ℕ) : y n ∈ realSpan H := by
    apply Submodule.sub_mem
    · have hh := (realSpan H).sub_mem (ha (N + n)) (ha 0)
      convert hh using 1
      change realSite (z' n) - realSite b = realSite (z (N + n)) - a - (realSite (z 0) - a)
      simp only [z', b]
      abel
    · exact (realSpan H).smul_mem _ hp
  have hyNonneg (n : ℕ) (i : Fin D) : 0 ≤ y n i := by
    have hx : (b i : ℝ) + (k n : ℝ) * (p i : ℝ) ≤ (z' n i : ℝ) := by exact_mod_cast hk n i
    change 0 ≤ (z' n i : ℝ) - (b i : ℝ) - (k n : ℝ) * (p i : ℝ)
    linarith
  choose W hW v hv hrep using fun n => hCover (y n) (hySpan n) (hyNonneg n)
  let family (n : ℕ) : ↥charts := ⟨W n, hW n⟩
  obtain ⟨J, s, hs, hJ⟩ := exists_strictMono_const_fiber family
  have fixed (n : ℕ) : W (s n) = J.val := congrArg Subtype.val (hJ n)
  obtain ⟨pJ, hpJ, hChart⟩ := hP J.val J.property
  let coeff (n : ℕ) := v (s n) + (k (s n) : ℝ) • pJ
  have hcoeff (n : ℕ) (j : Fin r) : 0 ≤ coeff n j := by
    change 0 ≤ v (s n) j + (k (s n) : ℝ) * pJ j
    exact add_nonneg (hv (s n) j) (mul_nonneg (Nat.cast_nonneg _) (hpJ j).le)
  have hrepr (n : ℕ) : realSite (z' (s n)) = realSite b + realChart J.val (coeff n) := by
    have hh := hrep (s n)
    rw [fixed n] at hh
    change realSite (z' (s n)) = realSite b + realChart J.val (v (s n) + (k (s n) : ℝ) • pJ)
    rw [realChart_add, realChart_smul, hChart, hh]
    dsimp only [y]
    abel
  let floorCoeff (n : ℕ) : Quadrant r := fun j => ⌊coeff n j⌋₊
  have floorGrow (m : ℕ) : ∀ᶠ n in atTop, ∀ j, m ≤ floorCoeff n j := by
    have hmb (j : Fin r) : ∃ B : ℕ, (m : ℝ) ≤ (B : ℝ) * pJ j := by
      obtain ⟨B, hB⟩ := exists_nat_ge ((m : ℝ) / pJ j)
      exact ⟨B, (div_le_iff₀ (hpJ j)).mp hB⟩
    choose B hB using hmb
    let bound := Finset.univ.sup B
    have hd : Tendsto (fun n => k (s n)) atTop atTop := hkGrow.comp hs.tendsto_atTop
    filter_upwards [tendsto_atTop.mp hd bound] with n hn
    intro j
    apply Nat.le_floor
    change (m : ℝ) ≤ v (s n) j + (k (s n) : ℝ) * pJ j
    have hBj : B j ≤ bound := Finset.le_sup (f := B) (Finset.mem_univ j)
    have hCast : (B j : ℝ) ≤ (k (s n) : ℝ) := by exact_mod_cast hBj.trans hn
    exact (hB j).trans ((mul_le_mul_of_nonneg_right hCast (hpJ j).le).trans
      (le_add_of_nonneg_left (hv (s n) j)))
  choose o ho hoBound using fun n => floorChartResidue J.val (z' (s n)) b (coeff n) (hcoeff n) (hrepr n)
  let residue (n : ℕ) (i : Fin D) : Fin (b i + (∑ j, J.val i j) + 1) :=
    ⟨o n i, Nat.lt_succ_of_le (hoBound n i)⟩
  obtain ⟨c, t, ht, hc⟩ := exists_strictMono_const_fiber residue
  let origin : Quadrant D := fun i => (c i).val
  let subseq (n : ℕ) := N + s (t n)
  refine ⟨J.val, J.property, origin, subseq, fun n => floorCoeff (t n), ?_, ?_, ?_⟩
  · exact fun _ _ hn => Nat.add_lt_add_left (hs (ht hn)) N
  · intro n
    have hsame : o (t n) = origin := funext fun i => congrArg (fun f => (f i).val) (hc n)
    change z' (s (t n)) = origin + natChart J.val (floorCoeff (t n))
    rw [← hsame]
    exact ho (t n)
  · intro m
    exact ht.tendsto_atTop.eventually (floorGrow m)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.AffineChartInteger

-- BEGIN COMPLETE MODULE ComparisonProof.AffineCharts
section
                                               
                                         

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter

namespace HypersmoothCounterexamples.Comparisons

theorem affineHyperplaneCharts_proof
    (D r : ℕ) (hr : 1 ≤ r) (H : Submodule ℚ (Fin D → ℚ))
    (hRank : Module.finrank ℚ H = r)
    (hPositive : ∃ p : Fin D → ℚ, p ∈ H ∧ ∀ i, 0 < p i) :
    ∃ charts : Finset (Matrix (Fin D) (Fin r) ℕ),
      (∀ W ∈ charts, Function.Injective (realChart W) ∧
        Set.range (realChart W) = (realSpan H : Set (Fin D → ℝ)) ∧
        ∀ i, ∃ j, 0 < W i j) ∧
      (∀ x ∈ realSpan H, (∀ i, 0 ≤ x i) →
        ∃ W ∈ charts, ∃ v : Fin r → ℝ, (∀ j, 0 ≤ v j) ∧ realChart W v = x) ∧
      (∃ p : Quadrant D, (∀ i, 0 < p i) ∧
        ∀ W ∈ charts, ∃ v : Fin r → ℝ, (∀ j, 0 < v j) ∧
          realChart W v = fun i => (p i : ℝ)) ∧
      (∀ z : ℕ → Quadrant D,
        (∃ a : Fin D → ℝ, ∀ n, ((fun i => (z n i : ℝ)) - a) ∈ realSpan H) →
        (∀ m : ℕ, ∀ᶠ n in atTop, ∀ i, m ≤ z n i) →
        ∃ W ∈ charts, ∃ (o : Quadrant D) (subseq : ℕ → ℕ) (u : ℕ → Quadrant r),
          StrictMono subseq ∧ (∀ n, z (subseq n) = o + natChart W (u n)) ∧
          (∀ m : ℕ, ∀ᶠ n in atTop, ∀ j, m ≤ u n j)) := by
  classical
  have hDim := Submodule.finrank_le H
  rw [hRank, Module.finrank_fin_fun] at hDim
  letI : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  let R := makeRationalSupportRays H
  have hP (i : Fin D) : 0 < R.ray Finset.univ i := by
    obtain ⟨q, hq, hPos⟩ := hPositive
    have hx : castRatVector q ∈ realSpan H := Submodule.subset_span ⟨q, hq, rfl⟩
    refine R.positive_of_feasible _ ⟨castRatVector q, hx, ?_, by simp⟩ i (Finset.mem_univ i)
    intro j _
    change (0 : ℝ) < (q j : ℝ)
    exact_mod_cast hPos j
  have hPReal (i : Fin D) : 0 < R.realRay Finset.univ i := by
    change (0 : ℝ) < (R.ray Finset.univ i : ℝ)
    exact_mod_cast hP i
  obtain ⟨Np, p, hNp, hp⟩ := integralScale_of_rationalOrthant _ (fun i => (hP i).le)
  have hpPos (i : Fin D) : 0 < p i := by
    have h := congrFun hp i
    change (p i : ℝ) = (Np : ℝ) * R.realRay Finset.univ i at h
    have hNp' : 0 < (Np : ℝ) := by exact_mod_cast hNp
    have hPos : (0 : ℝ) < (p i : ℝ) := by rw [h]; exact mul_pos hNp' (hPReal i)
    exact_mod_cast hPos
  let keys : Set ((Fin r → Finset (Fin D)) × Fin r) := {s |
    s.1 s.2 = Finset.univ ∧ LinearIndependent ℝ (R.realRay ∘ s.1) ∧
    Submodule.span ℝ (Set.range (R.realRay ∘ s.1)) = realSpan H}
  letI : Fintype keys := Fintype.ofFinite _
  have family (s : keys) :
      ∃ W : Matrix (Fin D) (Fin r) ℕ,
        Function.Injective (realChart W) ∧ Set.range (realChart W) = (realSpan H : Set (Fin D → ℝ)) ∧
        (∀ i, ∃ j, 0 < W i j) ∧
        (∀ c : Fin r → ℝ, (∀ j, 0 ≤ c j) → ∃ c' : Fin r → ℝ, (∀ j, 0 ≤ c' j) ∧
          realChart W c' = rationalConeBlend (R.realRay ∘ s.val.1) c) ∧
        ∃ c : Fin r → ℝ, (∀ j, 0 < c j) ∧ realChart W c = realSite p := by
    obtain ⟨hPivot, hInd, hSpan⟩ := s.property
    obtain ⟨W, hWInj, hRange, hRow, hCov, v, hv, hvEq⟩ :=
      integralChart_of_basisCone (R.ray ∘ s.val.1) s.val.2
        (fun i => by simpa only [Function.comp_apply, hPivot] using hP i)
        (fun j i => R.nonnegative _ i) hInd
    change Set.range (realChart W) = (Submodule.span ℝ (Set.range (R.realRay ∘ s.val.1)) :
      Set (Fin D → ℝ)) at hRange
    rw [hSpan] at hRange
    refine ⟨W, hWInj, hRange, hRow, hCov, (Np : ℝ) • v, ?_, ?_⟩
    · intro j
      change 0 < (Np : ℝ) * v j
      exact mul_pos (by exact_mod_cast hNp) (hv j)
    · rw [realChart_smul, hvEq, hp]
      change (Np : ℝ) • R.realRay (s.val.1 s.val.2) = _
      rw [hPivot]
  choose W hWInj hWRange hWRow hWCover hWP using family
  let charts := Finset.univ.image W
  have hCharts (V : Matrix (Fin D) (Fin r) ℕ) (hV : V ∈ charts) :
      Function.Injective (realChart V) ∧
      Set.range (realChart V) = (realSpan H : Set (Fin D → ℝ)) ∧
      ∀ i, ∃ j, 0 < V i j := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨hWInj s, hWRange s, hWRow s⟩
  have hCover (x : Fin D → ℝ) (hx : x ∈ realSpan H) (hxPos : ∀ i, 0 ≤ x i) :
      ∃ V ∈ charts, ∃ v : Fin r → ℝ, (∀ j, 0 ≤ v j) ∧ realChart V v = x := by
    obtain ⟨f, j, hPiv, hInd, hSpan, c, hc, hrepr⟩ :=
      R.basisCone ((realSpan_finrank H).trans hRank) hPReal x hx hxPos
    let s : keys := ⟨(f, j), hPiv, hInd, hSpan⟩
    obtain ⟨v, hv, hveq⟩ := hWCover s c hc
    exact ⟨W s, Finset.mem_image_of_mem W (Finset.mem_univ s), v, hv, hveq.trans hrepr⟩
  have hPChart (V : Matrix (Fin D) (Fin r) ℕ) (hV : V ∈ charts) :
      ∃ v : Fin r → ℝ, (∀ j, 0 < v j) ∧ realChart V v = realSite p := by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hV
    exact hWP s
  exact ⟨charts, hCharts, hCover, ⟨p, hpPos, hPChart⟩,
    affineChartSubsequence H charts p (fun V hV => (hCharts V hV).2.1) hCover hPChart⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.AffineCharts

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarGeometry
section
                                             

set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem diagonalStart_ge (n : ℕ) : n ≤ diagonalStart n := by
  induction n with
  | zero => omega
  | succ n ih => rw [diagonalStart_succ]; omega

theorem increasing_equal_translation_of_tail {s t : Increasing} {n : ℕ}
    (h : ∀ k, n ≤ k → s.val k = t.val k) :
    ∀ v, planarLabel s (v + (n, 0)) = planarLabel t (v + (n, 0)) := by
  intro v
  apply h
  change n ≤ diagonalStart (v.1 + n + (v.2 + 0)) + (v.2 + 0)
  have h' := diagonalStart_ge (v.1 + n + (v.2 + 0))
  omega

theorem increasing_overlap_translation {s t : Increasing}
    (h : ∀ n j : ℕ, j < n →
      s.val (diagonalStart n + j + 1) = t.val (diagonalStart n + j)) :
    ∀ v, planarLabel s (v + (0, 1)) = planarLabel t (v + (1, 0)) := by
  intro v
  change s.val (diagonalStart ((v.1+0)+(v.2+1))+(v.2+1)) =
    t.val (diagonalStart ((v.1+1)+(v.2+0))+(v.2+0))
  rw [show (v.1+0)+(v.2+1) = v.1+v.2+1 by omega,
    show (v.1+1)+(v.2+0) = v.1+v.2+1 by omega, Nat.add_zero, ← Nat.add_assoc]
  exact h (v.1+v.2+1) v.2 (by omega)

def planarPoint (s : Increasing) : PlanarArrays := ⟨planarLabel s, ⟨s, rfl⟩⟩

@[simp] theorem planarPoint_val (s : Increasing) : (planarPoint s).val = planarLabel s := rfl

theorem continuous_planarLabel : Continuous planarLabel := by
  apply continuous_pi
  intro v
  exact (continuous_apply (siteIndex v)).comp continuous_subtype_val

theorem continuous_planarPoint : Continuous planarPoint :=
  continuous_planarLabel.subtype_mk _

noncomputable def planarRead (x : PlanarArrays) : Increasing :=
  ⟨fun n => x.val (siteEquiv.symm n), by
    obtain ⟨s, hs⟩ := x.property
    have heq : (fun n => x.val (siteEquiv.symm n)) = s.val := by
      rw [← hs]
      funext n
      change s.val (siteEquiv (siteEquiv.symm n)) = s.val n
      rw [Equiv.apply_symm_apply]
    rw [heq]
    exact s.property⟩

theorem continuous_planarRead : Continuous planarRead := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => (continuous_apply (siteEquiv.symm n)).comp continuous_subtype_val

@[simp] theorem planarRead_planarPoint (s : Increasing) : planarRead (planarPoint s) = s := by
  apply Subtype.ext
  funext n
  change s.val (siteEquiv (siteEquiv.symm n)) = s.val n
  rw [Equiv.apply_symm_apply]

@[simp] theorem planarPoint_planarRead (x : PlanarArrays) : planarPoint (planarRead x) = x := by
  apply Subtype.ext
  funext v
  change x.val (siteEquiv.symm (siteEquiv v)) = x.val v
  rw [Equiv.symm_apply_apply]

noncomputable def planarHomeomorph : Increasing ≃ₜ PlanarArrays where
  toEquiv := ⟨planarPoint, planarRead, planarRead_planarPoint, planarPoint_planarRead⟩
  continuous_toFun := continuous_planarPoint
  continuous_invFun := continuous_planarRead

theorem increasingRelation_iff_planarRelation (s t : Increasing) :
    IncreasingRelation s t ↔ PlanarRelation (planarPoint s) (planarPoint t) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,funext h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,congrFun h⟩

theorem planarLabel_free (s : Increasing) : HasFreeTranslates (planarLabel s) := by
  intro a b hab
  apply siteIndex_injective
  apply s.property.injective
  simpa [planarLabel, forward] using congrFun hab (0 : ℕ × ℕ)

theorem continuous_planarShift (a : ℕ × ℕ) : Continuous (planarShift a) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun v => (continuous_apply (v+a)).comp continuous_subtype_val

theorem planarShift_commute (a b : ℕ × ℕ) : Function.Commute (planarShift a) (planarShift b) := by
  intro x
  apply Subtype.ext
  funext v
  change x.val ((v+a)+b) = x.val ((v+b)+a)
  rw [add_right_comm]

theorem commonFuture_equivalence {I A : Type*} [AddCommMonoid I] :
    Equivalence (CommonFuture : (I → A) → (I → A) → Prop) := by
  refine ⟨fun x => ⟨0,0,rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a,b,h⟩
    exact ⟨b,a,h.symm⟩
  · rintro x y z ⟨a,b,hab⟩ ⟨c,d,hcd⟩
    refine ⟨c+a,b+d,funext fun v => ?_⟩
    have h₁ := congrFun hab (v+c)
    have h₂ := congrFun hcd (v+b)
    change x (v+(c+a)) = z (v+(b+d))
    change x ((v+c)+a) = y ((v+c)+b) at h₁
    change y ((v+b)+c) = z ((v+b)+d) at h₂
    rw [← add_assoc, ← add_assoc]
    exact h₁.trans (by simpa only [add_right_comm v b c] using h₂)

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarGeometry

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesTester
section
                                             
                                      
                                       
                                 

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

@[simp] theorem slideGrade_zero {k : ℕ} : slideGrade (0 : Quadrant (k + 1)) = 0 := by
  simp [slideGrade]

theorem slideGrade_add {k : ℕ} (a b : Quadrant (k + 1)) :
    slideGrade (a + b) = slideGrade a + slideGrade b := by
  simp [slideGrade, Finset.sum_add_distrib]

theorem le_slideGrade {k : ℕ} (a : Quadrant (k + 1)) (i : Fin (k + 1)) :
    a i ≤ slideGrade a :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def slideCoordinate {k : ℕ} (j : Fin k) (a : Quadrant (k + 1)) : ℕ × ℕ :=
  (slideGrade a - a j.succ, a j.succ)

theorem slideCoordinate_add {k : ℕ} (j : Fin k) (a b : Quadrant (k + 1)) :
    slideCoordinate j (a + b) = slideCoordinate j a + slideCoordinate j b := by
  apply Prod.ext
  · change slideGrade (a + b) - (a j.succ + b j.succ) =
      (slideGrade a - a j.succ) + (slideGrade b - b j.succ)
    rw [slideGrade_add]
    have ha := le_slideGrade a j.succ
    have hb := le_slideGrade b j.succ
    omega
  · rfl

theorem slideCoordinate_surjective {k : ℕ} (j : Fin k) :
    Function.Surjective (slideCoordinate j) := by
  classical
  rintro ⟨i, q⟩
  let a : Quadrant (k + 1) := Fin.cons i (Pi.single j q)
  have hgrade : slideGrade a = i + q := by
    simp [a, slideGrade, Fin.sum_univ_succ]
  refine ⟨a, Prod.ext ?_ ?_⟩
  · simp [slideCoordinate, hgrade, a]
  · simp [slideCoordinate, a]

def slideName {k : ℕ} (x : TesterSpace k) (a : Quadrant (k + 1)) : ℕ × (Fin k → ℕ) :=
  (slideGrade a, fun j => planarLabel (x j) (slideCoordinate j a))

theorem slideName_observation_injective {k : ℕ} :
    Function.Injective (fun (x : TesterSpace k) (v : Quadrant (k + 1)) =>
      (slideName x v).2) := by
  intro x y h
  funext j
  apply planarLabel_injective
  funext p
  obtain ⟨v, rfl⟩ := slideCoordinate_surjective j p
  exact congrFun (congrFun h v) j

theorem slideName_observation_add {k : ℕ} (x : TesterSpace k) (a v : Quadrant (k + 1)) :
    (slideName x (v + a)).2 = (slideName (testerShift a x) v).2 := by
  funext j
  change planarLabel (x j) (slideCoordinate j (v + a)) =
    planarLabel (increasingShift (slideCoordinate j a) (x j)) (slideCoordinate j v)
  rw [planarLabel_increasingShift, slideCoordinate_add]

noncomputable def testerEncoding {k : ℕ} (x : TesterSpace k) (a : Quadrant (k + 1)) : ℕ :=
  Encodable.encode (slideName x a)

theorem continuous_testerEncoding {k : ℕ} :
    Continuous (testerEncoding (k := k)) := by
  apply continuous_pi
  intro a
  change Continuous (fun x : TesterSpace k => Encodable.encode (slideName x a))
  apply continuous_of_discreteTopology.comp
  apply Continuous.prodMk continuous_const
  apply continuous_pi
  intro j
  exact ((continuous_apply (siteIndex (slideCoordinate j a))).comp continuous_subtype_val).comp
    (continuous_apply j)

theorem testerEncoding_iff {k : ℕ} (x y : TesterSpace k) :
    TesterRel k x y ↔ ShiftRel (k + 1) ℕ (testerEncoding x) (testerEncoding y) := by
  constructor
  · rintro ⟨a, b, hgrade, hshift⟩
    refine ⟨a, b, ?_⟩
    funext v
    change Encodable.encode (slideName x (v + a)) = Encodable.encode (slideName y (v + b))
    congr 1
    apply Prod.ext
    · change slideGrade (v + a) = slideGrade (v + b)
      rw [slideGrade_add, slideGrade_add, hgrade]
    · rw [slideName_observation_add, slideName_observation_add, hshift]
  · rintro ⟨a, b, h⟩
    have he (v : Quadrant (k + 1)) : slideName x (v + a) = slideName y (v + b) :=
      Encodable.encode_injective (congrFun h v)
    refine ⟨a, b, ?_, ?_⟩
    · simpa [slideName] using congrArg Prod.fst (he 0)
    · apply slideName_observation_injective
      funext v
      change (slideName (testerShift a x) v).2 = (slideName (testerShift b y) v).2
      rw [← slideName_observation_add, ← slideName_observation_add]
      exact congrArg Prod.snd (he v)

theorem shellWord_eq_at {x : Increasing} (a b : ℕ) :
    shellWord x (a + b) ⟨b, by omega⟩ = planarLabel x (a, b) := by
  simp [shellWord]

theorem shellWord_strictMono (x : Increasing) (n : ℕ) : StrictMono (shellWord x n) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply x.property
  apply siteIndex_lt_iff.mpr
  right
  exact ⟨by change n - i.val + i.val = n - j.val + j.val; omega, h⟩

theorem positiveSlide_testerRel {k N : ℕ} {j : Fin k} {x y : TesterSpace k}
    (h : positiveSlide N j x y) : TesterRel k x y := by
  classical
  let a : Quadrant (k + 1) := Fin.cons N (Pi.single j 1)
  let b : Quadrant (k + 1) := Fin.cons (N + 1) (fun _ => 0)
  have hga : slideGrade a = N + 1 := by simp [slideGrade, a, Fin.sum_univ_succ]
  have hgb : slideGrade b = N + 1 := by simp [slideGrade, b, Fin.sum_univ_succ]
  refine ⟨a, b, hga.trans hgb.symm, ?_⟩
  funext i
  apply planarLabel_injective
  funext p
  change planarLabel (increasingShift (slideCoordinate i a) (x i)) p =
    planarLabel (increasingShift (slideCoordinate i b) (y i)) p
  rw [planarLabel_increasingShift, planarLabel_increasingShift]
  have hcb : slideCoordinate i b = (N + 1, 0) := by simp [slideCoordinate, b, hgb]
  by_cases hi : i = j
  · subst i
    have hca : slideCoordinate j a = (N, 1) := by simp [slideCoordinate, a, hga]
    rw [hca, hcb]
    obtain ⟨s, t⟩ := p
    let n := s + t + (N + 1)
    have hq : t < n := by dsimp [n]; omega
    have hn : N ≤ n := by dsimp [n]; omega
    have hh := h.2.2 n hn (⟨t, hq⟩ : Fin n)
    change planarLabel (x j) (s + N, t + 1) = planarLabel (y j) (s + (N + 1), t)
    unfold shellWord at hh
    change planarLabel (x j) (n - (t + 1), t + 1) =
      planarLabel (y j) (n - t, t) at hh
    rw [show n - (t + 1) = s + N by dsimp [n]; omega,
      show n - t = s + (N + 1) by dsimp [n]; omega] at hh
    exact hh
  · have hca : slideCoordinate i a = (N + 1, 0) := by
      simp [slideCoordinate, a, hga, Pi.single_eq_of_ne hi]
    rw [hca, hcb, h.2.1 i hi]

theorem measurable_testerEncoding {k : ℕ} :
    Measurable (testerEncoding (k := k)) := by
  apply measurable_pi_lambda
  intro a
  change Measurable (fun x : TesterSpace k => Encodable.encode (slideName x a))
  apply (measurable_of_countable (Encodable.encode : (ℕ × (Fin k → ℕ)) → ℕ)).comp
  apply Measurable.prodMk measurable_const
  apply measurable_pi_lambda
  intro j
  exact ((measurable_pi_apply (siteIndex (slideCoordinate j a))).comp measurable_subtype_coe).comp
    (measurable_pi_apply j)

theorem tester_borelReduction (k : ℕ) : BorelReducible (TesterRel k) (ShiftRel (k + 1) ℕ) :=
  ⟨testerEncoding, measurable_testerEncoding, testerEncoding_iff⟩

theorem tester_continuous_reduction_and_slides_proof (k : ℕ) (_hk : 1 ≤ k) :
    (∃ f : TesterSpace k → Quadrant (k + 1) → ℕ, Continuous f ∧
      ∀ x y, TesterRel k x y ↔ ShiftRel (k + 1) ℕ (f x) (f y)) ∧
    (∀ (j : Fin k) (x y : TesterSpace k), positiveSlide 0 j x y → TesterRel k x y) :=
  ⟨⟨testerEncoding, continuous_testerEncoding, testerEncoding_iff⟩,
    fun _ _ _ => positiveSlide_testerRel⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesTester

-- BEGIN COMPLETE MODULE HypersmoothProof.RamseyBasics
section
                                             
                           
                                         
                                   

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

/-- The infinite extensions of a finite stem, with all remaining entries in a reservoir. -/
def ramseyNeighborhood (a : Finset ℕ) (L : Set ℕ) : Set Increasing :=
  {x | (a : Set ℕ) ⊆ range x.val ∧ range x.val ⊆ (a : Set ℕ) ∪ L}

def Above (a : Finset ℕ) (L : Set ℕ) : Prop :=
  ∀ i ∈ a, ∀ j ∈ L, i < j

theorem Above.mono {a : Finset ℕ} {L M : Set ℕ} (ha : Above a L) (h : M ⊆ L) :
    Above a M :=
  fun i hi j hj => ha i hi j (h hj)

theorem ramseyNeighborhood_mono (a : Finset ℕ) {L M : Set ℕ} (h : M ⊆ L) :
    ramseyNeighborhood a M ⊆ ramseyNeighborhood a L :=
  fun _ hx => ⟨hx.1, hx.2.trans (union_subset_union_right _ h)⟩

noncomputable def enumerateIncreasing (L : Set ℕ) (hL : L.Infinite) : Increasing :=
  ⟨Nat.nth (· ∈ L), Nat.nth_strictMono hL⟩

@[simp] theorem range_enumerateIncreasing (L : Set ℕ) (hL : L.Infinite) :
    range (enumerateIncreasing L hL).val = L := Nat.range_nth_of_infinite hL

theorem infinite_range_increasing (x : Increasing) : (range x.val).Infinite :=
  infinite_range_of_injective x.property.injective

theorem ramseyNeighborhood_nonempty (a : Finset ℕ) {L : Set ℕ} (hL : L.Infinite) :
    (ramseyNeighborhood a L).Nonempty := by
  let x := enumerateIncreasing ((a : Set ℕ) ∪ L) (hL.mono subset_union_right)
  refine ⟨x, ?_⟩
  change (a : Set ℕ) ⊆ range x.val ∧ range x.val ⊆ (a : Set ℕ) ∪ L
  simp [x, subset_union_left]

theorem tail_infinite {L : Set ℕ} (hL : L.Infinite) (n : ℕ) :
    (L ∩ Ioi n).Infinite := by
  have h := hL.diff (finite_Iic (a := n))
  convert h using 1
  ext k
  simp [not_le]

/-- Finite simultaneous thinning for properties stable under shrinking the reservoir. -/
theorem thin_finset {α : Type*} (A : Finset α) (P : α → Set ℕ → Prop)
    (hmono : ∀ a L M, M ⊆ L → P a L → P a M)
    (L : Set ℕ) (hL : L.Infinite)
    (hthin : ∀ a ∈ A, ∀ R ⊆ L, R.Infinite →
      ∃ M ⊆ R, M.Infinite ∧ P a M) :
    ∃ M ⊆ L, M.Infinite ∧ ∀ a ∈ A, P a M := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨L, subset_rfl, hL, by simp⟩
  | @insert a A _ ih =>
    obtain ⟨R, hRL, hR, hP⟩ := ih (fun b hb => hthin b (Finset.mem_insert_of_mem hb))
    obtain ⟨M, hMR, hM, hPa⟩ := hthin a (Finset.mem_insert_self a A) R hRL hR
    refine ⟨M, hMR.trans hRL, hM, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hPa
    · exact hmono b R M hMR (hP b hb)

structure RamseyStage (L : Set ℕ) where
  stem : Finset ℕ
  pool : Set ℕ
  subset_base : pool ⊆ L
  infinite_pool : pool.Infinite
  stem_below : Above stem pool

/-- Fusion with finitely many selected points and an infinite tail. -/
theorem ramsey_fusion (L : Set ℕ) (hL : L.Infinite)
    (P : ℕ → Finset ℕ → Set ℕ → Prop)
    (hmono : ∀ n a R T, T ⊆ R → P n a R → P n a T)
    (hthin : ∀ n (s : RamseyStage L), ∃ R ⊆ s.pool, R.Infinite ∧ P n s.stem R) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n, P n ((Finset.range n).image m) (m '' Ici n) := by
  classical
  let r (n : ℕ) (s : RamseyStage L) := (hthin n s).choose
  have hr (n : ℕ) (s : RamseyStage L) :
      r n s ⊆ s.pool ∧ (r n s).Infinite ∧ P n s.stem (r n s) :=
    (hthin n s).choose_spec
  let p (n : ℕ) (s : RamseyStage L) := (hr n s).2.1.nonempty.choose
  have hp (n : ℕ) (s : RamseyStage L) : p n s ∈ r n s :=
    (hr n s).2.1.nonempty.choose_spec
  let next (n : ℕ) (s : RamseyStage L) : RamseyStage L :=
    { stem := insert (p n s) s.stem
      pool := r n s ∩ Ioi (p n s)
      subset_base := fun _ hj => s.subset_base ((hr n s).1 hj.1)
      infinite_pool := tail_infinite (hr n s).2.1 _
      stem_below := fun i hi _ hj => by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hj.2
        · exact s.stem_below i hi _ ((hr n s).1 hj.1) }
  let S : ℕ → RamseyStage L := fun n => Nat.rec
    { stem := ∅, pool := L, subset_base := subset_rfl, infinite_pool := hL,
      stem_below := by simp [Above] } next n
  let m (n : ℕ) := p n (S n)
  have hpool (n : ℕ) : (S (n + 1)).pool = r n (S n) ∩ Ioi (m n) := rfl
  have hsub (n : ℕ) : (S (n + 1)).pool ⊆ (S n).pool :=
    fun _ hj => (hr n (S n)).1 hj.1
  have hanti : Antitone (fun n => (S n).pool) :=
    antitone_nat_of_succ_le hsub
  have hm (n : ℕ) : m n ∈ (S n).pool := (hr n (S n)).1 (hp n (S n))
  have hstem (n : ℕ) : (S n).stem = (Finset.range n).image m := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      change insert (m n) (S n).stem = _
      rw [ih]
      ext i
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨n, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        obtain h | h : j = n ∨ j < n := by omega
        · exact Or.inl (congrArg m h)
        · exact Or.inr ⟨j, h, rfl⟩
  refine ⟨m, ?_, ?_, fun n => ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    have hh := hm (n + 1)
    rw [hpool] at hh
    exact hh.2
  · rintro _ ⟨n, rfl⟩
    exact (S n).subset_base (hm n)
  · rw [← hstem]
    apply hmono _ _ _ _ _ (hr n (S n)).2.2
    rintro _ ⟨j, hj, rfl⟩
    by_cases h : j = n
    · subst j
      exact hp n (S n)
    · have hj' : n + 1 ≤ j := by
        change n ≤ j at hj
        omega
      have hh := hanti hj' (hm j)
      change m j ∈ (S (n + 1)).pool at hh
      rw [hpool] at hh
      exact hh.1

/-- Settle a finite range of tests before each successive fusion point is chosen. -/
theorem ramsey_fusion_all_stems (L : Set ℕ) (hL : L.Infinite) (s : Finset ℕ)
    (Q : ℕ → Finset ℕ → Set ℕ → Prop)
    (hmono : ∀ n a R T, T ⊆ R → Q n a R → Q n a T)
    (hthin : ∀ n a R, R ⊆ L → R.Infinite → Above a R →
      ∃ T ⊆ R, T.Infinite ∧ Q n a T)
    (hs : Above s L) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n (a : Finset ℕ), a ⊆ (Finset.range n).image m → Q n (s ∪ a) (m '' Ici n) := by
  classical
  let P (n : ℕ) (a : Finset ℕ) (R : Set ℕ) := ∀ b ⊆ a, Q n (s ∪ b) R
  apply ramsey_fusion L hL P
  · intro n a R T hRT hR b hb
    exact hmono _ _ _ _ hRT (hR b hb)
  · intro n t
    obtain ⟨T, hTR, hT, hQ⟩ := thin_finset t.stem.powerset (fun b R => Q n (s ∪ b) R)
      (fun b R T h => hmono n (s ∪ b) R T h) t.pool t.infinite_pool (by
        intro b hb R hR hRi
        apply hthin n (s ∪ b) R (hR.trans t.subset_base) hRi
        intro i hi j hj
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hs i hi j (t.subset_base (hR hj))
        · exact t.stem_below i ((Finset.mem_powerset.mp hb) hi) j (hR hj))
    exact ⟨T, hTR, hT, fun b hb => hQ b (Finset.mem_powerset.mpr hb)⟩

theorem image_Ici_infinite {m : ℕ → ℕ} (hm : StrictMono m) (n : ℕ) :
    (m '' Ici n).Infinite := by
  apply (infinite_range_of_injective (hm.comp
    (show StrictMono (fun k : ℕ => n + k) from fun _ _ h => Nat.add_lt_add_left h _)).injective).mono
  rintro _ ⟨i, rfl⟩
  exact ⟨n + i, by simp, rfl⟩

theorem ramsey_invariant_fusion (L : Set ℕ) (hL : L.Infinite)
    (P : Finset ℕ → Set ℕ → Prop) (hinit : P ∅ L)
    (hmono : ∀ a R T, T ⊆ R → P a R → P a T)
    (hstep : ∀ a R, R ⊆ L → R.Infinite → Above a R → P a R →
      ∃ i ∈ R, ∃ T ⊆ R ∩ Ioi i, T.Infinite ∧ P (insert i a) T) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ range m ⊆ L ∧
      ∀ n, P ((Finset.range n).image m) (m '' Ici n) := by
  classical
  let State := {s : RamseyStage L // P s.stem s.pool}
  let s0 : State := ⟨{ stem := ∅, pool := L, subset_base := subset_rfl, infinite_pool := hL,
                        stem_below := by simp [Above] }, hinit⟩
  have advance (s : State) := hstep _ _ s.val.subset_base s.val.infinite_pool s.val.stem_below s.prop
  let p (s : State) := (advance s).choose
  have hp (s : State) : p s ∈ s.val.pool :=
    (advance s).choose_spec.1
  let r (s : State) := (advance s).choose_spec.2.choose
  have hr (s : State) : r s ⊆ s.val.pool ∩ Ioi (p s) ∧ (r s).Infinite ∧
      P (insert (p s) s.val.stem) (r s) :=
    (advance s).choose_spec.2.choose_spec
  let next (s : State) : State :=
    ⟨{ stem := insert (p s) s.val.stem
       pool := r s
       subset_base := fun _ hj => s.val.subset_base ((hr s).1 hj).1
       infinite_pool := (hr s).2.1
       stem_below := fun i hi _ hj => by
         rcases Finset.mem_insert.mp hi with rfl | hi
         · exact ((hr s).1 hj).2
         · exact s.val.stem_below i hi _ ((hr s).1 hj).1 }, (hr s).2.2⟩
  let S (n : ℕ) := next^[n] s0
  let m (n : ℕ) := p (S n)
  have hnext (n : ℕ) : S (n + 1) = next (S n) := Function.iterate_succ_apply' _ _ _
  have hpool (n : ℕ) : (S (n + 1)).val.pool = r (S n) := by rw [hnext]
  have hsub (n : ℕ) : (S (n + 1)).val.pool ⊆ (S n).val.pool := by
    rw [hpool]
    exact fun _ hj => ((hr (S n)).1 hj).1
  have hanti : Antitone (fun n => (S n).val.pool) := antitone_nat_of_succ_le hsub
  have hstem (n : ℕ) : (S n).val.stem = (Finset.range n).image m := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hnext]
      change insert (m n) (S n).val.stem = _
      rw [ih]
      ext i
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨n, by omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases heq : j = n
        · exact Or.inl (congrArg m heq)
        · exact Or.inr ⟨j, by omega, rfl⟩
  refine ⟨m, strictMono_nat_of_lt_succ (fun n => ?_), ?_, fun n => ?_⟩
  · have hh := hp (S (n + 1))
    rw [hpool] at hh
    exact ((hr (S n)).1 hh).2
  · rintro _ ⟨n, rfl⟩
    exact (S n).val.subset_base (hp _)
  · rw [← hstem]
    apply hmono _ _ _ _ (S n).prop
    rintro _ ⟨j, hj, rfl⟩
    exact hanti hj (hp (S j))

theorem strictMono_agree_of_range_below {x y : Increasing} {B : ℕ}
    (h : ∀ i < B, i ∈ range x.val ↔ i ∈ range y.val) :
    ∀ k, x.val k < B → y.val k = x.val k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm := (h (y.val k) (hlt.trans hk)).mpr (mem_range_self k)
      obtain ⟨j, hj⟩ := hm
      have hjk : j < k := x.property.lt_iff_lt.mp (hj ▸ hlt)
      have hey : y.val j = x.val j := ih j hjk ((x.property hjk).trans hk)
      exact (ne_of_lt hjk) (y.property.injective (hey.trans hj))
    · have hm := (h (x.val k) hk).mp (mem_range_self k)
      obtain ⟨j, hj⟩ := hm
      have hjk : j < k := y.property.lt_iff_lt.mp (hj ▸ hlt)
      have hey : y.val j = x.val j := ih j hjk ((x.property hjk).trans hk)
      exact (ne_of_lt hjk) (x.property.injective (hey.symm.trans hj))

/-- A finite cut of a fused reservoir fixes every selected label below that cut. -/
theorem ramsey_neighborhood_cut {s : Finset ℕ} {m : ℕ → ℕ} (hm : StrictMono m)
    {x : Increasing} (hx : x ∈ ramseyNeighborhood s (range m)) (n : ℕ) :
    ∃ a ⊆ (Finset.range n).image m,
      x ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n) ∧
      ∀ y ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n),
        ∀ k, x.val k < m n → y.val k = x.val k := by
  classical
  let a := ((Finset.range n).image m).filter (· ∈ range x.val)
  refine ⟨a, Finset.filter_subset _ _, ?_, ?_⟩
  · constructor
    · intro i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hx.1 hi
      · exact (Finset.mem_filter.mp hi).2
    · intro i hi
      rcases hx.2 hi with hi | ⟨j, rfl⟩
      · exact Or.inl (Finset.mem_union_left _ hi)
      · by_cases hj : j < n
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, hi⟩))
        · exact Or.inr ⟨j, Nat.le_of_not_lt hj, rfl⟩
  · intro y hy
    apply strictMono_agree_of_range_below
    intro i hi
    constructor
    · intro hxi
      apply hy.1
      rcases hx.2 hxi with hsi | ⟨j, rfl⟩
      · exact Finset.mem_union_left _ hsi
      · have hj := hm.lt_iff_lt.mp hi
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, hxi⟩)
    · intro hyi
      rcases hy.2 hyi with hui | ⟨j, hj, rfl⟩
      · rcases Finset.mem_union.mp hui with hsi | hai
        · exact hx.1 hsi
        · exact (Finset.mem_filter.mp hai).2
      · exact ((not_lt_of_ge (hm.monotone hj)) hi).elim

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.RamseyBasics

-- BEGIN COMPLETE MODULE HypersmoothProof.GalvinPrikry
section
                                    

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

def CompletelyRamsey (C : Set Increasing) : Prop :=
  ∀ (s : Finset ℕ) (L : Set ℕ), L.Infinite → Above s L →
    ∃ M ⊆ L, M.Infinite ∧
      (ramseyNeighborhood s M ⊆ C ∨ ramseyNeighborhood s M ⊆ Cᶜ)

def Rejects (C : Set Increasing) (s : Finset ℕ) (L : Set ℕ) : Prop :=
  ∀ M ⊆ L, M.Infinite → ¬ ramseyNeighborhood s M ⊆ C

theorem Rejects.mono {C : Set Increasing} {s : Finset ℕ} {L M : Set ℕ}
    (hr : Rejects C s L) (hML : M ⊆ L) : Rejects C s M :=
  fun T hTM => hr T (hTM.trans hML)

theorem resolve_accept_or_reject (C : Set Increasing) (s : Finset ℕ) (L : Set ℕ)
    (hL : L.Infinite) :
    ∃ M ⊆ L, M.Infinite ∧ (ramseyNeighborhood s M ⊆ C ∨ Rejects C s M) := by
  classical
  by_cases hr : Rejects C s L
  · exact ⟨L, subset_rfl, hL, Or.inr hr⟩
  · simp only [Rejects, not_forall, not_not, exists_prop] at hr
    obtain ⟨M, hML, hM, ha⟩ := hr
    exact ⟨M, hML, hM, Or.inl ha⟩

/-- Rejection propagates to each one-point extension on a common thinned tail. -/
theorem reject_successors {C : Set Increasing} {s : Finset ℕ} {L : Set ℕ}
    (hL : L.Infinite) (hr : Rejects C s L) :
    ∃ M ⊆ L, M.Infinite ∧ ∀ i ∈ M, Rejects C (insert i s) (M ∩ Ioi i) := by
  classical
  let P (n : ℕ) (a : Finset ℕ) (R : Set ℕ) :=
    ∀ i ∈ a, ramseyNeighborhood (insert i s) R ⊆ C ∨ Rejects C (insert i s) R
  obtain ⟨m, hm, hmL, hp⟩ := ramsey_fusion L hL P
    (fun n a R T h hR i hi => (hR i hi).imp
      (fun ha => (ramseyNeighborhood_mono _ h).trans ha) (fun hr => hr.mono h)) (by
    intro n t
    exact thin_finset t.stem
      (fun i R => ramseyNeighborhood (insert i s) R ⊆ C ∨ Rejects C (insert i s) R)
      (fun i R T h hh => hh.imp
        (fun ha => (ramseyNeighborhood_mono _ h).trans ha) (fun hr => hr.mono h))
      t.pool t.infinite_pool (fun i _ R _ hR => resolve_accept_or_reject C (insert i s) R hR))
  have hdecision (j : ℕ) :
      ramseyNeighborhood (insert (m j) s) (m '' Ici (j + 1)) ⊆ C ∨
      Rejects C (insert (m j) s) (m '' Ici (j + 1)) :=
    hp (j + 1) (m j) (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩)
  let A := {j | ramseyNeighborhood (insert (m j) s) (m '' Ici (j + 1)) ⊆ C}
  have hA : A.Finite := by
    by_contra hA
    have hAi : A.Infinite := hA
    apply hr (m '' A) (image_subset_range _ _ |>.trans hmL) (hAi.image hm.injective.injOn)
    intro x hx
    have hex : ∃ i, i ∈ range x.val ∧ i ∉ s := by
      by_contra hh
      apply infinite_range_increasing x
      apply (s.finite_toSet).subset
      intro z hz
      by_contra hs
      exact hh ⟨z, hz, hs⟩
    let i := Nat.find hex
    have hi : i ∈ range x.val ∧ i ∉ s := Nat.find_spec hex
    obtain ⟨j, hj, hij⟩ : i ∈ m '' A := (hx.2 hi.1).resolve_left hi.2
    apply hj
    constructor
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact hij ▸ hi.1
      · exact hx.1 hvs
    · intro v hv
      by_cases hs : v ∈ s
      · exact Or.inl (Finset.mem_insert_of_mem hs)
      · obtain ⟨k, hk, rfl⟩ : v ∈ m '' A := (hx.2 hv).resolve_left hs
        have hle : i ≤ m k := Nat.find_min' hex ⟨hv, hs⟩
        rw [← hij] at hle
        by_cases hjk : j = k
        · subst k
          exact Or.inl (Finset.mem_insert_self _ _)
        · have hlt : j < k := by
            have hjle := hm.le_iff_le.mp hle
            omega
          exact Or.inr ⟨k, hlt, rfl⟩
  have hAc : Aᶜ.Infinite := by
    have he : univ \ A = Aᶜ := by ext i; simp
    rw [← he]
    exact infinite_univ.diff hA
  refine ⟨m '' Aᶜ, (image_subset_range _ _).trans hmL,
    hAc.image hm.injective.injOn, ?_⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hjr := (hdecision j).resolve_left hj
  apply hjr.mono
  rintro k ⟨⟨l, _, rfl⟩, hlt⟩
  exact ⟨l, hm.lt_iff_lt.mp hlt, rfl⟩

theorem increasing_open_prefix {C : Set Increasing} (hC : IsOpen C) {x : Increasing}
    (hx : x ∈ C) :
    ∃ n : ℕ, ∀ y : Increasing, (∀ k < n, y.val k = x.val k) → y ∈ C := by
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hC
  obtain ⟨W, ⟨z, n, rfl⟩, hxW, hWU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open hx hU
  exact ⟨n, fun y hy => hWU (PiNat.mem_cylinder_iff.mpr (fun k hk =>
    (hy k hk).trans (PiNat.mem_cylinder_iff.mp hxW k hk)))⟩

theorem completelyRamsey_of_isOpen {C : Set Increasing} (hC : IsOpen C) :
    CompletelyRamsey C := by
  classical
  intro s L hL hsL
  obtain ⟨R, hRL, hR, hRdec⟩ := resolve_accept_or_reject C s L hL
  rcases hRdec with hacc | hrej
  · exact ⟨R, hRL, hR, Or.inl hacc⟩
  let P (a : Finset ℕ) (M : Set ℕ) := ∀ b ⊆ a, Rejects C (s ∪ b) M
  obtain ⟨m, hm, hmR, hp⟩ := ramsey_invariant_fusion R hR P
    (by simpa [P] using hrej)
    (fun a M T hM hP b hb => (hP b hb).mono hM) (by
    intro a M hMR hM _ hP
    let Q (b : Finset ℕ) (T : Set ℕ) :=
      ∀ i ∈ T, Rejects C (insert i (s ∪ b)) (T ∩ Ioi i)
    obtain ⟨T, hTM, hT, hQ⟩ := thin_finset a.powerset Q
      (fun b R T h hh i hi => (hh i (h hi)).mono (inter_subset_inter_left _ h))
      M hM (by
        intro b hb T hTM hT
        exact reject_successors hT ((hP b (Finset.mem_powerset.mp hb)).mono hTM))
    obtain ⟨i, hi⟩ := hT.nonempty
    refine ⟨i, hTM hi, T ∩ Ioi i, inter_subset_inter_left _ hTM,
      tail_infinite hT i, fun b hb => ?_⟩
    by_cases hib : i ∈ b
    · have herase : b.erase i ⊆ a := by
        intro j hj
        have hh := Finset.mem_erase.mp hj
        exact (Finset.mem_insert.mp (hb hh.2)).resolve_left hh.1
      have hq := hQ (b.erase i) (Finset.mem_powerset.mpr herase) i hi
      have he : insert i (s ∪ b.erase i) = s ∪ b := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
        by_cases hj : j = i
        · subst j; simp [hib]
        · simp [hj]
      exact he ▸ hq
    · have hba : b ⊆ a := fun j hj =>
        (Finset.mem_insert.mp (hb hj)).resolve_left (fun he => hib (he ▸ hj))
      exact (hP b hba).mono (inter_subset_left.trans hTM))
  refine ⟨range m, hmR.trans hRL, infinite_range_of_injective hm.injective, Or.inr ?_⟩
  intro x hx hxC
  obtain ⟨n, hn⟩ := increasing_open_prefix hC hxC
  have hex : ∃ j, x.val n < m j := by
    have hge : ∀ i, i ≤ m i := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
        have hlt : m i < m (i + 1) := hm (Nat.lt_succ_self i)
        change i + 1 ≤ m (i + 1)
        omega
    exact ⟨x.val n + 1, by have := hge (x.val n + 1); omega⟩
  obtain ⟨j, hj⟩ := hex
  obtain ⟨a, ha, hxa, hh⟩ := ramsey_neighborhood_cut hm hx j
  apply hp j a ha (m '' Ici j) subset_rfl (image_Ici_infinite hm j)
  intro y hy
  exact hn y (fun k hk => hh y hy k ((x.property hk).trans hj))

theorem CompletelyRamsey.compl {C : Set Increasing} (hC : CompletelyRamsey C) :
    CompletelyRamsey Cᶜ := by
  intro s L hL hsL
  obtain ⟨M, hML, hM, h⟩ := hC s L hL hsL
  exact ⟨M, hML, hM, by simpa only [compl_compl] using h.symm⟩

theorem increasing_index_le (x : Increasing) (k : ℕ) : k ≤ x.val k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : x.val k < x.val (k + 1) := x.property (Nat.lt_succ_self k)
    change k + 1 ≤ x.val (k + 1)
    omega

theorem range_below_of_prefix {x y : Increasing} {B i : ℕ}
    (h : ∀ k < B, y.val k = x.val k) (hi : i < B) :
    i ∈ range y.val ↔ i ∈ range x.val := by
  constructor
  · rintro ⟨k, hk⟩
    have hkle := increasing_index_le y k
    rw [hk] at hkle
    exact ⟨k, (h k (hkle.trans_lt hi)).symm.trans hk⟩
  · rintro ⟨k, hk⟩
    have hkle := increasing_index_le x k
    rw [hk] at hkle
    exact ⟨k, (h k (hkle.trans_lt hi)).trans hk⟩

theorem ramsey_cut_transfer {s a : Finset ℕ} {m : ℕ → ℕ} {n : ℕ}
    (hm : StrictMono m) (ha : a ⊆ (Finset.range n).image m)
    {x y : Increasing} (hx : x ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n))
    (hy : y ∈ ramseyNeighborhood s (range m))
    (h : ∀ k < m n, y.val k = x.val k) :
    y ∈ ramseyNeighborhood (s ∪ a) (m '' Ici n) := by
  constructor
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hy.1 hi
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (ha hi)
      apply (range_below_of_prefix h (hm (Finset.mem_range.mp hj))).mpr
      exact hx.1 (Finset.mem_union_right _ hi)
  · intro i hi
    rcases hy.2 hi with hsi | ⟨j, rfl⟩
    · exact Or.inl (Finset.mem_union_left _ hsi)
    · by_cases hj : j < n
      · rcases hx.2 ((range_below_of_prefix h (hm hj)).mp hi) with hs | ⟨k, hk, he⟩
        · exact Or.inl hs
        · have hh : k = j := hm.injective he
          subst k
          exact (not_lt_of_ge hk hj).elim
      · exact Or.inr ⟨j, Nat.le_of_not_lt hj, rfl⟩

/-- One fusion makes each of countably many completely Ramsey sets depend on a finite cut. -/
theorem ramsey_read_sets (C : ℕ → Set Increasing) (hC : ∀ n, CompletelyRamsey (C n))
    (s : Finset ℕ) (L : Set ℕ) (hL : L.Infinite) (hs : Above s L) :
    ∃ M ⊆ L, M.Infinite ∧
      ∀ n, ∃ len : ℕ, ∀ x ∈ ramseyNeighborhood s M, ∀ y ∈ ramseyNeighborhood s M,
        (∀ k < len, y.val k = x.val k) → (x ∈ C n ↔ y ∈ C n) := by
  let Q (n : ℕ) (a : Finset ℕ) (R : Set ℕ) :=
    ramseyNeighborhood a R ⊆ C n ∨ ramseyNeighborhood a R ⊆ (C n)ᶜ
  obtain ⟨m, hm, hmL, hp⟩ := ramsey_fusion_all_stems L hL s Q
    (fun n a R T h hh => hh.imp (fun hc => (ramseyNeighborhood_mono _ h).trans hc)
      (fun hc => (ramseyNeighborhood_mono _ h).trans hc))
    (fun n a R _ hR ha => hC n a R hR ha) hs
  refine ⟨range m, hmL, infinite_range_of_injective hm.injective, fun n => ⟨m n, ?_⟩⟩
  intro x hx y hy h
  obtain ⟨a, ha, hxa, _⟩ := ramsey_neighborhood_cut hm hx n
  have hya := ramsey_cut_transfer hm ha hxa hy h
  rcases hp n a ha with hpos | hneg
  · exact iff_of_true (hpos hxa) (hpos hya)
  · exact iff_of_false (hneg hxa) (hneg hya)

theorem subtype_isOpen_of_prefix {N : Set Increasing} {A : Set N}
    (h : ∀ x ∈ A, ∃ n : ℕ, ∀ y : N, (∀ k < n, y.val.val k = x.val.val k) → y ∈ A) :
    IsOpen A := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨n, hn⟩ := h x hx
  let base : N → (ℕ → ℕ) := fun y => y.val.val
  have hb : Continuous base := continuous_subtype_val.comp continuous_subtype_val
  have ho : IsOpen (base ⁻¹' PiNat.cylinder x.val.val n) :=
    (PiNat.isOpen_cylinder (fun _ => ℕ) _ _).preimage hb
  apply Filter.mem_of_superset (ho.mem_nhds (PiNat.self_mem_cylinder _ _))
  intro y hy
  exact hn y (PiNat.mem_cylinder_iff.mp hy)

theorem completelyRamsey_iUnion (C : ℕ → Set Increasing)
    (hC : ∀ n, CompletelyRamsey (C n)) : CompletelyRamsey (⋃ n, C n) := by
  intro s L hL hs
  obtain ⟨M, hML, hM, hm⟩ := ramsey_read_sets C hC s L hL hs
  let N := ramseyNeighborhood s M
  let A : Set N := {x | x.val ∈ ⋃ n, C n}
  have hAo : IsOpen A := by
    apply subtype_isOpen_of_prefix
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := hm i
    exact ⟨n, fun y hy => Set.mem_iUnion.mpr ⟨i, (hn x x.prop y y.prop hy).mp hi⟩⟩
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp hAo
  obtain ⟨M', hM'M, hM', hdec⟩ := completelyRamsey_of_isOpen hU s M hM (hs.mono hML)
  refine ⟨M', hM'M.trans hML, hM', hdec.imp ?_ ?_⟩
  · intro hh x hx
    let y : N := ⟨x, ramseyNeighborhood_mono s hM'M hx⟩
    have hy : y ∈ Subtype.val ⁻¹' U := hh hx
    simpa only [he] using hy
  · intro hh x hx hxC
    let y : N := ⟨x, ramseyNeighborhood_mono s hM'M hx⟩
    have hy : y ∈ A := hxC
    rw [← he] at hy
    exact hh hx hy

/-- The Galvin–Prikry theorem for the space of increasing natural sequences. -/
theorem galvinPrikry {C : Set Increasing} (hC : MeasurableSet C) :
    CompletelyRamsey C := by
  rw [BorelSpace.measurable_eq (α := Increasing)] at hC
  exact MeasurableSpace.generateFrom_induction {U : Set Increasing | IsOpen U}
    (fun S _ => CompletelyRamsey S)
    (fun _ hU _ => completelyRamsey_of_isOpen hU)
    (completelyRamsey_of_isOpen isOpen_empty)
    (fun _ _ h => h.compl)
    (fun S _ h => completelyRamsey_iUnion S h) C hC

def RamseyCone (L : Set ℕ) : Set Increasing := {x | range x.val ⊆ L}

theorem isClosed_ramseyCone (L : Set ℕ) : IsClosed (RamseyCone L) := by
  have he : RamseyCone L = ⋂ k : ℕ, (fun x : Increasing => x.val k) ⁻¹' L := by
    ext x
    simp [RamseyCone, range_subset_iff]
  rw [he]
  exact isClosed_iInter fun k =>
    (isClosed_discrete _).preimage ((continuous_apply k).comp continuous_subtype_val)

theorem ramseyNeighborhood_empty (L : Set ℕ) :
    ramseyNeighborhood ∅ L = RamseyCone L := by
  ext x
  simp [RamseyCone, ramseyNeighborhood]

theorem ramsey_read_borel_sets {J : Type*} [Countable J] (C : J → Set Increasing)
    (hC : ∀ i, MeasurableSet (C i)) (L : Set ℕ) (hL : L.Infinite) :
    ∃ M ⊆ L, M.Infinite ∧
      ∀ i, ∃ len : ℕ, ∀ x ∈ RamseyCone M, ∀ y ∈ RamseyCone M,
        (∀ k < len, y.val k = x.val k) → (x ∈ C i ↔ y ∈ C i) := by
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨L, subset_rfl, hL, fun i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨f, hf⟩ := exists_surjective_nat J
    obtain ⟨M, hML, hM, he⟩ := ramsey_read_sets (C ∘ f)
      (fun i => galvinPrikry (hC (f i))) ∅ L hL (by simp [Above])
    rw [ramseyNeighborhood_empty] at he
    exact ⟨M, hML, hM, fun i => by obtain ⟨j, rfl⟩ := hf i; exact he j⟩

theorem continuous_of_prefix_locally {Y : Type*} [TopologicalSpace Y] {N : Set Increasing}
    (f : N → Y)
    (hf : ∀ x, ∃ n : ℕ, ∀ y : N, (∀ k < n, y.val.val k = x.val.val k) → f y = f x) :
    Continuous f := by
  apply continuous_def.mpr
  intro A _
  apply subtype_isOpen_of_prefix
  intro x hx
  obtain ⟨n, hn⟩ := hf x
  exact ⟨n, fun y hy => show f y ∈ A from hn y hy ▸ hx⟩

/-- Borel Cantor-valued maps are simultaneously continuous on a closed Ramsey cone. -/
theorem exists_continuousOn_ramseyCone (q : ℕ → Increasing → ℕ → Bool)
    (hq : ∀ n, Measurable (q n)) (L : Set ℕ) (hL : L.Infinite) :
    ∃ M ⊆ L, M.Infinite ∧ ∀ n, Continuous (fun x : RamseyCone M => q n x.val) := by
  let C : ℕ × ℕ → Set Increasing := fun ik => {x | q ik.1 x ik.2 = true}
  have hc (ik : ℕ × ℕ) : MeasurableSet (C ik) :=
    ((measurable_pi_apply ik.2).comp (hq ik.1)) (measurableSet_singleton true)
  obtain ⟨M, hML, hM, hcut⟩ := ramsey_read_borel_sets C hc L hL
  refine ⟨M, hML, hM, fun n => continuous_pi fun k => ?_⟩
  apply continuous_of_prefix_locally
  intro x
  obtain ⟨len, hlen⟩ := hcut (n, k)
  refine ⟨len, fun y hy => ?_⟩
  have he : q n x.val k = true ↔ q n y.val k = true := hlen x x.prop y y.prop hy
  cases hx : q n x.val k <;> cases hy : q n y.val k <;> simp_all

theorem ramsey_read_relative_sets {J : Type*} [Countable J] (R : Set ℕ) (hR : R.Infinite)
    (C : J → Set (RamseyCone R)) (hC : ∀ i, MeasurableSet (C i)) :
    ∃ M ⊆ R, M.Infinite ∧
      ∀ i, ∃ len : ℕ, ∀ x y : RamseyCone R, x.val ∈ RamseyCone M →
        y.val ∈ RamseyCone M → (∀ k < len, y.val.val k = x.val.val k) →
        (x ∈ C i ↔ y ∈ C i) := by
  let D (i : J) : Set Increasing := Subtype.val '' C i
  have hd (i : J) : MeasurableSet (D i) :=
    (MeasurableEmbedding.subtype_coe (isClosed_ramseyCone R).measurableSet).measurableSet_image.mpr
      (hC i)
  obtain ⟨M, hMR, hM, h⟩ := ramsey_read_borel_sets D hd R hR
  refine ⟨M, hMR, hM, fun i => ?_⟩
  obtain ⟨len, hlen⟩ := h i
  refine ⟨len, fun x y hx hy hpre => ?_⟩
  have htest := hlen x hx y hy hpre
  simpa only [D, Subtype.coe_injective.mem_set_image] using htest

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.GalvinPrikry

-- BEGIN COMPLETE MODULE HypersmoothProof.Overlap
section
                              
                                
                              
                             
                                                    
                                     
                                          
                                        

set_option autoImplicit false

namespace HypersmoothCounterexamples

abbrev IncreasingWord (I : Finset ℕ) (r : ℕ) :=
  {u : Fin r → ℕ // StrictMono u ∧ ∀ i, u i ∈ I}

def Overlap {I : Finset ℕ} {r : ℕ} (u v : IncreasingWord I r) : Prop :=
  (∀ i j : Fin r, i.val + 1 = j.val → u.val j = v.val i) ∧
  (∀ i : Fin r, i.val + 1 = r → u.val i < v.val i)

namespace OverlapProof

def oriented {V : Type*} (R : V → V → Prop) (b : Bool) (x y : V) : Prop :=
  if b then R x y else R y x

inductive Walk {V : Type*} (R : V → V → Prop) : List Bool → V → V → Prop
  | nil (x : V) : Walk R [] x x
  | cons {b : Bool} {s : List Bool} {x y z : V} :
      oriented R b x y → Walk R s y z → Walk R (b :: s) x z

variable {V W : Type*} {R : V → V → Prop} {S : W → W → Prop}

theorem Walk.append {s t : List Bool} {x y z : V} (h : Walk R s x y)
    (k : Walk R t y z) : Walk R (s ++ t) x z := by
  induction h with
  | nil => exact k
  | cons he _ ih => exact .cons he (ih k)

def inverse (s : List Bool) : List Bool := s.reverse.map (! ·)

theorem Walk.reverse {s : List Bool} {x y : V} (h : Walk R s x y) :
    Walk R (inverse s) y x := by
  induction h with
  | nil => exact .nil _
  | @cons b s x y z he h ih =>
    simp only [inverse, List.reverse_cons, List.map_append, List.map_singleton]
    apply ih.append
    exact .cons (by cases b <;> simpa [oriented] using he) (.nil x)

theorem Walk.map {s : List Bool} {x y : V} (h : Walk R s x y) (f : V → W)
    (hf : ∀ a b, R a b → S (f a) (f b)) : Walk S s (f x) (f y) := by
  induction h with
  | nil => exact .nil _
  | @cons b s x y z he h ih =>
    apply Walk.cons _ ih
    cases b <;> exact hf _ _ he

theorem Walk.finiteSupport {s : List Bool} {x y : V} (h : Walk R s x y) :
    ∃ (P : Finset V) (hx : x ∈ P) (hy : y ∈ P),
      Walk (fun a b : P => R a.val b.val) s ⟨x,hx⟩ ⟨y,hy⟩ := by
  classical
  induction h with
  | nil x =>
    exact ⟨{x},by simp,by simp,.nil _⟩
  | @cons b s x y z he h ih =>
    obtain ⟨P,hy,hz,hP⟩ := ih
    let Q := insert x P
    have incl : P ⊆ Q := Finset.subset_insert x P
    let f : P → Q := fun u => ⟨u.val,incl u.property⟩
    have hx : x ∈ Q := Finset.mem_insert_self x P
    have he' : oriented (fun a b : Q => R a.val b.val) b ⟨x,hx⟩ (f ⟨y,hy⟩) := by
      cases b <;> exact he
    exact ⟨Q,hx,incl hz,.cons he' (hP.map f (fun _ _ h => h))⟩

theorem Walk.eq_of_nil {x y : V} (h : Walk R [] x y) : x = y := by
  cases h
  rfl

theorem Walk.exists_middle {b : Bool} {s : List Bool} {x y : V}
    (h : Walk R (b :: s) x y) : ∃ z, oriented R b x z ∧ Walk R s z y := by
  cases h with
  | cons he hw => exact ⟨_,he,hw⟩

def copies (s : List Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => s ++ copies s n

theorem Walk.repeat {s : List Bool} {x : V} (h : Walk R s x x) (n : ℕ) :
    Walk R (copies s n) x x := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact h.append ih

def step (b : Bool) : ℤ := if b then 1 else -1
def total (s : List Bool) : ℤ := (s.map step).sum

theorem total_append (s t : List Bool) : total (s ++ t) = total s + total t := by
  simp [total, List.sum_append]

theorem total_inverse (s : List Bool) : total (inverse s) = -total s := by
  induction s with
  | nil => simp [total, inverse]
  | cons b s ih =>
    have he : inverse (b :: s) = inverse s ++ [!b] := by simp [inverse]
    rw [he, total_append, ih]
    cases b <;> simp [total,step]

theorem total_copies (s : List Bool) (n : ℕ) : total (copies s n) = n * total s := by
  induction n with
  | zero => simp [copies,total]
  | succ n ih => simp [copies,total_append,ih,Int.natCast_succ,Int.add_mul,Int.add_comm]

theorem total_mod_two (s : List Bool) : total s % 2 = (s.length : ℤ) % 2 := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (step b + total s) % 2 = ((s.length : ℤ) + 1) % 2
    cases b <;> simp [step] <;> omega

def extendSigns (s : List Bool) (r : ℕ) : List Bool :=
  copies s (r+1) ++ copies (inverse s) r

theorem total_extendSigns (s : List Bool) (r : ℕ) (hs : total s = 1) :
    total (extendSigns s r) = 1 := by
  simp [extendSigns,total_append,total_copies,total_inverse,hs]

def schedule (r : ℕ → ℕ) : ℕ → List Bool
  | 0 => [true]
  | n+1 => extendSigns (schedule r n) (r n)

theorem total_schedule (r : ℕ → ℕ) (n : ℕ) : total (schedule r n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact total_extendSigns _ _ ih

theorem Walk.extend {s : List Bool} {x : V} (h : Walk R s x x) (r : ℕ) :
    Walk R (extendSigns s r) x x :=
  (h.repeat (r+1)).append (h.reverse.repeat r)

theorem Walk.later (r : ℕ → ℕ) {j m : ℕ} (hjm : j ≤ m) {x : V}
    (h : Walk R (schedule r j) x x) : Walk R (schedule r m) x x := by
  induction hjm with
  | refl => exact h
  | @step n _ ih => exact ih.extend (r n)

abbrev IntWord (r : ℕ) := {u : Fin r → ℤ // StrictMono u}

def intOverlap {r : ℕ} (u v : IntWord r) : Prop :=
  (∀ i j : Fin r, i.val + 1 = j.val → u.val j = v.val i) ∧
  (∀ i : Fin r, i.val + 1 = r → u.val i < v.val i)

def window {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (p : ℤ) : IntWord r :=
  ⟨fun i => L (p + i.val), fun i j hij => hL (by
    have hi : i.val < j.val := hij
    omega)⟩

theorem window_succ {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (p : ℤ) :
    intOverlap (window (r := r) L hL p) (window L hL (p+1)) := by
  constructor
  · intro i j hij
    change L (p + j.val) = L (p + 1 + i.val)
    congr 1
    omega
  · intro i _
    apply hL
    change p + (i.val : ℤ) < p + 1 + i.val
    omega

theorem window_walk {r : ℕ} (L : ℤ → ℤ) (hL : StrictMono L) (s : List Bool) (p : ℤ) :
    Walk (intOverlap (r := r)) s (window L hL p) (window L hL (p + total s)) := by
  induction s generalizing p with
  | nil => simpa [total] using Walk.nil (R := intOverlap) (window (r := r) L hL p)
  | cons b s ih =>
    have he : oriented (intOverlap (r := r)) b (window L hL p) (window L hL (p+step b)) := by
      cases b
      · simpa [oriented,step] using (window_succ (r := r) L hL (p-1))
      · simpa [oriented,step] using (window_succ (r := r) L hL p)
    have hsum : p + step b + total s = p + total (b :: s) := by simp [total]; omega
    rw [← hsum]
    exact Walk.cons he (ih (p+step b))

def shiftedLetters (r : ℕ) (z : ℤ) : ℤ := if z < (r : ℤ)+1 then z-1 else z

theorem strictMono_shiftedLetters (r : ℕ) : StrictMono (shiftedLetters r) := by
  intro x y hxy
  unfold shiftedLetters
  split <;> split <;> omega

theorem new_int_walk (s : List Bool) (r : ℕ) (hs : total s = 1) :
    ∃ x : IntWord r, Walk intOverlap (extendSigns s r) x x := by
  let start : IntWord r := window id strictMono_id 0
  let L := shiftedLetters r
  let hL := strictMono_shiftedLetters r
  have hp : (0 : ℤ) + total (copies s (r+1)) = (r : ℤ)+1 := by simp [total_copies,hs]
  have hq : (r : ℤ)+1 + total (copies (inverse s) r) = 1 := by
    simp [total_copies,total_inverse,hs]
  have switch : window (r := r) id strictMono_id ((r:ℤ)+1) = window L hL ((r:ℤ)+1) := by
    apply Subtype.ext
    funext i
    change (r : ℤ)+1 + i.val = shiftedLetters r ((r : ℤ)+1+i.val)
    unfold shiftedLetters
    rw [if_neg (by omega)]
  have finish : window (r := r) L hL 1 = start := by
    apply Subtype.ext
    funext i
    change shiftedLetters r (1+i.val) = (0:ℤ)+i.val
    unfold shiftedLetters
    rw [if_pos (by have := i.isLt; omega)]
    omega
  have h₁ := window_walk (r := r) id strictMono_id (copies s (r+1)) 0
  have h₂ := window_walk (r := r) L hL (copies (inverse s) r) ((r:ℤ)+1)
  rw [hp,switch] at h₁
  rw [hq,finish] at h₂
  exact ⟨start,h₁.append h₂⟩

theorem increasing_in_reservoir (L : Set ℕ) (hL : L.Infinite) (bound : ℕ) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ n, e n ∈ L ∧ bound < e n := by
  classical
  choose next hn hlt using hL.exists_gt
  let e : ℕ → ℕ := fun n => (next^[n+1]) bound
  have estep (n : ℕ) : e (n+1) = next (e n) := by simp [e, Function.iterate_succ_apply']
  have hmono : StrictMono e := strictMono_nat_of_lt_succ (fun n => by rw [estep]; exact hlt _)
  refine ⟨e,hmono,fun n => ⟨?_,(hlt bound).trans_le (hmono.monotone (Nat.zero_le n))⟩⟩
  simpa [e, Function.iterate_succ_apply'] using hn ((next^[n]) bound)

theorem new_finite_walk (s : List Bool) (r bound : ℕ) (hs : total s = 1) (hr : 0 < r)
    (L : Set ℕ) (hL : L.Infinite) :
    ∃ I : Finset ℕ, (∀ i ∈ I, i ∈ L ∧ bound < i) ∧
      ∃ x : IncreasingWord I r, Walk Overlap (extendSigns s r) x x := by
  classical
  obtain ⟨start,h⟩ := new_int_walk s r hs
  obtain ⟨P,hx,_,hw⟩ := h.finiteSupport
  let letters : Finset ℤ := P.biUnion (fun a => Finset.univ.image a.val)
  have in_letters (a : P) (i : Fin r) : a.val.val i ∈ letters :=
    Finset.mem_biUnion.mpr ⟨a.val,a.property,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hletters : letters.Nonempty := ⟨start.val ⟨0,hr⟩,in_letters ⟨start,hx⟩ ⟨0,hr⟩⟩
  let lo := letters.min' hletters
  obtain ⟨e,he,hE⟩ := increasing_in_reservoir L hL bound
  let φ (z : ℤ) := e (z-lo).toNat
  let I := letters.image φ
  have hφ {z w : ℤ} (hz : z ∈ letters) (hlt : z < w) : φ z < φ w := by
    have hlo : lo ≤ z := letters.min'_le z hz
    apply he
    omega
  let f (a : P) : IncreasingWord I r :=
    ⟨fun i => φ (a.val.val i),fun i j hij => hφ (in_letters a i) (a.val.property hij),
      fun i => Finset.mem_image_of_mem _ (in_letters a i)⟩
  refine ⟨I, ?_,f ⟨start,hx⟩,hw.map f ?_⟩
  · intro i hi
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hi
    exact hE _
  · intro a b hab
    exact ⟨fun i j hij => congrArg φ (hab.1 i j hij),
      fun i hi => hφ (in_letters a i) (hab.2 i hi)⟩

theorem exists_factor_walks (r : ℕ → ℕ) (hr : ∀ j, 0 < r j) (L : Set ℕ) (hL : L.Infinite) :
    ∃ I : ℕ → Finset ℕ,
      (∀ j, (I j : Set ℕ) ⊆ L) ∧
      (∀ j k, j < k → ∀ i ∈ I j, ∀ i' ∈ I k, i < i') ∧
      ∀ j, ∃ x : IncreasingWord (I j) (r j), Walk Overlap (schedule r (j+1)) x x := by
  classical
  have choices (j b : ℕ) := new_finite_walk (schedule r j) (r j) b (total_schedule r j) (hr j) L hL
  choose A hA roots walks using choices
  have ane (j b : ℕ) : (A j b).Nonempty :=
    ⟨(roots j b).val ⟨0,hr j⟩,(roots j b).property.2 ⟨0,hr j⟩⟩
  let bound : ℕ → ℕ := Nat.rec 0 (fun j b => (A j b).max' (ane j b))
  let I j := A j (bound j)
  have hupper {j i : ℕ} (h : i ∈ I j) : i ≤ bound (j+1) := (I j).le_max' i h
  have hbound (j : ℕ) : bound j < bound (j+1) :=
    (hA j (bound j) _ ((I j).max'_mem (ane j (bound j)))).2
  refine ⟨I,fun j _ hi => (hA j (bound j) _ hi).1, ?_,fun j => ⟨roots j (bound j),walks j (bound j)⟩⟩
  intro j k hjk i hi i' hi'
  exact ((hupper hi).trans ((strictMono_nat_of_lt_succ hbound).monotone hjk)).trans_lt
    (hA k (bound k) _ hi').2

theorem Walk.pi {J : Type*} {X : J → Type*} {R : ∀ j, X j → X j → Prop}
    {s : List Bool} {x y : ∀ j, X j} (h : ∀ j, Walk (R j) s (x j) (y j)) :
    Walk (fun a b => ∀ j, R j (a j) (b j)) s x y := by
  classical
  induction s generalizing x y with
  | nil =>
    have hxy : x = y := funext (fun j => (h j).eq_of_nil)
    subst y
    exact .nil _
  | cons b s ih =>
    have h' (j : J) : ∃ z : X j, oriented (R j) b (x j) z ∧ Walk (R j) s z (y j) :=
      (h j).exists_middle
    choose z he hw using h'
    apply Walk.cons ?_ (ih hw)
    cases b <;> exact he

theorem Walk.color_mod {s : List Bool} {x y : V} (walk : Walk R s x y)
    (c : V → Bool) (h : ∀ a b, R a b → c a ≠ c b) :
    ((if c x then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 =
      (if c y then (1 : ℤ) else 0) % 2 := by
  induction walk with
  | nil => simp
  | @cons b s x y z he hw ih =>
    have hd : c x ≠ c y := by
      cases b
      · exact (h _ _ he).symm
      · exact h _ _ he
    change ((if c x then (1 : ℤ) else 0) + ((s.length : ℤ)+1)) % 2 = _
    change ((if c y then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 = _ at ih
    cases hx : c x <;> cases hy : c y <;> simp [hx,hy] at hd ih ⊢ <;> omega

theorem Walk.monochromatic {s : List Bool} {x : V} (walk : Walk R s x x)
    (hs : total s = 1) (c : V → Bool) : ∃ a b, R a b ∧ c a = c b := by
  classical
  by_contra! h
  have hpar := total_mod_two s
  rw [hs] at hpar
  have hh := walk.color_mod c h
  change ((if c x then (1 : ℤ) else 0) + (s.length : ℤ)) % 2 = _ at hh
  cases hx : c x <;> simp [hx] at hh <;> omega

end OverlapProof

open OverlapProof in
/-- Ordered finite alphabets with monochromatic synchronized overlap edges. -/
theorem exists_overlap_alphabets (r : ℕ → ℕ) (hr : ∀ j, 0 < r j) (L : Set ℕ)
    (hL : L.Infinite) :
    ∃ I : ℕ → Finset ℕ,
      (∀ j, (I j : Set ℕ) ⊆ L) ∧
      (∀ j k, j < k → ∀ i ∈ I j, ∀ i' ∈ I k, i < i') ∧
      (∀ j, Nonempty (IncreasingWord (I j) (r j))) ∧
      ∀ m : ℕ, 0 < m → ∀ c : (∀ j : Fin m, IncreasingWord (I j.val) (r j.val)) → Bool,
        ∃ u v, (∀ j, Overlap (u j) (v j)) ∧ c u = c v := by
  classical
  obtain ⟨I,hL,horder,hwalks⟩ := exists_factor_walks r hr L hL
  choose x hx using hwalks
  refine ⟨I,hL,horder,fun j => ⟨x j⟩,fun m _ c => ?_⟩
  have h (j : Fin m) := (hx j.val).later r (Nat.succ_le_of_lt j.isLt)
  exact (Walk.pi h).monochromatic (total_schedule r m) c

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.Overlap

-- BEGIN COMPLETE MODULE HypersmoothProof.PlanarBlocks
section
                                    
                               
                                      
                                           

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples

theorem siteIndex_lt_diagonalStart_iff (v : ℕ × ℕ) (n : ℕ) :
    siteIndex v < diagonalStart n ↔ v.1 + v.2 < n := by
  rw [← show siteIndex (n,0) = diagonalStart n by simp [siteIndex], siteIndex_lt_iff]
  simp

theorem siteIndex_siteEquiv_symm (k : ℕ) : siteIndex (siteEquiv.symm k) = k :=
  siteEquiv.apply_symm_apply k

def dropIncreasing (n : ℕ) (x : Increasing) : Increasing :=
  ⟨fun k => x.val (n+k), fun _ _ h => x.property (Nat.add_lt_add_left h _)⟩

def prependIncreasing (n : ℕ) (x y : Increasing)
    (h : ∀ i < n, ∀ j, x.val i < y.val j) : Increasing :=
  ⟨fun k => if k < n then x.val k else y.val (k-n), by
    intro i j hij
    by_cases hj : j < n
    · simp [if_pos (hij.trans hj), if_pos hj, x.property hij]
    · by_cases hi : i < n
      · simpa [hi, hj] using h i hi (j-n)
      · simp only [if_neg hi, if_neg hj]
        exact y.property (show i-n < j-n by omega)⟩

theorem prependIncreasing_prefix (n : ℕ) (x y : Increasing) (h : ∀ i < n, ∀ j, x.val i < y.val j)
    (k : ℕ) (hk : k < n) : (prependIncreasing n x y h).val k = x.val k := by
  simp [prependIncreasing, hk]

theorem prependIncreasing_tail (n : ℕ) (x y : Increasing) (h : ∀ i < n, ∀ j, x.val i < y.val j)
    (k : ℕ) : (prependIncreasing n x y h).val (n+k) = y.val k := by
  simp [prependIncreasing]

theorem prependIncreasing_continuous (n : ℕ) (x : Increasing) {L : Set ℕ}
    (h : ∀ i < n, ∀ j ∈ L, x.val i < j) :
    Continuous (fun y : RamseyCone L => prependIncreasing n x y.val
      (fun i hi j => h i hi _ (y.property (mem_range_self j)))) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  by_cases hk : k < n
  · simpa [prependIncreasing, hk] using (continuous_const : Continuous (fun _ : RamseyCone L => x.val k))
  · simpa [prependIncreasing, hk] using
      ((continuous_apply (k-n)).comp (continuous_subtype_val.comp continuous_subtype_val) :
        Continuous (fun y : RamseyCone L => y.val.val (k-n)))

theorem prependIncreasing_cone {L R : Set ℕ} (n : ℕ) (x : RamseyCone L)
    (hRL : R ⊆ L) (h : ∀ i < n, ∀ j ∈ R, x.val.val i < j) :
    ∃ f : RamseyCone R → RamseyCone L, Continuous f ∧
      ∀ y, (f y).val = prependIncreasing n x.val y.val
        (fun i hi j => h i hi _ (y.property (mem_range_self j))) := by
  let g (y : RamseyCone R) :=
    prependIncreasing n x.val y.val (fun i hi j => h i hi _ (y.property (mem_range_self j)))
  have hg (y : RamseyCone R) : g y ∈ RamseyCone L := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < n
    · simpa [g, prependIncreasing, hk] using x.property (mem_range_self k)
    · simpa [g, prependIncreasing, hk] using hRL (y.property (mem_range_self (k-n)))
  exact ⟨fun y => ⟨g y, hg y⟩, (prependIncreasing_continuous n x.val h).subtype_mk _,
    fun _ => rfl⟩

theorem prepend_drop_of_prefix (n : ℕ) (x y : Increasing)
    (h : ∀ i < n, x.val i = y.val i) :
    prependIncreasing n x (dropIncreasing n y)
      (fun i hi j => (h i hi) ▸ y.property (show i < n+j by omega)) = y := by
  apply Subtype.ext
  funext k
  by_cases hk : k < n
  · exact (prependIncreasing_prefix _ _ _ _ _ hk).trans (h k hk)
  · have he : n + (k-n) = k := by omega
    simp [prependIncreasing, dropIncreasing, hk, he]

section BlockProduct

variable (n : ℕ) (I : ℕ → Finset ℕ)

/-- The increasing word of the jth shell after the stem. -/
abbrev BlockWord (j : ℕ) := IncreasingWord (I j) (n+j+1)

abbrev BlockProduct := ∀ j : ℕ, BlockWord n I j

instance (j : ℕ) : Finite (BlockWord n I j) := by
  let f (u : BlockWord n I j) (k : Fin (n+j+1)) : ↥(I j) :=
    ⟨u.val k, u.property.2 k⟩
  apply Finite.of_injective f
  intro u v huv
  apply Subtype.ext
  funext k
  exact congrArg Subtype.val (congrFun huv k)

noncomputable def blockSite (k : ℕ) : ℕ × ℕ :=
  siteEquiv.symm (diagonalStart n + k)

theorem blockSite_sum_ge (k : ℕ) : n ≤ (blockSite n k).1 + (blockSite n k).2 := by
  by_contra! h
  have hh := (siteIndex_lt_diagonalStart_iff (blockSite n k) n).mpr h
  rw [blockSite, siteIndex_siteEquiv_symm] at hh
  omega

noncomputable def blockNumber (k : ℕ) : ℕ :=
  (blockSite n k).1 + (blockSite n k).2 - n

noncomputable def blockColumn (k : ℕ) : Fin (n + blockNumber n k + 1) :=
  ⟨(blockSite n k).2, by
    have h := blockSite_sum_ge n k
    unfold blockNumber
    omega⟩

noncomputable def blocksVal (w : BlockProduct n I) (k : ℕ) : ℕ :=
  (w (blockNumber n k)).val (blockColumn n k)

theorem blocksVal_mem (w : BlockProduct n I) (k : ℕ) :
    blocksVal n I w k ∈ I (blockNumber n k) :=
  (w (blockNumber n k)).property.2 _

theorem blockNumber_lt_iff (k m : ℕ) :
    blockNumber n k < m ↔ diagonalStart n + k < diagonalStart (n+m) := by
  rw [← siteIndex_siteEquiv_symm (diagonalStart n+k), siteIndex_lt_diagonalStart_iff]
  have h := blockSite_sum_ge n k
  change blockNumber n k < m ↔ (blockSite n k).1 + (blockSite n k).2 < n+m
  unfold blockNumber
  omega

theorem block_eval_eq (w : BlockProduct n I) {j k : ℕ}
    (h : j = k) {a : Fin (n+j+1)} {b : Fin (n+k+1)} (hab : a.val = b.val) :
    (w j).val a = (w k).val b := by
  subst k
  exact congrArg _ (Fin.ext hab)

theorem block_eval_lt (w : BlockProduct n I) {j k : ℕ}
    (h : j = k) {a : Fin (n+j+1)} {b : Fin (n+k+1)} (hab : a.val < b.val) :
    (w j).val a < (w k).val b := by
  subst k
  exact (w j).property.1 hab

theorem blocksVal_on_shell (w : BlockProduct n I) (j i : ℕ) (hi : i < n+j+1) :
    blocksVal n I w (diagonalStart (n+j) + i - diagonalStart n) = (w j).val ⟨i, hi⟩ := by
  let v : ℕ×ℕ := (n+j-i,i)
  have hv0 : v.1 + v.2 = n+j := by dsimp [v]; omega
  have hstart : diagonalStart n ≤ diagonalStart (n+j) + i :=
    le_trans (diagonalStart_strictMono.monotone (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hv : siteIndex v = diagonalStart (n+j)+i := by unfold siteIndex; rw [hv0]
  let k := diagonalStart (n+j) + i - diagonalStart n
  have hs : blockSite n k = v := by
    apply siteIndex_injective
    rw [blockSite, siteIndex_siteEquiv_symm, hv]
    dsimp [k]
    omega
  have hj : blockNumber n k = j := by unfold blockNumber; rw [hs, hv0]; omega
  change (w (blockNumber n k)).val (blockColumn n k) = (w j).val ⟨i, hi⟩
  exact block_eval_eq n I w hj (congrArg Prod.snd hs)

theorem blocksVal_strictMono
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) (w : BlockProduct n I) :
    StrictMono (blocksVal n I w) := by
  intro k l hkl
  have hsite : siteIndex (blockSite n k) < siteIndex (blockSite n l) := by
    simp only [blockSite, siteIndex_siteEquiv_symm]
    omega
  rcases siteIndex_lt_iff.mp hsite with hs | ⟨hs, hcol⟩
  · have h1 := blockSite_sum_ge n k
    have h2 := blockSite_sum_ge n l
    have hl : blockNumber n k < blockNumber n l := by unfold blockNumber; omega
    exact hI _ _ hl _ (blocksVal_mem _ _ _ _) _ (blocksVal_mem _ _ _ _)
  · have he : blockNumber n k = blockNumber n l := by unfold blockNumber; rw [hs]
    exact block_eval_lt n I w he hcol

noncomputable def blockTail
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) (w : BlockProduct n I) :
    Increasing := ⟨blocksVal n I w, blocksVal_strictMono n I hI w⟩

theorem blockTail_continuous
    (hI : ∀ j k, j < k → ∀ a ∈ I j, ∀ b ∈ I k, a < b) :
    Continuous (blockTail n I hI) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  exact ((continuous_apply (blockColumn n k)).comp continuous_subtype_val).comp (continuous_apply _)

end BlockProduct

end HypersmoothCounterexamples

end
-- END COMPLETE MODULE HypersmoothProof.PlanarBlocks

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesBoxes
section
                                   
                                    
                               

set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples.Comparisons

theorem shellWords_injective (x y : Increasing)
    (h : ∀ n, shellWord x n = shellWord y n) : x = y := by
  apply planarLabel_injective
  funext p
  obtain ⟨i,j⟩ := p
  rw [← shellWord_eq_at (x := x) i j, ← shellWord_eq_at (x := y) i j, h]

abbrev SlideBoxProduct {k : ℕ} (I : SlideAlphabets k) :=
  ∀ (n : ℕ) (j : Fin k), BlockWord 0 (fun m => I m j) n

theorem shellOrder {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (j : Fin k) :
    ∀ n m, n < m → ∀ x ∈ I n j, ∀ y ∈ I m j, x < y :=
  fun n m h => hI.2 n m j j (Or.inl h)

noncomputable def slideBoxDecode {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) : TesterSpace k :=
  fun j => blockTail 0 (fun n => I n j) (shellOrder hI j) (fun n => words n j)

theorem slideBoxDecode_shell {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) (n : ℕ)
    (j : Fin k) (q : Fin (n+1)) :
    shellWord (slideBoxDecode hI words j) n q =
      (words n j).val ⟨q.val, by simpa only [Nat.zero_add] using q.isLt⟩ := by
  have hsite : siteIndex (n - q.val, q.val) = diagonalStart n + q.val := by
    unfold siteIndex
    rw [Nat.sub_add_cancel (Nat.le_of_lt_succ q.isLt)]
  change blocksVal 0 (fun m => I m j) (fun m => words m j) (siteIndex (n - q.val, q.val)) = _
  rw [hsite]
  simpa [diagonalStart] using
    (blocksVal_on_shell 0 (fun m => I m j) (fun m => words m j) n q.val
      (by simpa only [Nat.zero_add] using q.isLt))

theorem slideBoxDecode_mem {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (words : SlideBoxProduct I) :
    slideBoxDecode hI words ∈ slideBox I := by
  intro n j q
  rw [slideBoxDecode_shell]
  exact (words n j).property.2 _

def slideBoxEncode {k : ℕ} {I : SlideAlphabets k} {x : TesterSpace k}
    (hx : x ∈ slideBox I) : SlideBoxProduct I :=
  fun n j => ⟨fun q => shellWord (x j) n ⟨q.val, by simpa only [Nat.zero_add] using q.isLt⟩,
    fun _ _ h => shellWord_strictMono (x j) n h, fun _ => hx n j _⟩

theorem slideBoxDecode_encode {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {x : TesterSpace k} (hx : x ∈ slideBox I) :
    slideBoxDecode hI (slideBoxEncode hx) = x := by
  funext j
  apply shellWords_injective
  intro n
  funext q
  rw [slideBoxDecode_shell]
  rfl

theorem continuous_slideBoxDecode {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) : Continuous (slideBoxDecode hI) := by
  apply continuous_pi
  intro j
  apply (blockTail_continuous 0 (fun n => I n j) (shellOrder hI j)).comp
  exact continuous_pi fun n => (continuous_apply j).comp (continuous_apply n)

theorem isCompact_slideBox {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) : IsCompact (slideBox I) := by
  have hrange : range (slideBoxDecode hI) = slideBox I := by
    apply Subset.antisymm
    · rintro _ ⟨words, rfl⟩
      exact slideBoxDecode_mem hI words
    · intro x hx
      exact ⟨slideBoxEncode hx, slideBoxDecode_encode hI hx⟩
  rw [← hrange]
  exact isCompact_range (continuous_slideBoxDecode hI)

theorem exists_uniform_prefix_of_continuous {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    [∀ n, CompactSpace (X n)] {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    {g : (∀ n, X n) → Y} (hg : Continuous g) :
    ∃ l : ℕ, ∀ x y : ∀ n, X n, (∀ n < l, x n = y n) → g x = g y := by
  classical
  have h (x : ∀ n, X n) :=
    isOpen_pi_iff.mp ((isOpen_discrete ({g x} : Set Y)).preimage hg) x (by simp)
  choose S U hU hSub using h
  let N (x : ∀ n, X n) : Set (∀ n, X n) := (S x : Set ℕ).pi (U x)
  have hopen (x : ∀ n, X n) : IsOpen (N x) :=
    isOpen_set_pi (S x).finite_toSet (fun n hn => (hU x n hn).1)
  have hcover : (univ : Set (∀ n, X n)) ⊆ ⋃ x, N x := by
    intro x _
    apply mem_iUnion.mpr
    exact ⟨x, fun n hn => (hU x n hn).2⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover N hopen hcover
  let l := J.sup (fun x => (S x).sup id) + 1
  refine ⟨l, fun x y hxy => ?_⟩
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hJ (show x ∈ univ from mem_univ _))
  obtain ⟨hzJ,hxz⟩ := mem_iUnion.mp hz
  have hyz : y ∈ N z := by
    intro n hn
    have hle : n ≤ J.sup (fun x => (S x).sup id) :=
      (Finset.le_sup (f := id) hn).trans (Finset.le_sup (f := fun x => (S x).sup id) hzJ)
    rw [← hxy n (Nat.lt_succ_of_le hle)]
    exact hxz n hn
  exact (hSub z hxz).trans (hSub z hyz).symm

theorem slideBox_uniform_prefix {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y]
    {g : TesterSpace k → Y} (hg : ContinuousOn g (slideBox I)) :
    ∃ l : ℕ, ∀ x y : TesterSpace k, x ∈ slideBox I → y ∈ slideBox I →
      agreeBefore l x y → g x = g y := by
  have hc : Continuous (fun w => g (slideBoxDecode hI w)) :=
    hg.comp_continuous (continuous_slideBoxDecode hI) (slideBoxDecode_mem hI)
  obtain ⟨l,hl⟩ := exists_uniform_prefix_of_continuous hc
  refine ⟨l, fun x y hx hy hxy => ?_⟩
  have he (n : ℕ) (hn : n < l) : slideBoxEncode hx n = slideBoxEncode hy n := by
    funext j
    apply Subtype.ext
    funext q
    exact congrFun (hxy n hn j) _
  simpa only [slideBoxDecode_encode hI] using hl (slideBoxEncode hx) (slideBoxEncode hy) he

def rankLetter (I : Finset ℕ) (r : Fin I.card) : ℕ := I.orderEmbOfFin rfl r

theorem rankLetter_mem (I : Finset ℕ) (r : Fin I.card) : rankLetter I r ∈ I :=
  I.orderEmbOfFin_mem rfl r

theorem rankLetter_strictMono (I : Finset ℕ) : StrictMono (rankLetter I) :=
  (I.orderEmbOfFin rfl).strictMono

theorem rankLetter_surjOn (I : Finset ℕ) {a : ℕ} (ha : a ∈ I) :
    ∃ r, rankLetter I r = a := by
  obtain ⟨q,hq⟩ := (I.orderIsoOfFin rfl).surjective ⟨a,ha⟩
  exact ⟨q,congrArg Subtype.val hq⟩

theorem alphabetRank_rankLetter (I : Finset ℕ) (r : Fin I.card) :
    alphabetRank I (rankLetter I r) = r.val := by
  classical
  let f (q : Fin r.val) : ℕ := rankLetter I (Fin.castLE r.isLt.le q)
  have hf : Function.Injective f := fun _ _ h =>
    Fin.ext (congrArg (fun q : Fin I.card => q.val) ((rankLetter_strictMono I).injective h))
  have he : I.filter (fun a => a < rankLetter I r) = Finset.univ.image f := by
    ext a
    constructor
    · intro ha
      obtain ⟨q,rfl⟩ := rankLetter_surjOn I (Finset.mem_filter.mp ha).1
      have hq := (rankLetter_strictMono I).lt_iff_lt.mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_image.mpr ⟨⟨q.val,hq⟩,Finset.mem_univ _,rfl⟩
    · intro ha
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨rankLetter_mem _ _, (rankLetter_strictMono I) q.isLt⟩
  rw [alphabetRank, he, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

theorem rankLetter_alphabetRank (I : Finset ℕ) {a : ℕ} (ha : a ∈ I) :
    ∃ h : alphabetRank I a < I.card, rankLetter I ⟨alphabetRank I a,h⟩ = a := by
  obtain ⟨r,rfl⟩ := rankLetter_surjOn I ha
  simpa only [alphabetRank_rankLetter] using (show ∃ h : r.val < I.card,
    rankLetter I ⟨r.val,h⟩ = rankLetter I r from ⟨r.isLt,rfl⟩)

theorem alphabetRank_injectiveOn (I : Finset ℕ) : InjOn (alphabetRank I) (I : Set ℕ) := by
  intro x hx y hy hxy
  obtain ⟨r,rfl⟩ := rankLetter_surjOn I hx
  obtain ⟨s,rfl⟩ := rankLetter_surjOn I hy
  rw [alphabetRank_rankLetter,alphabetRank_rankLetter] at hxy
  exact congrArg (rankLetter I) (Fin.ext hxy)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesBoxes

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesPairs
section
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem generous_slideRank_bound {b K : ℕ → ℕ} (hBounds : slideBounds b K) (n : ℕ) :
    4 * (n + 1) + 2 ≤ b n := by
  have h := hBounds.2.2.2 n
  have hle : 20 * (n + 3) ≤
      20 * (slidePeak (n + 1) + (n + 1) + 2) * (K n + 1) := by
    calc
      20 * (n + 3) ≤ 20 * (slidePeak (n + 1) + (n + 1) + 2) :=
        Nat.mul_le_mul_left 20 (by omega)
      _ ≤ 20 * (slidePeak (n + 1) + (n + 1) + 2) * (K n + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Ranks of the two designated tail words before any transport. -/
def corridorRank {k : ℕ} (b : ℕ → ℕ) (j₀ : Fin k) (useSlide second : Bool)
    (n : ℕ) (j : Fin k) (q : ℕ) : ℕ :=
  b n + 4 * q + if second = true ∧ j = j₀ then
    if useSlide then 4 else if q = n / 2 then 1 else 0
  else 0

theorem corridorRank_strictMono {k : ℕ} (b : ℕ → ℕ) (j₀ : Fin k)
    (useSlide second : Bool) (n : ℕ) (j : Fin k) :
    StrictMono (corridorRank b j₀ useSlide second n j) := by
  intro i q hiq
  unfold corridorRank
  by_cases h : second = true ∧ j = j₀
  · cases useSlide
    · simp only [if_pos h, Bool.false_eq_true, ↓reduceIte]
      split <;> split <;> omega
    · simp only [if_pos h, ↓reduceIte]
      omega
  · simp only [if_neg h]
    omega

theorem corridorRank_lt {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (j₀ : Fin k) (useSlide second : Bool) (n : ℕ) (j : Fin k) {q : ℕ} (hq : q ≤ n) :
    corridorRank b j₀ useSlide second n j q < (I n j).card := by
  have hb := generous_slideRank_bound hBounds n
  rw [hI.1 n j]
  unfold corridorRank
  split
  · cases useSlide <;> simp <;> (try split) <;> omega
  · omega

theorem exists_corridorPair {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    {head : TesterSpace k} (hhead : head ∈ slideBox I) (N : ℕ)
    (j₀ : Fin k) (useSlide : Bool) :
    ∃ x y, corridorPair I head b N j₀ useSlide x y := by
  classical
  let words (side : Bool) : SlideBoxProduct I := fun n j =>
    if n < N then slideBoxEncode hhead n j else
      ⟨fun q => rankLetter (I n j)
        ⟨corridorRank b j₀ useSlide side n j q.val,
          corridorRank_lt hI hBounds j₀ useSlide side n j (by have := q.isLt; omega)⟩,
        fun _ _ h => rankLetter_strictMono _ (corridorRank_strictMono b j₀ useSlide side n j h),
        fun _ => rankLetter_mem _ _⟩
  let point (side : Bool) := slideBoxDecode hI (words side)
  have hHead (side : Bool) : agreeBefore N (point side) head := by
    intro n hn j
    funext q
    rw [show point side = slideBoxDecode hI (words side) from rfl, slideBoxDecode_shell]
    simp [words, hn, slideBoxEncode]
  have hRank (side : Bool) (n : ℕ) (hn : N ≤ n) (j : Fin k) (q : Fin (n+1)) :
      alphabetRank (I n j) (shellWord (point side j) n q) =
        corridorRank b j₀ useSlide side n j q.val := by
    rw [show point side = slideBoxDecode hI (words side) from rfl, slideBoxDecode_shell]
    simp [words, Nat.not_lt_of_ge hn, alphabetRank_rankLetter]
  refine ⟨point false, point true, slideBoxDecode_mem hI _, slideBoxDecode_mem hI _,
    hHead false, hHead true, fun n hn j q => ?_⟩
  refine ⟨?_,?_⟩
  · simp [hRank false n hn j q, corridorRank]
  · rw [hRank true n hn j q]
    by_cases hj : j = j₀
    · cases useSlide <;> simp [corridorRank, hj] <;> omega
    · simp [corridorRank, hj]

theorem corridorPair_positiveSlide {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    {head : TesterSpace k} {N : ℕ} {j₀ : Fin k} {x y : TesterSpace k}
    (hPair : corridorPair I head b N j₀ true x y) : positiveSlide N j₀ x y := by
  classical
  obtain ⟨hx, hy, hxHead, hyHead, hRanks⟩ := hPair
  have hHead : agreeBefore N x y := fun n hn j => (hxHead n hn j).trans (hyHead n hn j).symm
  refine ⟨hHead, ?_, ?_⟩
  · intro j hj
    apply shellWords_injective
    intro n
    by_cases hn : n < N
    · exact hHead n hn j
    · funext q
      apply alphabetRank_injectiveOn _ (hx n j q) (hy n j q)
      have ⟨ha,hb⟩ := hRanks n (Nat.le_of_not_lt hn) j q
      simpa [hj, ha] using hb.symm
  · intro n hn q
    apply alphabetRank_injectiveOn _ (hx n j₀ q.succ) (hy n j₀ q.castSucc)
    rw [(hRanks n hn j₀ q.succ).1, (hRanks n hn j₀ q.castSucc).2]
    simp

theorem corridorPair_not_testerRel {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    {head : TesterSpace k} {N : ℕ} {j : Fin k} {x y : TesterSpace k}
    (hPair : corridorPair I head b N j false x y) : ¬ TesterRel k x y := by
  classical
  rintro ⟨a, a', hgrade, hshift⟩
  let h := slideGrade a'
  let u := a j.succ
  let v := a' j.succ
  have hu : u ≤ h := by
    change a j.succ ≤ slideGrade a'
    rw [← hgrade]
    exact le_slideGrade a j.succ
  have hv : v ≤ h := le_slideGrade a' j.succ
  let m := N + h + v + 1
  let n := 2 * m
  let t := m - v
  let w := n - h - t
  have hn : N ≤ n := by dsimp [n,m]; omega
  have htm : t + v = m := by dsimp [t,m]; omega
  have hmiddle : m = n / 2 := by dsimp [n]; omega
  have hsum : w + t + h = n := by dsimp [w,t,n,m]; omega
  have hleft : w + (h - u) + (t + u) = n := by omega
  have hright : w + (h - v) + (t + v) = n := by omega
  have h0 := congrArg (fun f : TesterSpace k => planarLabel (f j) (w,t)) hshift
  change planarLabel (increasingShift (slideCoordinate j a) (x j)) (w,t) =
    planarLabel (increasingShift (slideCoordinate j a') (y j)) (w,t) at h0
  rw [planarLabel_increasingShift, planarLabel_increasingShift] at h0
  have hca : slideCoordinate j a = (h - u, u) := by simp [slideCoordinate,h,u,hgrade]
  have hcb : slideCoordinate j a' = (h - v, v) := rfl
  rw [hca,hcb] at h0
  change planarLabel (x j) (w + (h-u), t+u) = planarLabel (y j) (w+(h-v),t+v) at h0
  let qx : Fin (n+1) := ⟨t+u, by omega⟩
  let qy : Fin (n+1) := ⟨t+v, by omega⟩
  have he : shellWord (x j) n qx = shellWord (y j) n qy := by
    unfold shellWord
    have hxs : n - qx.val = w + (h-u) := by change n - (t+u) = _; omega
    have hys : n - qy.val = w + (h-v) := by change n - (t+v) = _; omega
    rw [hxs,hys]
    exact h0
  have hr := congrArg (alphabetRank (I n j)) he
  rw [(hPair.2.2.2.2 n hn j qx).1,(hPair.2.2.2.2 n hn j qy).2] at hr
  have hqy : qy.val = n / 2 := htm.trans hmiddle
  simp [hqy] at hr
  omega

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesPairs

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesRank
section
                                  
                                                     
                                                    

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def slideLinearMap {D k : ℕ} (T : SlideMatrix D k) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin D → ℝ) where
  toFun := slideMatReal T
  map_add' := by
    intro a b
    funext i
    simp only [slideMatReal, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    funext i
    change (∑ j : Fin k, (T i j : ℝ) * (r * a j)) = r * ∑ j : Fin k, (T i j : ℝ) * a j
    rw [Finset.mul_sum]
    congr 1
    funext j
    ring

theorem slide_image_rank_bound {D k : ℕ} (hk : 1 ≤ k) (T : SlideMatrix D k)
    (hinj : Function.Injective (slideMatReal T))
    (hOrthant : ∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) :
    k ≤ D - 1 := by
  have hlin : Function.Injective (slideLinearMap T) := hinj
  have hle : k ≤ D := by
    simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hlin
  let i₀ : Fin D := ⟨0,by omega⟩
  have hproper : LinearMap.range (slideLinearMap T) ≠ ⊤ := by
    intro h
    have hOne : (fun _ : Fin D => (1 : ℝ)) ∈ LinearMap.range (slideLinearMap T) := by
      rw [h]
      exact Submodule.mem_top
    have hzero := hOrthant _ hOne (fun _ => by norm_num)
    have hz : (1 : ℝ) = 0 := congrFun hzero i₀
    norm_num at hz
  have hlt := Submodule.finrank_lt hproper
  rw [LinearMap.finrank_range_of_inj hlin, Module.finrank_fin_fun, Module.finrank_fin_fun] at hlt
  omega

theorem slideMatrix_columns_bound {k D N : ℕ} {a a' : Fin k → Quadrant D}
    (hCrop : ∀ j i, a j i ≤ cropBound N ∧ a' j i ≤ cropBound N) :
    ∀ i j, (slideMatrix a a' i j).natAbs ≤ cropBound N := by
  intro i j
  obtain ⟨ha,hb⟩ := hCrop j i
  change ((a' j i : ℤ) - (a j i : ℤ)).natAbs ≤ cropBound N
  omega

/-- The endpoint transport needed when a prescribed displacement is nonnegative. -/
def PositiveCorridorTransport {k D : ℕ} {A : Type*}
    (f : TesterSpace k → Quadrant D → A) (b K : ℕ → ℕ)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D) :
    Prop :=
  ∀ c : IntSite k, coefficientWithin (slideMatrix a a') N (K N) c →
    (∀ i, 0 ≤ slideMatInt (slideMatrix a a') c i) →
    ∀ (j : Fin k), c j ≠ 0 → ∀ x y : TesterSpace k, corridorPair I head b N j false x y →
    ∀ v : Quadrant D, (∀ i, 2 * K N ≤ v i) → ∀ l ≥ N,
    ∃ x' y' : TesterSpace k, x' ∈ slideBox I ∧ y' ∈ slideBox I ∧ agreeBefore l x' y' ∧
      f x v = f x' (fun i => v i + (slideMatInt (slideMatrix a a') c i).toNat) ∧
      f y v = f y' (fun i => v i + (slideMatInt (slideMatrix a a') c i).toNat)

theorem agreeBefore_of_le {k n m : ℕ} {p q : TesterSpace k} (h : agreeBefore m p q) (hle : n ≤ m) :
    agreeBefore n p q := fun i hi j => h i (hi.trans_le hle) j

theorem stabilized_displacements_rank_of_positive_transport {k D : ℕ} (hk : 1 ≤ k)
    {A : Type*} [MeasurableSpace A]
    (f : TesterSpace k → Quadrant D → A)
    (hReduces : ∀ x y, TesterRel k x y ↔ ShiftRel D A (f x) (f y))
    (code : A → Cantor) (hInjective : Function.Injective code)
    (b Q K : ℕ → ℕ) (hBounds : slideBounds b K) (hChoices : nonnegativeChoicesFit D k K)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D)
    (hStabilized : SlideStabilization f code b Q I head N a a')
    (hTransport : PositiveCorridorTransport f b K I head N a a') :
    let T := slideMatrix a a'
    Function.Injective (slideMatReal T) ∧
      (∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) ∧ k ≤ D - 1 := by
  classical
  dsimp only
  obtain ⟨hI,hhead,hN,hCont,_,hCrop,_⟩ := hStabilized
  let T := slideMatrix a a'
  have hBad : ¬ badSlideMatrix T := by
    intro hbad
    obtain ⟨c,hc,hnonneg,hWithin⟩ :=
      hChoices N hN T (slideMatrix_columns_bound hCrop) hbad
    have hsupport : ∃ j, c j ≠ 0 := by
      by_contra! h
      apply hc
      funext j
      exact h j
    obtain ⟨j,hj⟩ := hsupport
    obtain ⟨x,y,hxy⟩ := exists_corridorPair hI hBounds hhead N j false
    have hEq (v : Quadrant D) (hv : ∀ i, 2 * K N ≤ v i) : f x v = f y v := by
      apply hInjective
      funext p
      let w : Quadrant D := fun i => v i + (slideMatInt T c i).toNat
      obtain ⟨l,hl⟩ := slideBox_uniform_prefix hI (hCont w p)
      obtain ⟨x',y',hx',hy',hagree,hx,hy⟩ :=
        hTransport c hWithin hnonneg j hj x y hxy v hv (max l N) (le_max_right _ _)
      change f x v = f x' w at hx
      change f y v = f y' w at hy
      rw [hx,hy]
      exact hl x' y' hx' hy' (agreeBefore_of_le hagree (le_max_left _ _))
    have hRelated : ShiftRel D A (f x) (f y) := by
      refine ⟨fun _ => 2 * K N,fun _ => 2 * K N,?_⟩
      funext v
      exact hEq _ (fun i => Nat.le_add_left (2 * K N) (v i))
    exact corridorPair_not_testerRel hxy ((hReduces _ _).mpr hRelated)
  have hInject : Function.Injective (slideMatReal T) :=
    not_not.mp (fun h => hBad (Or.inl h))
  have hOrthant : ∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0 := by
    intro v hv hnonneg
    by_contra hv'
    exact hBad (Or.inr ⟨v,hv,hv',hnonneg⟩)
  exact ⟨hInject,hOrthant,slide_image_rank_bound hk T hInject hOrthant⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesRank

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesIntegerCone
section
                                            
                                 
                                      

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

def rationalRows {D k : ℕ} (T : SlideMatrix D k) : Fin D → Fin k → ℚ :=
  fun i j => T i j

theorem slideMatReal_dot {D k : ℕ} (T : SlideMatrix D k) (x : Fin k → ℝ) (i : Fin D) :
    slideMatReal T x i = dotFinite (castRatVector (rationalRows T i)) x := by
  simp [slideMatReal,dotFinite,castRatVector,rationalRows]

theorem slideMatInt_cast_of_scale {D k : ℕ} (T : SlideMatrix D k) (x : Fin k → ℚ)
    (m : ℕ) (c : IntSite k) (hc : (m : ℚ) • x = rationalSite c) (i : Fin D) :
    (slideMatInt T c i : ℚ) = (m : ℚ) * dotFinite (rationalRows T i) x := by
  have hcz (j : Fin k) : (c j : ℚ) = m * x j := (congrFun hc j).symm
  simp only [slideMatInt,Int.cast_sum,Int.cast_mul,hcz,dotFinite,rationalRows,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem exists_real_nonnegativeCoefficients {D k : ℕ} {T : SlideMatrix D k}
    (h : badSlideMatrix T) :
    ∃ c : Fin k → ℝ, c ≠ 0 ∧ ∀ i, 0 ≤ slideMatReal T c i := by
  rcases h with h | ⟨u,⟨c,rfl⟩,hu,hc⟩
  · have hKer : LinearMap.ker (slideLinearMap T) ≠ ⊥ :=
      fun hn => h (LinearMap.ker_eq_bot.mp hn)
    obtain ⟨c,hc,hne⟩ := (Submodule.ne_bot_iff _).mp hKer
    refine ⟨c,hne,fun i => ?_⟩
    have hzero : slideMatReal T c = 0 := LinearMap.mem_ker.mp hc
    simp [hzero]
  · refine ⟨c,fun h0 => hu ?_,hc⟩
    rw [h0]
    exact (slideLinearMap T).map_zero

theorem exists_integer_nonnegativeCoefficients {D k : ℕ} {T : SlideMatrix D k}
    (h : badSlideMatrix T) :
    ∃ c : IntSite k, c ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T c i := by
  classical
  obtain ⟨x,hx,hxT⟩ := exists_real_nonnegativeCoefficients h
  let zeros : Finset (Fin D) := Finset.univ.filter (fun i => slideMatReal T x i = 0)
  let pos : Finset (Fin D) := Finset.univ.filter (fun i => 0 < slideMatReal T x i)
  let U : Set (Fin k → ℝ) :=
    {0}ᶜ ∩ ⋂ i ∈ pos, {y | 0 < dotFinite (castRatVector (rationalRows T i)) y}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.inter <|
    isOpen_biInter_finset (fun i _ => isOpen_lt continuous_const (continuous_dotFinite _))
  have hxU : x ∈ U := by
    refine ⟨hx, mem_iInter₂.mpr fun i hi => ?_⟩
    simpa only [mem_setOf_eq, ← slideMatReal_dot] using (Finset.mem_filter.mp hi).2
  have hxKer (i : Fin D) (hi : i ∈ zeros) :
      dotFinite (castRatVector (rationalRows T i)) x = 0 := by
    rw [← slideMatReal_dot]
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨y,hyKer,hyU⟩ := exists_rationalSolution_in_open (rationalRows T) zeros hU hxKer hxU
  obtain ⟨m,hm,c,hc⟩ := exists_clearRationalSite y
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  refine ⟨c,fun hc0 => hyU.1 ?_,fun i => ?_⟩
  · have hy0 : y = 0 := by
      rw [hc0,rationalSite_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_left hmQ.ne'
    rw [hy0,mem_singleton_iff]
    funext j
    simp [castRatVector]
  · suffices hj : 0 ≤ dotFinite (rationalRows T i) y by
      have hiQ : 0 ≤ (slideMatInt T c i : ℚ) := by
        rw [slideMatInt_cast_of_scale T y m c hc]
        exact mul_nonneg hmQ.le hj
      exact_mod_cast hiQ
    by_cases hi : i ∈ zeros
    · simp [hyKer i hi]
    · have hpos : i ∈ pos := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,lt_of_le_of_ne (hxT i) ?_⟩
        exact fun hz => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz.symm⟩)
      have hReal : 0 < dotFinite (castRatVector (rationalRows T i)) (castRatVector y) :=
        mem_iInter₂.mp hyU.2 i hpos
      rw [← cast_dotFinite] at hReal
      exact le_of_lt (by exact_mod_cast hReal)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SlidesIntegerCone

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesChartReal
section
                                        
                                        
                                                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

noncomputable def liftSlideChart {D k : ℕ}
    (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (hW : Function.Injective (slideMatReal W))
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W)) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ) :=
  (LinearEquiv.ofInjective (slideLinearMap W) hW).symm.toLinearMap.comp
    ((slideLinearMap T).codRestrict (slideLinearMap W).range (fun c => hSub ⟨c,rfl⟩))

theorem liftSlideChart_displacement {D k : ℕ}
    (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (hW : Function.Injective (slideMatReal W))
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W)) (c : Fin k → ℝ) :
    slideMatReal W (liftSlideChart T W hW hSub c) = slideMatReal T c := by
  let e := LinearEquiv.ofInjective (slideLinearMap W) hW
  let x : (slideLinearMap W).range := ⟨slideMatReal T c,hSub ⟨c,rfl⟩⟩
  change (e (e.symm x)).val = x.val
  rw [e.apply_symm_apply]

theorem slideMatReal_nonnegative {D k : ℕ} (T : SlideMatrix D k)
    (hT : ∀ i j, 0 ≤ T i j) {x : Fin k → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∀ i, 0 ≤ slideMatReal T x i := fun i =>
  Finset.sum_nonneg (fun j _ => mul_nonneg (by exact_mod_cast hT i j) (hx j))

theorem exists_kernel_normal_of_injective {k : ℕ}
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ)) (hL : Function.Injective L) :
    ∃ a : (Fin (k+1) → ℝ) →ₗ[ℝ] ℝ, L.range = a.ker := by
  have hR : Module.finrank ℝ L.range = k := by
    rw [LinearMap.finrank_range_of_inj hL,Module.finrank_fin_fun]
  have htop : L.range < ⊤ := by
    refine lt_of_le_of_ne le_top (fun h => ?_)
    rw [h,finrank_top,Module.finrank_fin_fun] at hR
    omega
  obtain ⟨a,ha,hle⟩ := L.range.exists_le_ker_of_lt_top htop
  refine ⟨a,Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  have hK := Module.Dual.finrank_ker_add_one_of_ne_zero ha
  rw [Module.finrank_fin_fun] at hK
  omega

theorem chart_signed_point {k : ℕ} (hk : 0 < k)
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ)) (hL : Function.Injective L)
    (hNo : ∀ w ∈ L.range, (∀ h, 0 ≤ w h) → w = 0)
    (i : Fin (k+1)) :
    ∃ c : Fin k → ℝ, L c i < 0 ∧ ∀ h, h ≠ i → 0 < L c h := by
  classical
  obtain ⟨a,ha⟩ := exists_kernel_normal_of_injective L hL
  let e : Fin (k+1) → ℝ := Pi.single i 1
  let v : Fin (k+1) → ℝ := fun h => if h=i then 0 else 1
  have he : a e ≠ 0 := by
    intro hz
    have heRange : e ∈ L.range := ha.symm ▸ LinearMap.mem_ker.mpr hz
    have : e = 0 := hNo e heRange (fun h => by by_cases hi : h=i <;> simp [e,Pi.single_apply,hi])
    have hvalue : (1:ℝ) = 0 := by simpa [e] using congrFun this i
    norm_num at hvalue
  let r := -(a v) / a e
  let w := r • e + v
  have hw_i : w i = r := by simp [w,e,v]
  have hw_h (h : Fin (k+1)) (hh : h ≠ i) : w h = 1 := by
    simp [w,e,v,Pi.single_apply,hh]
  have hwRange : w ∈ L.range := by
    rw [ha,LinearMap.mem_ker,map_add,map_smul,smul_eq_mul]
    dsimp only [w,r]
    rw [div_mul_cancel₀ _ he,neg_add_cancel]
  have hwSign : w i < 0 := by
    by_contra hn
    push Not at hn
    have hwo : ∀ h, 0 ≤ w h := fun h => by
      by_cases hh : h=i
      · simpa [hh] using hn
      · rw [hw_h h hh]
        norm_num
    have h₀ : w = 0 := hNo w hwRange hwo
    let h : Fin (k+1) := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hne : h ≠ i := by
      intro H
      have hn := congrArg Fin.val H
      by_cases hi : i.val=0 <;> simp [h,hi] at hn <;> omega
    have hzero : (1 : ℝ) = 0 := (hw_h h hne).symm.trans (congrFun h₀ h)
    norm_num at hzero
  obtain ⟨c,hc⟩ := hwRange
  exact ⟨c,by rwa [hc],fun h hh => by rw [hc,hw_h h hh]; norm_num⟩

theorem chart_signed_point_marked {k : ℕ} (hk : 0 < k)
    (L : (Fin k → ℝ) →ₗ[ℝ] (Fin (k+1) → ℝ)) (hL : Function.Injective L)
    (hNo : ∀ w ∈ L.range, (∀ h, 0 ≤ w h) → w = 0)
    (i : Fin (k+1)) (j : Fin k) :
    ∃ c : Fin k → ℝ, c j ≠ 0 ∧ L c i < 0 ∧ ∀ h, h ≠ i → 0 < L c h := by
  classical
  obtain ⟨c,hci,hch⟩ := chart_signed_point hk L hL hNo i
  by_cases hC : c j = 0
  · let p : ℝ → Fin k → ℝ := fun α => c + α • Pi.single j 1
    let S : Set ℝ := {α | L (p α) i < 0} ∩
      ⋂ h ∈ Finset.univ.erase i, {α | 0 < L (p α) h}
    have hp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
    have hLcont := L.continuous_of_finiteDimensional.comp hp
    have hcont (h : Fin (k+1)) : Continuous (fun α => L (p α) h) :=
      (continuous_apply h).comp hLcont
    have hS : IsOpen S := (isOpen_lt (hcont i) continuous_const).inter <|
      isOpen_biInter_finset (fun h _ => isOpen_lt continuous_const (hcont h))
    have h0 : (0:ℝ) ∈ S := by
      refine ⟨?_,mem_iInter₂.mpr fun h hh => ?_⟩
      · simpa [p] using hci
      · simpa [p] using hch h (Finset.ne_of_mem_erase hh)
    obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds h0)
    have hInside : ε/2 ∈ S := hsub <| by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
      linarith
    refine ⟨p (ε/2),?_,hInside.1,fun h hh => mem_iInter₂.mp hInside.2 h (by simp [hh])⟩
    have hεne : ε/2 ≠ 0 := by positivity
    simpa [p,hC] using hεne
  · exact ⟨c,hC,hci,hch⟩

theorem exists_real_signedChart {D k : ℕ} (hk : 0 < k) (T : SlideMatrix D k)
    (hT : Function.Injective (slideMatReal T))
    (hOrthant : ∀ x ∈ range (slideMatReal T), (∀ i, 0 ≤ x i) → x = 0)
    (W : SlideMatrix D (k+1)) (hW : Function.Injective (slideMatReal W))
    (hWNonneg : ∀ i j, 0 ≤ W i j)
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W))
    (i : Fin (k+1)) (j : Fin k) :
    ∃ (c : Fin k → ℝ) (w : Fin (k+1) → ℝ), slideMatReal T c = slideMatReal W w ∧
      c j ≠ 0 ∧ w i < 0 ∧ (∀ h, h ≠ i → 0 < w h) := by
  let L := liftSlideChart T W hW hSub
  have hEq (c : Fin k → ℝ) : slideMatReal W (L c) = slideMatReal T c :=
    liftSlideChart_displacement T W hW hSub c
  have hL : Function.Injective L := fun x y h => hT ((hEq x).symm.trans ((congrArg _ h).trans (hEq y)))
  have hNo : ∀ w ∈ L.range, (∀ h, 0 ≤ w h) → w=0 := by
    rintro _ ⟨x,rfl⟩ hx
    apply hW
    rw [hEq,show slideMatReal W 0 = 0 by exact (slideLinearMap W).map_zero]
    exact hOrthant _ ⟨x,rfl⟩ (by rw [← hEq]; exact slideMatReal_nonnegative W hWNonneg hx)
  obtain ⟨c,hcj,hci,hch⟩ := chart_signed_point_marked hk L hL hNo i j
  exact ⟨c,L c,(hEq c).symm,hcj,hci,hch⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SlidesChartReal

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesIntegerGeometry
section
                                      

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set

theorem exists_commonDenominator {ι : Type*} [Fintype ι] (x : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ, ∀ j, (m : ℚ) * x j = (z j : ℚ) := by
  classical
  let e := Fintype.equivFin ι
  obtain ⟨m,hm,z,hz⟩ := exists_clearRationalSite (x ∘ e.symm)
  refine ⟨m,hm,z ∘ e,fun j => ?_⟩
  have h := congrFun hz (e j)
  simpa [Function.comp_def,rationalSite] using h

def chartRows {D k : ℕ} (T : SlideMatrix D k) (W : SlideMatrix D (k+1)) :
    Fin D → (Fin k ⊕ Fin (k+1)) → ℚ :=
  fun h => Sum.elim (rationalRows T h) (fun j => -rationalRows W h j)

theorem chartRows_dot {D k : ℕ} (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (z : Fin k ⊕ Fin (k+1) → ℚ) (h : Fin D) :
    dotFinite (chartRows T W h) z =
      dotFinite (rationalRows T h) (z ∘ Sum.inl) -
      dotFinite (rationalRows W h) (z ∘ Sum.inr) := by
  simp [dotFinite,chartRows,Fintype.sum_sum_type,Function.comp_def,neg_mul,Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem chartRows_dot_real {D k : ℕ} (T : SlideMatrix D k) (W : SlideMatrix D (k+1))
    (z : Fin k ⊕ Fin (k+1) → ℝ) (h : Fin D) :
    dotFinite (castRatVector (chartRows T W h)) z =
      slideMatReal T (z ∘ Sum.inl) h - slideMatReal W (z ∘ Sum.inr) h := by
  simp [dotFinite,castRatVector,chartRows,rationalRows,Fintype.sum_sum_type,slideMatReal,
    Function.comp_def,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem exists_integer_signedChart {D k : ℕ} (hk : 0 < k) (T : SlideMatrix D k)
    (hT : Function.Injective (slideMatReal T))
    (hOrthant : ∀ x ∈ range (slideMatReal T), (∀ i, 0 ≤ x i) → x = 0)
    (W : SlideMatrix D (k+1)) (hW : Function.Injective (slideMatReal W))
    (hWNonneg : ∀ i j, 0 ≤ W i j)
    (hSub : range (slideMatReal T) ⊆ range (slideMatReal W))
    (i : Fin (k+1)) (j : Fin k) :
    ∃ (c : IntSite k) (w : IntSite (k+1)), slideMatInt T c = slideMatInt W w ∧
      c j ≠ 0 ∧ w i < 0 ∧ (∀ h, h ≠ i → 0 < w h) := by
  classical
  obtain ⟨c,w,hEq,hcj,hwi,hwh⟩ := exists_real_signedChart hk T hT hOrthant W hW hWNonneg hSub i j
  let x : Fin k ⊕ Fin (k+1) → ℝ := Sum.elim c w
  let U : Set (Fin k ⊕ Fin (k+1) → ℝ) :=
    ({z | z (Sum.inl j) ≠ 0} ∩ {z | z (Sum.inr i) < 0}) ∩
      ⋂ h ∈ Finset.univ.erase i, {z | 0 < z (Sum.inr h)}
  have hU : IsOpen U := ((isOpen_ne_fun (continuous_apply _) continuous_const).inter
      (isOpen_lt (continuous_apply _) continuous_const)).inter <|
    isOpen_biInter_finset (fun h _ => isOpen_lt continuous_const (continuous_apply _))
  have hxU : x ∈ U := ⟨⟨hcj,hwi⟩,
    mem_iInter₂.mpr fun h hh => hwh h (Finset.ne_of_mem_erase hh)⟩
  have hxEq (h : Fin D) (_ : h ∈ Finset.univ) :
      dotFinite (castRatVector (chartRows T W h)) x = 0 := by
    rw [chartRows_dot_real]
    exact sub_eq_zero.mpr (congrFun hEq h)
  obtain ⟨y,hy,hyU⟩ := exists_rationalSolution_in_open (chartRows T W) Finset.univ hU hxEq hxU
  obtain ⟨m,hm,z,hz⟩ := exists_commonDenominator y
  have hmQ : 0 < (m : ℚ) := by exact_mod_cast hm
  let c₀ := z ∘ Sum.inl
  let w₀ := z ∘ Sum.inr
  have hLeft : (m : ℚ) • (y ∘ Sum.inl) = rationalSite c₀ := funext fun h => hz (Sum.inl h)
  have hRight : (m : ℚ) • (y ∘ Sum.inr) = rationalSite w₀ := funext fun h => hz (Sum.inr h)
  have hEqZ : slideMatInt T c₀ = slideMatInt W w₀ := by
    funext h
    have hRow := hy h (Finset.mem_univ h)
    rw [chartRows_dot,sub_eq_zero] at hRow
    have hQ : (slideMatInt T c₀ h : ℚ) = (slideMatInt W w₀ h : ℚ) := by
      rw [slideMatInt_cast_of_scale T _ m c₀ hLeft,slideMatInt_cast_of_scale W _ m w₀ hRight,hRow]
    exact_mod_cast hQ
  refine ⟨c₀,w₀,hEqZ,?_,?_,?_⟩
  · intro hj
    have hQ : y (Sum.inl j) ≠ 0 := by
      intro he
      exact hyU.1.1 (by simp [castRatVector,he])
    have hScale := hz (Sum.inl j)
    change (m : ℚ) * y (Sum.inl j) = (c₀ j : ℚ) at hScale
    rw [hj,Int.cast_zero] at hScale
    exact (mul_ne_zero hmQ.ne' hQ) hScale
  · have hi : castRatVector y (Sum.inr i) < 0 := hyU.1.2
    change ((y (Sum.inr i) : ℚ) : ℝ) < 0 at hi
    have hiQ : y (Sum.inr i) < 0 := by exact_mod_cast hi
    have hScale := hz (Sum.inr i)
    change (m : ℚ) * y (Sum.inr i) = (w₀ i : ℚ) at hScale
    have hQ : (w₀ i : ℚ) < 0 := hScale ▸ mul_neg_of_pos_of_neg hmQ hiQ
    exact_mod_cast hQ
  · intro h hh
    have hi : 0 < castRatVector y (Sum.inr h) := mem_iInter₂.mp hyU.2 h (by simp [hh])
    change 0 < ((y (Sum.inr h) : ℚ) : ℝ) at hi
    have hiQ : 0 < y (Sum.inr h) := by exact_mod_cast hi
    have hScale := hz (Sum.inr h)
    change (m : ℚ) * y (Sum.inr h) = (w₀ h : ℚ) at hScale
    have hQ : 0 < (w₀ h : ℚ) := hScale ▸ mul_pos hmQ hiQ
    exact_mod_cast hQ

theorem integer_displacement_geometry_proof (D k : ℕ) (hk : 0 < k) (T : SlideMatrix D k) :
    (badSlideMatrix T → ∃ c : IntSite k, c ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T c i) ∧
    ((Function.Injective (slideMatReal T) ∧
      ∀ v ∈ range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) →
      ∀ W : SlideMatrix D (k+1), Function.Injective (slideMatReal W) →
        (∀ i j, 0 ≤ W i j) → range (slideMatReal T) ⊆ range (slideMatReal W) →
        ∀ i : Fin (k+1), ∃ (c : IntSite k) (w : IntSite (k+1)),
          slideMatInt T c = slideMatInt W w ∧ c ⟨0,hk⟩ ≠ 0 ∧
          w i < 0 ∧ (∀ h, h ≠ i → 0 < w h)) := by
  refine ⟨exists_integer_nonnegativeCoefficients,fun h W hW hWNonneg hSub i => ?_⟩
  exact exists_integer_signedChart hk T h.1 h.2 W hW hWNonneg hSub i ⟨0,hk⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SlidesIntegerGeometry

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesBudgets
section
                                            

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev BoundedSlideMatrices (D k J : ℕ) :=
  {T : SlideMatrix D k // ∀ i j, (T i j).natAbs ≤ J}

instance boundedSlideMatrices_finite (D k J : ℕ) : Finite (BoundedSlideMatrices D k J) := by
  let f (T : BoundedSlideMatrices D k J) (i : Fin D) (j : Fin k) : Fin (2*J+1) :=
    ⟨(T.val i j+J).toNat,by have := T.property i j; omega⟩
  apply Finite.of_injective f
  intro T W h
  apply Subtype.ext
  funext i j
  have hval := congrArg Fin.val (congrFun (congrFun h i) j)
  change (T.val i j+J).toNat = (W.val i j+J).toNat at hval
  have hT := T.property i j
  have hW := W.property i j
  omega

def slideWitnessCost {D k : ℕ} (T : SlideMatrix D k) (n : ℕ) (c : IntSite k) : ℕ :=
  coefficientNorm c + cropBound n * coefficientNorm c + ∑ i, (slideMatInt T c i).natAbs

theorem coefficientWithin_of_cost {D k : ℕ} (T : SlideMatrix D k) (n L : ℕ) (c : IntSite k)
    (hc : slideWitnessCost T n c ≤ L) :
    coefficientWithin T n L c := by
  unfold slideWitnessCost at hc
  refine ⟨by omega,fun i => ?_,by omega⟩
  have hi : (slideMatInt T c i).natAbs ≤ ∑ j, (slideMatInt T c j).natAbs :=
    Finset.single_le_sum (f := fun i => (slideMatInt T c i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

noncomputable def slideWitnessBudget {D k : ℕ} {ι : Type*} [Fintype ι]
    (witness : SlideMatrix D k → ι → IntSite k) (n : ℕ) : ℕ := by
  letI := Fintype.ofFinite (BoundedSlideMatrices D k (cropBound n))
  exact Finset.univ.sup
    (fun p : BoundedSlideMatrices D k (cropBound n) × ι => slideWitnessCost p.1.val n (witness p.1.val p.2))

theorem slideWitnessCost_le_budget {D k : ℕ} {ι : Type*} [Fintype ι]
    (witness : SlideMatrix D k → ι → IntSite k) (n : ℕ) (T : SlideMatrix D k)
    (hT : ∀ i j, (T i j).natAbs ≤ cropBound n) (i : ι) :
    slideWitnessCost T n (witness T i) ≤ slideWitnessBudget witness n := by
  unfold slideWitnessBudget
  exact Finset.le_sup (f := fun p : BoundedSlideMatrices D k (cropBound n) × ι =>
    slideWitnessCost p.1.val n (witness p.1.val p.2))
    (Finset.mem_univ (⟨T,hT⟩,i))

theorem exists_slideBudget {D k : ℕ} {ι : Type*} [Fintype ι]
    (witness : SlideMatrix D k → ι → IntSite k) :
    ∃ b K : ℕ → ℕ, slideBounds b K ∧ enoughRanksForClosedWalks b ∧
      ∀ n ≥ 1, ∀ T : SlideMatrix D k, (∀ i j, (T i j).natAbs ≤ cropBound n) →
        ∀ i : ι, coefficientWithin T n (K n) (witness T i) := by
  let K : ℕ → ℕ := Nat.rec 1 fun n val => max val (max (cropBound (n+1)) (slideWitnessBudget witness (n+1)))
  let r (n : ℕ) := slidePeak (n+1) + (n+1) + 2
  let b (n : ℕ) := 20 * r n * (K n+1) + 10 * (slideLength n+1)
  have hMon : Monotone K := monotone_nat_of_le_succ fun n =>
    show K n ≤ max (K n) _ from le_max_left _ _
  have hBound (n : ℕ) (hn : 1 ≤ n) :
      cropBound n ≤ K n ∧ slideWitnessBudget witness n ≤ K n := by
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨(le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨b,K,⟨hMon,rfl,fun n hn => ⟨hMon (Nat.zero_le _),(hBound n hn).1⟩,fun n => le_rfl⟩,?_,?_⟩
  · intro n
    change r n ≤ 2 * b n + 1
    calc
      r n ≤ 20 * r n := by omega
      _ ≤ 20 * r n * (K n+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ b n := Nat.le_add_right _ _
      _ ≤ 2 * b n + 1 := by omega
  · intro n hn T hT i
    exact coefficientWithin_of_cost T n (K n) _
      ((slideWitnessCost_le_budget witness n T hT i).trans (hBound n hn).2)

theorem exists_nonnegativeSlideChoices (D k : ℕ) :
    ∃ b K : ℕ → ℕ, slideBounds b K ∧ enoughRanksForClosedWalks b ∧ nonnegativeChoicesFit D k K := by
  classical
  let c (T : SlideMatrix D k) (_ : Unit) : IntSite k :=
    if h : badSlideMatrix T then (exists_integer_nonnegativeCoefficients h).choose else 0
  obtain ⟨b,K,hBounds,hRanks,hFit⟩ := exists_slideBudget c
  refine ⟨b,K,hBounds,hRanks,?_⟩
  intro n hn T hT hbad
  have hc : c T () ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T (c T ()) i := by
    simpa [c,hbad] using (exists_integer_nonnegativeCoefficients hbad).choose_spec
  exact ⟨c T (),hc.1,hc.2,hFit n hn T hT ()⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SlidesBudgets

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesWords
section
                                  

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem copies_eq_replicate_flatten (s : List Bool) (n : ℕ) :
    copies s n = (List.replicate n s).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies, List.replicate_succ, ih]

theorem slideSignsFrom_succ (p n : ℕ) :
    slideSignsFrom p (n + 1) = extendSigns (slideSignsFrom p n) (p+n+2) := by
  simp only [slideSignsFrom, extendSigns, copies_eq_replicate_flatten]
  rfl

theorem slideSigns_eq_start (p : ℕ) : slideSigns p p = [true] := by
  simp [slideSigns, slideSignsFrom]

theorem slideSigns_succ {p l : ℕ} (h : p ≤ l) :
    slideSigns p (l + 1) = extendSigns (slideSigns p l) (l + 2) := by
  unfold slideSigns
  rw [show l+1-p = (l-p)+1 by omega, slideSignsFrom_succ]
  rw [show p+(l-p)+2 = l+2 by omega]

theorem total_slideSignsFrom (p n : ℕ) : total (slideSignsFrom p n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slideSignsFrom_succ, total_extendSigns _ _ ih]

theorem total_slideSigns (p l : ℕ) : total (slideSigns p l) = 1 :=
  total_slideSignsFrom p (l-p)

theorem signedSum_eq_total (s : List Bool) : signedSum s = total s := rfl

theorem slidePeak_zero : slidePeak 0 = 1 := by simp [slidePeak]

theorem slidePeak_succ (n : ℕ) : slidePeak (n+1) = slidePeak n + (n+2) := by
  simp [slidePeak, Fin.sum_univ_castSucc, Nat.add_assoc]

theorem slidePeak_monotone : Monotone slidePeak :=
  monotone_nat_of_le_succ fun n => by rw [slidePeak_succ]; omega

theorem length_copies (s : List Bool) (n : ℕ) : (copies s n).length = n * s.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul, Nat.add_comm]

theorem slideLength_monotone : Monotone slideLength := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [slideLength, slideSigns_succ (Nat.zero_le n), extendSigns,
    List.length_append, length_copies, inverse, List.length_map, List.length_reverse]
  exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_right _ _)

theorem total_take_append_add (s t : List Bool) {m : ℕ} (h : s.length ≤ m) :
    total ((s ++ t).take m) = total s + total (t.take (m - s.length)) := by
  rw [List.take_append, List.take_of_length_le h, total_append]

theorem prefix_inverse_control (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    (m : ℕ) :
    -1 ≤ total ((inverse s).take m) ∧ total ((inverse s).take m) ≤ H - 1 := by
  have he : (inverse s).take m = inverse (s.drop (s.length - m)) := by
    simp only [inverse]
    rw [← List.map_take, List.take_reverse]
  rw [he,total_inverse]
  have hsplit := total_append (s.take (s.length-m)) (s.drop (s.length-m))
  rw [List.take_append_drop, hs] at hsplit
  obtain ⟨hlo,hhi⟩ := hbound (s.length-m)
  omega

theorem prefix_copies_forward (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 ≤ total ((copies s n).take m) ∧ total ((copies s n).take m) ≤ H + n - 1 := by
  have hH : 1 ≤ H := by simpa [hs] using (hbound s.length).2
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction n generalizing m with
  | zero =>
      simpa [copies] using hbound m
  | succ n ih =>
      change 0 ≤ total ((s ++ copies s (n+1)).take m) ∧
        total ((s ++ copies s (n+1)).take m) ≤ _
      by_cases hm : m ≤ s.length
      · rw [List.take_append_of_le_length hm]
        obtain ⟨hlo,hhi⟩ := hbound m
        simp only [Nat.cast_succ]
        omega
      · rw [total_take_append_add _ _ (Nat.le_of_not_ge hm),hs]
        obtain ⟨hlo,hhi⟩ := ih (m - s.length) (Nat.succ_pos _)
        change 0 ≤ 1 + total ((copies s n.succ).take (m-s.length)) ∧
          1 + total ((copies s n.succ).take (m-s.length)) ≤ _
        simp only [Nat.cast_succ] at *
        omega

theorem prefix_copies_inverse (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    (n m : ℕ) :
    -(n : ℤ) ≤ total ((copies (inverse s) n).take m) ∧
      total ((copies (inverse s) n).take m) ≤ H - 1 := by
  have hH : 1 ≤ H := by simpa [hs] using (hbound s.length).2
  induction n generalizing m with
  | zero => simp [copies, total]; omega
  | succ n ih =>
      change _ ≤ total ((inverse s ++ copies (inverse s) n).take m) ∧
        total ((inverse s ++ copies (inverse s) n).take m) ≤ _
      by_cases hm : m ≤ (inverse s).length
      · rw [List.take_append_of_le_length hm]
        obtain ⟨hlo,hhi⟩ := prefix_inverse_control s hs hbound m
        simp only [Nat.cast_succ]
        omega
      · rw [total_take_append_add _ _ (Nat.le_of_not_ge hm), total_inverse, hs]
        obtain ⟨hlo,hhi⟩ := ih (m - (inverse s).length)
        simp only [Nat.cast_succ]
        omega

theorem prefix_extendSigns (s : List Bool) {H : ℤ} (hs : total s = 1)
    (hbound : ∀ m : ℕ, 0 ≤ total (s.take m) ∧ total (s.take m) ≤ H)
    (r m : ℕ) :
    0 ≤ total ((extendSigns s r).take m) ∧
      total ((extendSigns s r).take m) ≤ H + r := by
  unfold extendSigns
  by_cases hm : m ≤ (copies s (r+1)).length
  · rw [List.take_append_of_le_length hm]
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hbound (Nat.succ_pos r) m
    refine ⟨hlo,?_⟩
    change total ((copies s r.succ).take m) ≤ H + (r : ℤ)
    push_cast at hhi
    omega
  · rw [total_take_append_add _ _ (Nat.le_of_not_ge hm), total_copies, hs, mul_one]
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hbound r
      (m - (copies s (r+1)).length)
    push_cast
    omega

theorem prefix_slideSigns {p l : ℕ} (h : p ≤ l) (m : ℕ) :
    0 ≤ total ((slideSigns p l).take m) ∧
      total ((slideSigns p l).take m) ≤ (slidePeak l : ℤ) := by
  induction l, h using Nat.le_induction generalizing m with
  | base =>
      rw [slideSigns_eq_start p]
      cases m with
      | zero => simp [total]
      | succ m =>
          have hp := slidePeak_monotone (Nat.zero_le p)
          rw [slidePeak_zero] at hp
          simp [total, step]
          exact_mod_cast hp
  | succ l hlo ih =>
      rw [slideSigns_succ hlo, slidePeak_succ]
      push_cast
      exact prefix_extendSigns _ (total_slideSigns p l) ih (l+2) m

theorem total_take_abs_le_length (s : List Bool) (m : ℕ) :
    (total (s.take m)).natAbs ≤ s.length := by
  have hSum (t : List Bool) : (total t).natAbs ≤ t.length := by
    induction t with
    | nil => rfl
    | cons b t ih =>
        have htriangle := Int.natAbs_add_le (step b) (total t)
        have hstep : (step b).natAbs = 1 := by cases b <;> rfl
        change (step b + total t).natAbs ≤ t.length+1
        omega
  exact (hSum _).trans (by simp [List.length_take])

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesWords

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesRankWindow
section
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

/-- A window in an integer-indexed rank labelling fits inside the alphabet. -/
def RankWindowBounds (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (p : ℤ) : Prop :=
  ∀ i : Fin r, 0 ≤ F (p + i.val) ∧ (F (p + i.val)).toNat < I.card

def rankWindow (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) : IncreasingWord I r :=
  ⟨fun i => rankLetter I ⟨(F (p + i.val)).toNat,(hI i).2⟩,
    fun i j hij => rankLetter_strictMono I <| by
      change (F (p + i.val)).toNat < (F (p + j.val)).toNat
      have hlt := hF (show p + (i.val : ℤ) < p + (j.val : ℤ) from by
        have hi : i.val < j.val := hij
        omega)
      have hi := (hI i).1
      omega,
    fun i => rankLetter_mem _ _⟩

theorem rankWindow_rank (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) (q : Fin r) :
    alphabetRank I (rankWindow I r F hF p hI |>.val q) = (F (p + q.val)).toNat := by
  exact alphabetRank_rankLetter _ _

theorem rankWindow_ext {I : Finset ℕ} {r : ℕ} {F G : ℤ → ℤ} {hF : StrictMono F}
    {hG : StrictMono G} {p q : ℤ} {hI : RankWindowBounds I r F p}
    {hJ : RankWindowBounds I r G q}
    (h : ∀ a : Fin r, F (p + a.val) = G (q + a.val)) :
    rankWindow I r F hF p hI = rankWindow I r G hG q hJ := by
  apply Subtype.ext
  funext a
  apply congrArg (rankLetter I)
  apply Fin.ext
  exact congrArg Int.toNat (h a)

theorem rankWindow_overlap {I : Finset ℕ} {r : ℕ} {F : ℤ → ℤ} (hF : StrictMono F) (p : ℤ)
    (hI : RankWindowBounds I r F p) (hJ : RankWindowBounds I r F (p+1)) :
    Overlap (rankWindow I r F hF p hI) (rankWindow I r F hF (p+1) hJ) := by
  constructor
  · intro i j hij
    apply congrArg (rankLetter I)
    apply Fin.ext
    exact congrArg (fun x : ℤ => (F x).toNat) (by omega)
  · intro i _
    apply rankLetter_strictMono I
    change (F (p + i.val)).toNat < (F (p + 1 + i.val)).toNat
    have hlt := hF (show p + (i.val : ℤ) < p+1+i.val from by omega)
    have hi := (hI i).1
    omega

theorem rankWindowWalk (I : Finset ℕ) (r : ℕ) (F : ℤ → ℤ) (hF : StrictMono F)
    (s : List Bool) (p : ℤ) (h : ∀ n, RankWindowBounds I r F (p + total (s.take n))) :
    Walk Overlap s
      (rankWindow I r F hF p (by simpa [total] using h 0))
      (rankWindow I r F hF (p+total s) (by simpa using h s.length)) := by
  induction s generalizing p with
  | nil =>
      simpa [total] using Walk.nil (R := Overlap) (rankWindow I r F hF p (by simpa [total] using h 0))
  | cons b s ih =>
      let q := p + step b
      have hq (n : ℕ) : RankWindowBounds I r F (q + total (s.take n)) := by
        simpa [q,total,Int.add_assoc] using h (n+1)
      have heq : q + total s = p + total (b :: s) := by simp [q,total,Int.add_assoc]
      have he := ih q hq
      have hStart : RankWindowBounds I r F p := by simpa [total] using h 0
      have hMiddle : RankWindowBounds I r F q := by simpa [total] using hq 0
      have hEnds : oriented Overlap b (rankWindow I r F hF p hStart)
          (rankWindow I r F hF q hMiddle) := by
        cases b
        · have hd : q + 1 = p := by simp [q,step]
          have hp : RankWindowBounds I r F (q+1) := hd.symm ▸ hStart
          have ht := rankWindow_overlap hF q hMiddle hp
          simpa only [hd,oriented, Bool.false_eq_true, ↓reduceIte] using ht
        · simpa [oriented, q,step] using rankWindow_overlap hF p hStart (show RankWindowBounds I r F (p+1) from hMiddle)
      have hwalk := Walk.cons hEnds he
      simpa only [heq] using hwalk

theorem headRankBounds (I : Finset ℕ) (r : ℕ) (hI : r ≤ I.card) :
    RankWindowBounds I r id 0 := by
  intro i
  simpa using i.isLt.trans_le hI

/-- At each shell the chosen head word is based at rank zero. This closed
walk persists at all later stages without requiring new ranks. -/
theorem headWord_base_loop (I : Finset ℕ) (n : ℕ)
    (hI : slidePeak (n+1) + (n+1) + 2 ≤ I.card) :
    Walk Overlap (slideSigns 0 (n+1))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega)))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega))) := by
  let s := slideSigns 0 n
  let p := n+2
  let r := n+1
  let t : ℤ := n+3
  have hs : total s = 1 := total_slideSigns 0 n
  have hPrefix := prefix_slideSigns (p := 0) (l := n) (Nat.zero_le _)
  have hleft (m : ℕ) : RankWindowBounds I r id (0 + total ((copies s (p+1)).take m)) := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hPrefix (Nat.succ_pos p) m
    intro i
    simp only [zero_add,id_eq]
    have hi := i.isLt
    rw [slidePeak_succ] at hI
    dsimp [p,r] at *
    push_cast at hhi
    omega
  let G := shiftedLetters r
  have hG : StrictMono G := strictMono_shiftedLetters r
  have hright (m : ℕ) : RankWindowBounds I r G (t + total ((copies (inverse s) p).take m)) := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hPrefix p m
    intro i
    have hi := i.isLt
    rw [slidePeak_succ] at hI
    dsimp [G,t,p,r] at *
    unfold shiftedLetters
    split <;> push_cast at * <;> omega
  have hLeftTot : 0 + total (copies s (p+1)) = t := by
    simp [t,p,total_copies,hs]
    omega
  have hRightTot : t + total (copies (inverse s) p) = 1 := by
    simp [total_copies,total_inverse,hs,t,p]
    omega
  have hwL := rankWindowWalk I r id strictMono_id _ 0 hleft
  have hwR := rankWindowWalk I r G hG _ t hright
  have he := rankWindow_ext (hF := strictMono_id) (hG := hG)
    (hI := (show RankWindowBounds I r id (0+total (copies s (p+1))) from by
      simpa using hleft (copies s (p+1)).length))
    (hJ := (show RankWindowBounds I r G t from by simpa [total] using hright 0))
    (fun i => by
      rw [hLeftTot]
      change t + i.val = shiftedLetters r (t + i.val)
      unfold shiftedLetters
      rw [if_neg (by dsimp [r,t]; push_cast; omega)])
  rw [he] at hwL
  have hf := rankWindow_ext (hF := hG) (hG := strictMono_id)
    (hI := (show RankWindowBounds I r G (t + total (copies (inverse s) p)) from by
      simpa using hright (copies (inverse s) p).length))
    (hJ := headRankBounds I r (by dsimp [r]; omega))
    (fun i => by
      rw [hRightTot]
      change shiftedLetters r (1+i.val) = 0+i.val
      unfold shiftedLetters
      have hi := i.isLt
      rw [if_pos (by dsimp [r] at *; omega)]
      omega)
  rw [hf] at hwR
  rw [slideSigns_succ (Nat.zero_le n)]
  exact hwL.append hwR

theorem headWord_closed_walk (I : Finset ℕ) (n N : ℕ) (hn : n < N)
    (hI : slidePeak (n+1) + (n+1) + 2 ≤ I.card) :
    Walk Overlap (slideSigns 0 N)
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega)))
      (rankWindow I (n+1) id strictMono_id 0 (headRankBounds _ _ (by omega))) := by
  induction N, (Nat.succ_le_of_lt hn) using Nat.le_induction with
  | base => exact headWord_base_loop I n hI
  | succ N hN ih =>
      rw [slideSigns_succ (Nat.zero_le N)]
      exact (ih (by omega)).extend (N+2)

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesRankWindow

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesPaddedWalk
section
                                       

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem walk_of_sequence {V : Type*} (R : V → V → Prop) (s : List Bool)
    (p : ℕ → V) (h : ∀ m (hm : m < s.length), oriented R s[m] (p m) (p (m+1))) :
    Walk R s (p 0) (p s.length) := by
  induction s generalizing p with
  | nil => exact .nil _
  | cons b s ih =>
      have hstep : oriented R b (p 0) (p 1) := h 0 (by simp)
      have htail : Walk R s (p 1) (p (s.length+1)) := by
        apply ih (p := fun n => p (n+1))
        intro m hm
        exact h (m+1) (by simpa using hm)
      exact .cons hstep htail

theorem walk_sequence {V : Type*} {R : V → V → Prop} {s : List Bool} {x y : V}
    (h : Walk R s x y) :
    ∃ p : ℕ → V, p 0 = x ∧ p s.length = y ∧
      (∀ m (hm : m < s.length), oriented R s[m] (p m) (p (m+1))) := by
  induction h with
  | nil x => exact ⟨fun _ => x,rfl,rfl,fun _ h => by simp at h⟩
  | @cons b s x y z e h ih =>
      obtain ⟨p,hp0,hpEnd,hp⟩ := ih
      let q : ℕ → V := fun n => Nat.casesOn n x p
      refine ⟨q,rfl,hpEnd,fun m hm => ?_⟩
      cases m with
      | zero =>
          change oriented R b x (p 0)
          simpa only [hp0] using e
      | succ m =>
          have hm' : m < s.length := by simpa using hm
          exact hp m hm'

theorem prefix_total_succ (s : List Bool) {m : ℕ} (hm : m < s.length) :
    total (s.take (m+1)) = total (s.take m) + step s[m] := by
  induction s generalizing m with
  | nil => simp at hm
  | cons a s ih =>
      cases m with
      | zero => simp [total]
      | succ m =>
          have hms : m < s.length := by simpa using hm
          change step a + total (s.take (m+1)) =
            (step a + total (s.take m)) + step s[m]
          rw [ih hms, Int.add_assoc]

abbrev PaddedSlideWord (I : Finset ℕ) (r L : ℕ) :=
  {w : IncreasingWord I r // ∀ i, paddedLetter I L (w.val i)}

def paddedOverlap {I : Finset ℕ} {r L : ℕ} (v w : PaddedSlideWord I r L) : Prop :=
  Overlap v.val w.val

def RankPadding (I : Finset ℕ) (r L : ℕ) (F : ℤ → ℤ) (p : ℤ) : Prop :=
  ∀ i : Fin r, (L : ℤ) ≤ F (p + i.val) ∧ F (p + i.val) + (L : ℤ) < I.card

theorem RankPadding.bounds {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ} {p : ℤ}
    (h : RankPadding I r L F p) : RankWindowBounds I r F p := by
  intro i
  obtain ⟨hlo,hhi⟩ := h i
  omega

def paddedRankWindow (I : Finset ℕ) (r L : ℕ) (F : ℤ → ℤ) (hF : StrictMono F)
    (p : ℤ) (h : RankPadding I r L F p) : PaddedSlideWord I r L :=
  ⟨rankWindow I r F hF p h.bounds, fun i => by
    refine ⟨rankLetter_mem I _, ?_, ?_⟩
    · rw [rankWindow_rank]
      have := (h i).1
      omega
    · rw [rankWindow_rank]
      obtain ⟨hlo,hhi⟩ := h i
      omega⟩

theorem paddedRankWindow_ext {I : Finset ℕ} {r L : ℕ} {F G : ℤ → ℤ} {hF : StrictMono F}
    {hG : StrictMono G} {p q : ℤ} {hI : RankPadding I r L F p}
    {hJ : RankPadding I r L G q}
    (h : ∀ a : Fin r, F (p + a.val) = G (q + a.val)) :
    paddedRankWindow I r L F hF p hI = paddedRankWindow I r L G hG q hJ := by
  exact Subtype.ext (rankWindow_ext (hF := hF) (hG := hG)
    (hI := hI.bounds) (hJ := hJ.bounds) h)

theorem paddedRankWindow_overlap {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ}
    (hF : StrictMono F) (p : ℤ) (hI : RankPadding I r L F p) (hJ : RankPadding I r L F (p+1)) :
    paddedOverlap (paddedRankWindow I r L F hF p hI)
      (paddedRankWindow I r L F hF (p+1) hJ) :=
  rankWindow_overlap hF p hI.bounds hJ.bounds

def unitSlideSigns (e : ℤ) : List Bool :=
  List.replicate e.natAbs (decide (0 < e))

def paddedMove {I : Finset ℕ} {r L : ℕ} (e : ℤ) (v w : PaddedSlideWord I r L) : Prop :=
  Walk paddedOverlap (unitSlideSigns e) v w

theorem total_unitSlideSigns (e : ℤ) : total (unitSlideSigns e) = e := by
  rw [show unitSlideSigns e = copies [decide (0<e)] e.natAbs by
      rw [copies_eq_replicate_flatten]
      simp [unitSlideSigns]]
  rw [total_copies]
  by_cases he : 0 < e
  · simp [total,step,he]
    omega
  · simp [total,step,he]
    rw [abs_of_nonpos (le_of_not_gt he)]
    omega

theorem inverse_unitSlideSigns (e : ℤ) : inverse (unitSlideSigns e) = unitSlideSigns (-e) := by
  by_cases he : e = 0
  · simp [he,unitSlideSigns,inverse]
  · by_cases h : 0 < e
    · simp [unitSlideSigns,inverse,h,le_of_lt h]
    · simp [unitSlideSigns,inverse,h,show e < 0 by omega]

theorem prefix_total_unitSlideSigns (e : ℤ) (m : ℕ) :
    min 0 e ≤ total ((unitSlideSigns e).take m) ∧
      total ((unitSlideSigns e).take m) ≤ max 0 e := by
  have htake :
      (unitSlideSigns e).take m = copies [decide (0<e)] (min m e.natAbs) := by
    rw [copies_eq_replicate_flatten]
    simp [unitSlideSigns,List.take_replicate]
  rw [htake,total_copies]
  by_cases he : 0 < e
  · simp only [he, decide_true, total, List.map_singleton, List.sum_singleton,step,
      if_true,mul_one]
    omega
  · simp only [he, decide_false, total, List.map_singleton, List.sum_singleton,step,
      Bool.false_eq_true, if_false, Int.mul_neg, mul_one]
    omega

theorem paddedRankWindow_unitMove {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ}
    (hF : StrictMono F) (a e : ℤ) (hlo hhi : ℤ)
    (ha : hlo ≤ a ∧ a ≤ hhi) (hb : hlo ≤ a+e ∧ a+e ≤ hhi)
    (hPad : ∀ u, hlo ≤ u → u ≤ hhi → RankPadding I r L F u) :
    paddedMove e (paddedRankWindow I r L F hF a (hPad a ha.1 ha.2))
      (paddedRankWindow I r L F hF (a+e) (hPad (a+e) hb.1 hb.2)) := by
  let s := unitSlideSigns e
  let position m := a + total (s.take m)
  have hbound (m : ℕ) : hlo ≤ position m ∧ position m ≤ hhi := by
    obtain ⟨h₁,h₂⟩ := prefix_total_unitSlideSigns e m
    dsimp [position,s]
    omega
  let w m := paddedRankWindow I r L F hF (position m) (hPad _ (hbound m).1 (hbound m).2)
  have hw0 : w 0 = paddedRankWindow I r L F hF a (hPad a ha.1 ha.2) :=
    paddedRankWindow_ext (fun _ => by simp [position,total])
  have hwEnd : w s.length =
      paddedRankWindow I r L F hF (a+e) (hPad (a+e) hb.1 hb.2) :=
    paddedRankWindow_ext (fun _ => by simp [position,s,total_unitSlideSigns])
  unfold paddedMove
  change Walk paddedOverlap s .. 
  rw [← hw0, ← hwEnd]
  apply walk_of_sequence
  intro m hm
  have heq : position (m+1) = position m + step s[m] := by
    dsimp [position]
    rw [prefix_total_succ s hm,Int.add_assoc]
  cases hb' : s[m]
  · have hx : position (m+1)+1 = position m := by simp [heq,hb',step]
    have hp : RankPadding I r L F (position (m+1)+1) :=
      hPad _ (by simpa only [hx] using (hbound m).1) (by simpa only [hx] using (hbound m).2)
    have hh := paddedRankWindow_overlap hF (position (m+1)) (hPad _ (hbound (m+1)).1 (hbound (m+1)).2) hp
    have hh' : paddedRankWindow I r L F hF (position (m+1)+1) hp = w m :=
      paddedRankWindow_ext fun _ => by rw [hx]
    rw [hh'] at hh
    simpa [oriented,hb',w] using hh
  · have hx : position (m+1) = position m + 1 := by simp [heq,hb',step]
    have hp : RankPadding I r L F (position m+1) :=
      hPad _ (by simpa only [← hx] using (hbound (m+1)).1) (by simpa only [← hx] using (hbound (m+1)).2)
    have hh := paddedRankWindow_overlap hF (position m) (hPad _ (hbound m).1 (hbound m).2) hp
    have hh' : paddedRankWindow I r L F hF (position m+1) hp = w (m+1) :=
      paddedRankWindow_ext fun _ => by rw [hx]
    rw [hh'] at hh
    simpa [oriented,hb',w] using hh

theorem paddedRankWindow_macroWalk {I : Finset ℕ} {r L : ℕ} {F : ℤ → ℤ}
    (hF : StrictMono F) (p e : ℤ) (s : List Bool) (lo hi : ℤ)
    (hPosition : ∀ m, lo ≤ p + e * total (s.take m) ∧ p + e * total (s.take m) ≤ hi)
    (hPad : ∀ u, lo ≤ u → u ≤ hi → RankPadding I r L F u) :
    Walk (paddedMove e) s
      (paddedRankWindow I r L F hF p
        (hPad p (by simpa [total] using (hPosition 0).1) (by simpa [total] using (hPosition 0).2)))
      (paddedRankWindow I r L F hF (p+e*total s)
        (hPad _ (by simpa using (hPosition s.length).1) (by simpa using (hPosition s.length).2))) := by
  let atPos m := p + e * total (s.take m)
  let w m := paddedRankWindow I r L F hF (atPos m)
      (hPad _ (hPosition m).1 (hPosition m).2)
  have hp0 : lo ≤ p ∧ p ≤ hi := by simpa [total] using hPosition 0
  have hpEnd : lo ≤ p+e*total s ∧ p+e*total s ≤ hi := by simpa using hPosition s.length
  have hw0 : w 0 = paddedRankWindow I r L F hF p (hPad p hp0.1 hp0.2) :=
    paddedRankWindow_ext fun _ => by simp [atPos,total]
  have hwEnd : w s.length = paddedRankWindow I r L F hF (p+e*total s)
      (hPad _ hpEnd.1 hpEnd.2) := paddedRankWindow_ext fun _ => by simp [atPos]
  rw [← hw0,← hwEnd]
  apply walk_of_sequence
  intro m hm
  have heq : atPos (m+1) = atPos m + e * step s[m] := by
    dsimp [atPos]
    rw [prefix_total_succ s hm,mul_add,Int.add_assoc]
  cases hs : s[m]
  · have hEq : atPos m = atPos (m+1)+e := by rw [heq,hs]; simp [step]
    have hd : lo ≤ atPos (m+1)+e ∧ atPos (m+1)+e ≤ hi := by
      simpa only [← hEq] using hPosition m
    have hh := paddedRankWindow_unitMove hF (atPos (m+1)) e lo hi (hPosition (m+1)) hd hPad
    have hh' : paddedRankWindow I r L F hF (atPos (m+1)+e) (hPad _ hd.1 hd.2) = w m :=
      paddedRankWindow_ext (fun _ => by rw [← hEq])
    rw [hh'] at hh
    simpa [oriented,hs,w] using hh
  · have hEq : atPos (m+1) = atPos m + e := by rw [heq,hs]; simp [step]
    have hd : lo ≤ atPos m+e ∧ atPos m+e ≤ hi := by
      simpa only [← hEq] using hPosition (m+1)
    have hh := paddedRankWindow_unitMove hF (atPos m) e lo hi (hPosition m) hd hPad
    have hh' : paddedRankWindow I r L F hF (atPos m+e) (hPad _ hd.1 hd.2) = w (m+1) :=
      paddedRankWindow_ext (fun _ => by rw [← hEq])
    rw [hh'] at hh
    simpa [oriented,hs,w] using hh

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesPaddedWalk

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesCorridorLabels
section
                                       
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def corridorBaseLabel (b : ℕ) (t : ℤ) : ℤ := (b : ℤ) + 4*t

/-- The original side uses equally spaced ranks. The other side has a changed
middle letter or a slid window, with an increasing extension beyond it. -/
def initialCorridorLabel (b n : ℕ) (useSlide marked : Bool) (t : ℤ) : ℤ :=
  if marked then
    if useSlide then
      if 0 ≤ t ∧ t < (n : ℤ)+1 then corridorBaseLabel b (t+1)
      else if t = (n : ℤ)+1 then corridorBaseLabel b t + 1
      else corridorBaseLabel b t
    else corridorBaseLabel b t + if t = ((n/2 : ℕ) : ℤ) then 1 else 0
  else corridorBaseLabel b t

theorem initialCorridorLabel_bounds (b n : ℕ) (useSlide marked : Bool) (t : ℤ) :
    (b : ℤ)+4*t ≤ initialCorridorLabel b n useSlide marked t ∧
      initialCorridorLabel b n useSlide marked t ≤ (b : ℤ)+4*t+4 := by
  unfold initialCorridorLabel corridorBaseLabel
  split_ifs <;> omega

theorem initialCorridorLabel_strictMono (b n : ℕ) (useSlide marked : Bool) :
    StrictMono (initialCorridorLabel b n useSlide marked) := by
  intro t u h
  unfold initialCorridorLabel corridorBaseLabel
  split_ifs <;> omega

/-- After the turnaround both paths use the same labelling. -/
def returnCorridorLabel (b n : ℕ) (e t : ℤ) : ℤ :=
  if 0 < e then
    if t < ((n:ℤ)+3)*e then corridorBaseLabel b (t-e) else corridorBaseLabel b t
  else
    if t < e then corridorBaseLabel b t else corridorBaseLabel b (t-e)

theorem returnCorridorLabel_strictMono (b n : ℕ) (e : ℤ) :
    StrictMono (returnCorridorLabel b n e) := by
  intro t u h
  unfold returnCorridorLabel corridorBaseLabel
  split_ifs <;> omega

theorem returnedLabel_eq_initial (b n : ℕ) (e : ℤ) (q : Fin (n+1)) :
    returnCorridorLabel b n e (e+q.val) = corridorBaseLabel b q.val := by
  unfold returnCorridorLabel
  by_cases he : 0 < e
  · have hmul : (n : ℤ)+2 ≤ ((n : ℤ)+2)*e := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ e by omega)
        (show (0:ℤ) ≤ (n:ℤ)+2 by omega)
    have hsplit : ((n:ℤ)+3)*e = ((n:ℤ)+2)*e+e := by ring
    have hq := q.isLt
    rw [if_pos he,if_pos (by rw [hsplit]; omega)]
    congr 1
    omega
  · rw [if_neg he,if_neg (by have hq := q.isLt; omega)]
    congr 1
    omega

theorem turnaroundLabels_agree (b n : ℕ) (useSlide marked : Bool)
    {e : ℤ} (he : e ≠ 0) (q : Fin (n+1)) :
    initialCorridorLabel b n useSlide marked (((n:ℤ)+3)*e + q.val) =
      returnCorridorLabel b n e (((n:ℤ)+3)*e + q.val) := by
  let t := ((n:ℤ)+3)*e + (q.val:ℤ)
  have hq := q.isLt
  by_cases hepos : 0 < e
  · have hmul : (n : ℤ)+3 ≤ ((n : ℤ)+3)*e := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ e by omega)
        (show (0:ℤ) ≤ (n:ℤ)+3 by omega)
    have ht : (n:ℤ)+1 < t := by dsimp [t]; omega
    have htm : ¬ t < ((n:ℤ)+3)*e := by dsimp [t]; omega
    change initialCorridorLabel b n useSlide marked t = returnCorridorLabel b n e t
    unfold initialCorridorLabel returnCorridorLabel
    have hmid : ¬ t = (n:ℤ)/2 := by omega
    simp [hepos,htm,show ¬ (0 ≤ t ∧ t < (n:ℤ)+1) by omega,
      show ¬ t = (n:ℤ)+1 by omega,hmid] <;> omega
  · have hmul : ((n:ℤ)+2)*e ≤ -((n:ℤ)+2) := by
      simpa using mul_le_mul_of_nonneg_left (show e ≤ (-1:ℤ) by omega)
        (show (0:ℤ) ≤ (n:ℤ)+2 by omega)
    have hsplit : ((n:ℤ)+3)*e = ((n:ℤ)+2)*e+e := by ring
    have ht : t < e := by dsimp [t]; rw [hsplit]; omega
    have htneg : t < 0 := by omega
    change initialCorridorLabel b n useSlide marked t = returnCorridorLabel b n e t
    simp [initialCorridorLabel,returnCorridorLabel,hepos,ht,
      show ¬ 0 ≤ t by omega, show ¬ t = (n:ℤ)+1 by omega,
      show ¬ t = (n:ℤ)/2 by omega]

def corridorRadius (n : ℕ) (K : ℕ → ℕ) : ℕ :=
  (slidePeak (n+1)+1)*K n

theorem corridorPadding_slack {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) :
    4*(corridorRadius n K + (n+1) + K n)+4+slideLength N+1 ≤ b n := by
  have hL := slideLength_monotone hn
  have hb := hBounds.2.2.2 n
  rw [Nat.mul_assoc] at hb
  have hA : corridorRadius n K + (n+1) + K n ≤
      (slidePeak (n+1)+(n+1)+2)*(K n+1) := by
    unfold corridorRadius
    have hh : 0 ≤ (n+1)*K n := Nat.zero_le _
    nlinarith
  omega

theorem nearCenter_is_padding {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1)
    {z : ℤ} (hlo : (b n:ℤ)-4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)-4 ≤ z)
    (hhi : z ≤ (b n:ℤ)+4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)+4) :
    (slideLength N:ℤ) ≤ z ∧ z+(slideLength N:ℤ) < I.card := by
  have hSlack := corridorPadding_slack hBounds hn
  have hSlack' : 4*((corridorRadius n K:ℤ)+(n:ℤ)+1+K n)+4+(slideLength N:ℤ)+1 ≤ b n := by
    exact_mod_cast hSlack
  rw [hI]
  push_cast
  omega

theorem padding_initialCorridor {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1) (useSlide marked : Bool) (p : ℤ)
    (hp : -(corridorRadius n K : ℤ) ≤ p ∧ p ≤ corridorRadius n K) :
    RankPadding I (n+1) (slideLength N) (initialCorridorLabel (b n) n useSlide marked) p := by
  intro q
  obtain ⟨hlo,hhi⟩ := initialCorridorLabel_bounds (b n) n useSlide marked (p+(q.val:ℤ))
  have hq := q.isLt
  exact nearCenter_is_padding hBounds hn hI (by omega) (by omega)

theorem padding_returnCorridor {b K : ℕ → ℕ} (hBounds : slideBounds b K) {N n : ℕ}
    (hn : N ≤ n) {I : Finset ℕ} (hI : I.card = 2*b n+1) (e p : ℤ)
    (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (hp : -(corridorRadius n K : ℤ) ≤ p ∧ p ≤ corridorRadius n K) :
    RankPadding I (n+1) (slideLength N) (returnCorridorLabel (b n) n e) p := by
  intro q
  apply nearCenter_is_padding hBounds hn hI <;>
  unfold returnCorridorLabel corridorBaseLabel <;>
  have hq := q.isLt <;>
  split_ifs <;> omega

theorem corridorRankWindow_at_zero {k : ℕ} (b : ℕ → ℕ) (j₀ j : Fin k)
    (useSlide second : Bool) (n : ℕ) (q : Fin (n+1)) :
    (initialCorridorLabel (b n) n useSlide (decide (second=true ∧ j=j₀)) (q.val:ℤ)).toNat =
    corridorRank b j₀ useSlide second n j q.val := by
  unfold initialCorridorLabel corridorRank corridorBaseLabel
  have hq := q.isLt
  by_cases h : second = true ∧ j=j₀
  · cases useSlide with
    | false =>
        by_cases hm : q.val = n/2
        · have hm' : (q.val:ℤ) = (n:ℤ)/2 := by omega
          simp [h,hm,hm'] <;> omega
        · have hm' : (q.val:ℤ) ≠ (n:ℤ)/2 := by omega
          simp [h,hm,hm'] <;> omega
    | true =>
        have hq' : (q.val:ℤ) < (n:ℤ)+1 := by omega
        simp [h,hq'] <;> omega
  · simp [h]
    omega

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesCorridorLabels

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesCorridorShell
section
                                           

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

theorem controlled_mul_position {K M : ℕ} {e z : ℤ}
    (he : -(K : ℤ) ≤ e ∧ e ≤ K) (hz : 0 ≤ z ∧ z ≤ M) :
    -((M : ℤ)*K) ≤ e*z ∧ e*z ≤ (M:ℤ)*K := by
  have hK : (0:ℤ) ≤ K := by positivity
  constructor
  · calc
      -((M:ℤ)*K) = (-(K:ℤ))*(M:ℤ) := by ring
      _ ≤ (-(K:ℤ))*z := mul_le_mul_of_nonpos_left hz.2 (by omega)
      _ ≤ e*z := mul_le_mul_of_nonneg_right he.1 hz.1
  · calc
      e*z ≤ (K:ℤ)*z := mul_le_mul_of_nonneg_right he.2 hz.1
      _ ≤ (K:ℤ)*M := mul_le_mul_of_nonneg_left hz.2 hK
      _ = (M:ℤ)*K := Int.mul_comm ..

theorem radius_controls_mul_position {n K0 : ℕ} (K : ℕ → ℕ) {e z : ℤ}
    (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (hz : 0 ≤ z ∧ z ≤ K0) (hPeak : K0 ≤ slidePeak (n+1)) :
    -(corridorRadius n K : ℤ) ≤ e*z ∧ e*z ≤ corridorRadius n K := by
  obtain ⟨hlo,hhi⟩ := controlled_mul_position he hz
  have hle : (K0:ℤ)*K n ≤ corridorRadius n K := by
    exact_mod_cast (Nat.mul_le_mul_right (K n) (hPeak.trans (Nat.le_succ _)))
  omega

def corridorStartWord {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1) (useSlide marked : Bool) :
    PaddedSlideWord I (n+1) (slideLength N) :=
  paddedRankWindow I (n+1) (slideLength N)
    (initialCorridorLabel (b n) n useSlide marked)
    (initialCorridorLabel_strictMono (b n) n useSlide marked) 0
    (padding_initialCorridor hBounds hn hI useSlide marked 0 (by constructor <;> omega))

theorem corridorStartWord_rank {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1) (useSlide marked : Bool)
    (q : Fin (n+1)) :
    alphabetRank I (corridorStartWord hBounds hn I hI useSlide marked |>.val.val q) =
      (initialCorridorLabel (b n) n useSlide marked (q.val:ℤ)).toNat := by
  unfold corridorStartWord paddedRankWindow
  simpa only [rankWindow_rank,zero_add]

theorem corridorWord_processed {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (useSlide marked : Bool) (e : ℤ) (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (he0 : marked = true → e ≠ 0) :
    Walk (paddedMove e) (slideSigns N (n+1))
      (corridorStartWord hBounds hn I hI useSlide marked)
      (corridorStartWord hBounds hn I hI useSlide false) := by
  by_cases hz : e=0
  · have hnmark : marked = false := by
      cases marked
      · rfl
      · exact (he0 rfl hz).elim
    subst marked
    subst e
    apply walk_of_sequence (p := fun _ => corridorStartWord hBounds hn I hI useSlide false)
    intro m hm
    cases hs : (slideSigns N (n+1))[m] <;>
      simpa [oriented,hs,paddedMove,unitSlideSigns] using
        (Walk.nil (R := paddedOverlap) (corridorStartWord hBounds hn I hI useSlide false))
  let s := slideSigns N n
  let p := n+2
  let a : ℤ := ((n:ℤ)+3)*e
  let F := initialCorridorLabel (b n) n useSlide marked
  let G := returnCorridorLabel (b n) n e
  let r := n+1
  let L := slideLength N
  let rad : ℤ := corridorRadius n K
  have hs : total s = 1 := total_slideSigns N n
  have hPrefix := prefix_slideSigns hn
  have hLeft (m : ℕ) :
      -rad ≤ 0+e*total ((copies s (p+1)).take m) ∧
        0+e*total ((copies s (p+1)).take m) ≤ rad := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_forward s hs hPrefix (Nat.succ_pos p) m
    have hB : total ((copies s (p+1)).take m) ≤ (slidePeak (n+1):ℤ) := by
      change total ((copies s p.succ).take m) ≤ (slidePeak (n+1):ℤ)
      rw [slidePeak_succ]
      push_cast
      push_cast at hhi
      dsimp [p] at *
      omega
    simpa [rad] using radius_controls_mul_position K he ⟨hlo,hB⟩ (le_refl _)
  have hRight (m : ℕ) :
      -rad ≤ a+e*total ((copies (inverse s) p).take m) ∧
        a+e*total ((copies (inverse s) p).take m) ≤ rad := by
    obtain ⟨hlo,hhi⟩ := prefix_copies_inverse s hs hPrefix p m
    let z := (n:ℤ)+3 + total ((copies (inverse s) p).take m)
    have hOK : 0 ≤ z ∧ z ≤ (slidePeak (n+1):ℤ) := by
      dsimp [p,z] at *
      rw [slidePeak_succ]
      push_cast at *
      omega
    have hmul := radius_controls_mul_position K he hOK (le_refl _)
    have hReassoc : a+e*total ((copies (inverse s) p).take m) = e*z := by
      simp [a,z]
      ring
    rw [hReassoc]
    exact hmul
  have hpF : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r L F x :=
    fun x ha hb => padding_initialCorridor hBounds hn hI useSlide marked x ⟨ha,hb⟩
  have hpG : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r L G x :=
    fun x ha hb => padding_returnCorridor hBounds hn hI e x he ⟨ha,hb⟩
  have hTotalL : 0+e*total (copies s (p+1)) = a := by
    simp [total_copies,hs,a,p]
    push_cast
    ring
  have hTotalR : a+e*total (copies (inverse s) p) = e := by
    simp [total_copies,total_inverse,hs,a,p]
    push_cast
    ring
  have hwL := paddedRankWindow_macroWalk (initialCorridorLabel_strictMono (b n) n useSlide marked)
    0 e (copies s (p+1)) (-rad) rad hLeft hpF
  have hwR := paddedRankWindow_macroWalk (returnCorridorLabel_strictMono (b n) n e)
    a e (copies (inverse s) p) (-rad) rad hRight hpG
  have hLeftEnd : RankPadding I r L F (0+e*total (copies s (p+1))) := hpF _
    (by simpa using (hLeft (copies s (p+1)).length).1)
    (by simpa using (hLeft (copies s (p+1)).length).2)
  have hRightStart : RankPadding I r L G a := hpG _
    (by simpa [total] using (hRight 0).1) (by simpa [total] using (hRight 0).2)
  have hRightEnd : RankPadding I r L G (a+e*total (copies (inverse s) p)) := hpG _
    (by simpa using (hRight (copies (inverse s) p).length).1)
    (by simpa using (hRight (copies (inverse s) p).length).2)
  have hGlue :=
    paddedRankWindow_ext (hF := initialCorridorLabel_strictMono (b n) n useSlide marked)
      (hG := returnCorridorLabel_strictMono (b n) n e) (hI := hLeftEnd)
      (hJ := hRightStart) (fun q => by
        rw [hTotalL]
        exact turnaroundLabels_agree (b n) n useSlide marked hz q)
  have hEnd :=
    paddedRankWindow_ext (hF := returnCorridorLabel_strictMono (b n) n e)
      (hG := initialCorridorLabel_strictMono (b n) n useSlide false) (hI := hRightEnd)
      (hJ := padding_initialCorridor hBounds hn hI useSlide false 0 (by constructor <;> omega))
      (fun q => by
        rw [hTotalR]
        simpa [initialCorridorLabel] using returnedLabel_eq_initial (b n) n e q)
  rw [hGlue] at hwL
  rw [hEnd] at hwR
  rw [slideSigns_succ hn]
  exact hwL.append hwR

theorem walk_replay_of_common_endpoint {V : Type*} {R : V → V → Prop}
    {s : List Bool} {x y : V} (hx : Walk R s x x) (hy : Walk R s y x) (r : ℕ) :
    Walk R (extendSigns s r) y x := (hy.append (hx.repeat r)).append (hx.reverse.repeat r)

theorem corridorWord_walk {b K : ℕ → ℕ} (hBounds : slideBounds b K)
    {N n : ℕ} (hn : N ≤ n) (I : Finset ℕ) (hI : I.card = 2*b n+1)
    (useSlide marked : Bool) (e : ℤ) (he : -(K n : ℤ) ≤ e ∧ e ≤ K n)
    (he0 : marked = true → e ≠ 0) (l : ℕ) (hl : N ≤ l) :
    ∃ z : PaddedSlideWord I (n+1) (slideLength N),
      Walk (paddedMove e) (slideSigns N l) (corridorStartWord hBounds hn I hI useSlide marked) z ∧
      (n < l → z = corridorStartWord hBounds hn I hI useSlide false) := by
  by_cases hnl : n < l
  · refine ⟨corridorStartWord hBounds hn I hI useSlide false,?_,fun _ => rfl⟩
    have hproc (side : Bool) (hside : side = true → e ≠ 0) :=
      corridorWord_processed hBounds hn I hI useSlide side e he hside
    have hx : Walk (paddedMove e) (slideSigns N (n+1))
        (corridorStartWord hBounds hn I hI useSlide false)
        (corridorStartWord hBounds hn I hI useSlide false) :=
      hproc false (by simp)
    have hy := hproc marked he0
    have hb : n + 1 ≤ l := by omega
    clear hl hnl
    induction l, hb using Nat.le_induction with
    | base => exact hy
    | succ l hl ih =>
        have hloop (r : ℕ) (hr : n+1 ≤ r) :
            Walk (paddedMove e) (slideSigns N r) (corridorStartWord hBounds hn I hI useSlide false)
              (corridorStartWord hBounds hn I hI useSlide false) := by
          induction r, hr using Nat.le_induction with
          | base => exact hx
          | succ r hr hr' =>
              rw [slideSigns_succ (by omega : N ≤ r)]
              exact hr'.extend (r+2)
        rw [slideSigns_succ (by omega : N ≤ l)]
        exact walk_replay_of_common_endpoint (hloop l hl) ih (l+2)
  · let F := initialCorridorLabel (b n) n useSlide marked
    let rad : ℤ := corridorRadius n K
    let r := n+1
    have hB (m : ℕ) : -rad ≤ 0+e*total ((slideSigns N l).take m) ∧
        0+e*total ((slideSigns N l).take m) ≤ rad := by
      simpa [rad] using radius_controls_mul_position K he (prefix_slideSigns hl m)
        (slidePeak_monotone (show l ≤ n+1 by omega))
    have hp : ∀ x, -rad ≤ x → x ≤ rad → RankPadding I r (slideLength N) F x :=
      fun x ha hb => padding_initialCorridor hBounds hn hI useSlide marked x ⟨ha,hb⟩
    have hw := paddedRankWindow_macroWalk (initialCorridorLabel_strictMono (b n) n useSlide marked)
      0 e (slideSigns N l) (-rad) rad hB hp
    exact ⟨_,hw,fun h => (hnl h).elim⟩

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesCorridorShell

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesTailData
section
                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev CorridorTail {k : ℕ} (I : SlideAlphabets k) (N : ℕ) (j : Fin k) :=
  ∀ n : {n : ℕ // N ≤ n}, PaddedSlideWord (I n.val j) (n.val+1) (slideLength N)

abbrev CorridorTailProduct {k : ℕ} (I : SlideAlphabets k) (N : ℕ) :=
  ∀ j : Fin k, CorridorTail I N j

noncomputable def corridorTester {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) : TesterSpace k :=
  slideBoxDecode hI (fun n j =>
    if h : N ≤ n then
      ⟨fun q => (w j ⟨n,h⟩).val.val ⟨q.val,by simpa only [Nat.zero_add] using q.isLt⟩,
        fun _ _ hq => (w j ⟨n,h⟩).val.property.1 hq,
        fun _ => (w j ⟨n,h⟩).val.property.2 _⟩
    else slideBoxEncode hHead n j)

theorem corridorTester_mem {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) : corridorTester hI hHead w ∈ slideBox I :=
  slideBoxDecode_mem hI _

theorem corridorTester_tail_word {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) (j : Fin k) (n : ℕ) (hn : N ≤ n) :
    shellWord ((corridorTester hI hHead w) j) n = (w j ⟨n,hn⟩).val.val := by
  funext q
  unfold corridorTester
  rw [slideBoxDecode_shell]
  simp [hn]

theorem corridorTester_head_word {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    (w : CorridorTailProduct I N) :
    agreeBefore N (corridorTester hI hHead w) head := by
  intro n hn j
  funext q
  unfold corridorTester
  rw [slideBoxDecode_shell]
  simp [Nat.not_le_of_lt hn,slideBoxEncode]

theorem corridorTester_paddedSlide {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {head : TesterSpace k} (hHead : head ∈ slideBox I)
    {x y : CorridorTailProduct I N} (j : Fin k) (hOther : ∀ i, i ≠ j → x i = y i)
    (hMove : ∀ n : {n : ℕ // N ≤ n}, paddedOverlap (x j n) (y j n)) :
    paddedSlide I N j (corridorTester hI hHead x) (corridorTester hI hHead y) := by
  have hInit : agreeBefore N (corridorTester hI hHead x) (corridorTester hI hHead y) :=
    fun n hn i => (corridorTester_head_word hI hHead x n hn i).trans
      (corridorTester_head_word hI hHead y n hn i).symm
  refine ⟨corridorTester_mem hI hHead x,corridorTester_mem hI hHead y,⟨hInit,?_,?_⟩,?_⟩
  · intro i hi
    apply shellWords_injective
    intro n
    by_cases hn : N ≤ n
    · rw [corridorTester_tail_word hI hHead x i n hn,corridorTester_tail_word hI hHead y i n hn,hOther i hi]
    · exact hInit n (Nat.lt_of_not_le hn) i
  · intro n hn q
    rw [corridorTester_tail_word hI hHead x j n hn,corridorTester_tail_word hI hHead y j n hn]
    exact (hMove ⟨n,hn⟩).1 q.castSucc q.succ rfl
  · intro n hn q
    rw [corridorTester_tail_word hI hHead x j n hn,corridorTester_tail_word hI hHead y j n hn]
    exact ⟨(x j ⟨n,hn⟩).property q,(y j ⟨n,hn⟩).property q⟩

def canonicalCorridorTail {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    (N : ℕ) (j₀ : Fin k) (useSlide second : Bool) : CorridorTailProduct I N :=
  fun j n => corridorStartWord hBounds n.property (I n.val j) (hI.1 n.val j) useSlide
    (decide (second = true ∧ j = j₀))

theorem canonicalCorridorTail_tester_eq {k : ℕ} {I : SlideAlphabets k} {N : ℕ} {b K : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K)
    {head : TesterSpace k} (hHead : head ∈ slideBox I) (j₀ : Fin k) (useSlide second : Bool)
    (x : TesterSpace k) (hx : x ∈ slideBox I) (hInit : agreeBefore N x head)
    (hrank : ∀ n ≥ N, ∀ j : Fin k, ∀ q : Fin (n+1),
      alphabetRank (I n j) (shellWord (x j) n q) = corridorRank b j₀ useSlide second n j q.val) :
    corridorTester hI hHead (canonicalCorridorTail hI hBounds N j₀ useSlide second) = x := by
  let w := canonicalCorridorTail hI hBounds N j₀ useSlide second
  funext j
  apply shellWords_injective
  intro n
  by_cases hn : N ≤ n
  · funext q
    apply alphabetRank_injectiveOn (I n j) (corridorTester_mem hI hHead w n j q) (hx n j q)
    rw [hrank n hn j q, corridorTester_tail_word hI hHead w j n hn]
    change alphabetRank (I n j)
      (corridorStartWord hBounds hn (I n j) (hI.1 n j) useSlide
        (decide (second = true ∧ j = j₀)) |>.val.val q) = _
    rw [corridorStartWord_rank,corridorRankWindow_at_zero]
  · exact (corridorTester_head_word hI hHead w n (Nat.lt_of_not_le hn) j).trans
      (hInit n (Nat.lt_of_not_le hn) j).symm

theorem canonicalCorridorTail_tester_pair {k : ℕ} {I : SlideAlphabets k} {b K : ℕ → ℕ}
    {head : TesterSpace k} {N : ℕ} {j₀ : Fin k} {useSlide : Bool} {x y : TesterSpace k}
    (hPair : corridorPair I head b N j₀ useSlide x y)
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (hHead : head ∈ slideBox I) :
    corridorTester hI hHead (canonicalCorridorTail hI hBounds N j₀ useSlide false) = x ∧
      corridorTester hI hHead (canonicalCorridorTail hI hBounds N j₀ useSlide true) = y := by
  obtain ⟨hx,hy,hxHead,hyHead,hRanks⟩ := hPair
  refine ⟨canonicalCorridorTail_tester_eq hI hBounds hHead j₀ _ _ x hx hxHead ?_,
    canonicalCorridorTail_tester_eq hI hBounds hHead j₀ _ _ y hy hyHead ?_⟩
  · intro n hn j q
    simpa [corridorRank] using (hRanks n hn j q).1
  · intro n hn j q
    have h := (hRanks n hn j q).2
    by_cases hJ : j=j₀
    · cases useSlide <;> simp [corridorRank,hJ] at * <;> omega
    · simpa [corridorRank,hJ] using h

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesTailData

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesTransportUnits
section
                                     
                                 

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def quadrantOfIntSite {D : ℕ} (v : IntSite D) : Quadrant D := fun i => (v i).toNat

def siteShiftBy {D : ℕ} (v t : IntSite D) (n : ℤ) : IntSite D := fun i => v i+n*t i

theorem symbol_of_cropWitness {D : ℕ} {A : Type*} {x y : Quadrant D → A} {a b : Quadrant D}
    (h : forward a x = forward b y) (v : IntSite D)
    (hv : ∀ i, (a i : ℤ) ≤ v i) :
    x (quadrantOfIntSite v) =
      y (quadrantOfIntSite (fun i => v i+((b i:ℤ)-(a i:ℤ)))) := by
  let w : Quadrant D := fun i => (v i).toNat-a i
  have he : x (w+a) = y (w+b) := congrFun h w
  have ha : w+a = quadrantOfIntSite v := by
    funext i
    change (v i).toNat - a i + a i = (v i).toNat
    have := hv i
    omega
  have hb : w+b = quadrantOfIntSite (fun i => v i+((b i:ℤ)-(a i:ℤ))) := by
    funext i
    change (v i).toNat - a i + b i = (v i+((b i:ℤ)-(a i:ℤ))).toNat
    have := hv i
    omega
  rw [ha,hb] at he
  exact he

def paddedTailAdjacent {k N : ℕ} {I : SlideAlphabets k} (j : Fin k)
    (X Y : CorridorTailProduct I N) : Prop :=
  (∀ i : Fin k, i ≠ j → X i = Y i) ∧
    ∀ n : {n : ℕ // N ≤ n}, paddedOverlap (X j n) (Y j n)

theorem one_component_corridor {k N : ℕ} {I : SlideAlphabets k}
    {j : Fin k} {X Y : CorridorTailProduct I N} {e : ℤ}
    (hOther : ∀ i, i ≠ j → X i = Y i)
    (hWalk : ∀ n : {n : ℕ // N ≤ n}, paddedMove e (X j n) (Y j n)) :
    Walk (paddedTailAdjacent j) (unitSlideSigns e) X Y := by
  classical
  let update (w : CorridorTail I N j) : CorridorTailProduct I N := Function.update X j w
  have hw : Walk (fun x y : CorridorTail I N j => ∀ n, paddedOverlap (x n) (y n))
      (unitSlideSigns e) (X j) (Y j) := Walk.pi hWalk
  have hm := hw.map update (fun U V huv => show paddedTailAdjacent j (update U) (update V) from
    ⟨fun i hi => by simp [update,Function.update_of_ne hi],fun n => by simpa [update] using huv n⟩)
  have hX : update (X j) = X := Function.update_eq_self _ _
  have hY : update (Y j) = Y := by
    funext i
    by_cases hi : i=j
    · subst i
      simp [update]
    · simp [update,Function.update_of_ne hi,hOther i hi]
  rwa [hX,hY] at hm

theorem paddedTail_edge_transport {k D : ℕ} {A : Type*} {f : TesterSpace k → Quadrant D → A}
    {code : A → Cantor} {b Q : ℕ → ℕ} {I : SlideAlphabets k}
    {head : TesterSpace k} {N : ℕ} {a b' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a b')
    (j : Fin k) {X Y : CorridorTailProduct I N} {sgn : Bool}
    (hAdj : oriented (paddedTailAdjacent j) sgn X Y) (v : IntSite D)
    (hv : ∀ i, (cropBound N:ℤ) ≤ v i) :
    let t : IntSite D := fun i => slideMatrix a b' i j
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite (siteShiftBy v t (step sgn))) := by
  dsimp only
  have hCrop j i := hStab.2.2.2.2.2.1 j i
  cases sgn
  · have hSlide := corridorTester_paddedSlide hStab.1 hStab.2.1 j hAdj.1 hAdj.2
    have hW := hStab.2.2.2.2.2.2 j _ _ (corridorTester_head_word hStab.1 hStab.2.1 Y) hSlide
    have hEq := symbol_of_cropWitness hW.symm v (fun i =>
      (show (b' j i:ℤ) ≤ cropBound N by exact_mod_cast (hCrop j i).2).trans (hv i))
    convert hEq using 2
    funext i
    unfold quadrantOfIntSite siteShiftBy slideMatrix step
    simp
  · have hSlide := corridorTester_paddedSlide hStab.1 hStab.2.1 j hAdj.1 hAdj.2
    have hW := hStab.2.2.2.2.2.2 j _ _ (corridorTester_head_word hStab.1 hStab.2.1 X) hSlide
    have hEq := symbol_of_cropWitness hW v (fun i =>
      (show (a j i:ℤ) ≤ cropBound N by exact_mod_cast (hCrop j i).1).trans (hv i))
    have hSite :
        siteShiftBy v (fun i => slideMatrix a b' i j) (step true) =
          (fun i => v i+((b' j i:ℤ)-(a j i:ℤ))) := by
      funext i
      simp [siteShiftBy,slideMatrix,step]
    rw [hSite]
    exact hEq

theorem paddedTail_walk_transport {k D : ℕ} {A : Type*} {f : TesterSpace k → Quadrant D → A}
    {code : A → Cantor} {b Q : ℕ → ℕ} {I : SlideAlphabets k}
    {head : TesterSpace k} {N : ℕ} {a b' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a b')
    (j : Fin k) {X Y : CorridorTailProduct I N} {s : List Bool}
    (hWalk : Walk (paddedTailAdjacent j) s X Y) (v : IntSite D)
    (hv : ∀ m i, (cropBound N:ℤ) ≤ siteShiftBy v (fun i => slideMatrix a b' i j)
      (total (s.take m)) i) :
    let t : IntSite D := fun i => slideMatrix a b' i j
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite (siteShiftBy v t (total s))) := by
  let t : IntSite D := fun i => slideMatrix a b' i j
  change _ = f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite (siteShiftBy v t (total s)))
  induction hWalk generalizing v with
  | nil w =>
      have hz : siteShiftBy v t 0 = v := by
        funext i
        simp [siteShiftBy]
      rw [show total [] = 0 from rfl,hz]
  | @cons sign s X Y Z he hTail ih =>
      let w := siteShiftBy v t (step sign)
      have hStep0 (i : Fin D) : (cropBound N:ℤ) ≤ v i := by
        simpa [siteShiftBy,total] using hv 0 i
      have hOne := paddedTail_edge_transport hStab j he v hStep0
      have hAdd (m : ℕ) : siteShiftBy w t (total (s.take m)) =
          siteShiftBy v t (total ((sign :: s).take (m+1))) := by
        funext i
        change v i + step sign*t i+total (s.take m)*t i =
          v i+(step sign+total (s.take m))*t i
        ring
      have hTailDeep (m : ℕ) (i : Fin D) :
          (cropBound N:ℤ) ≤ siteShiftBy w t (total (s.take m)) i := by
        rw [hAdd]
        exact hv (m+1) i
      have hLong := ih w hTailDeep
      change _ = f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite w) at hOne
      rw [hOne,hLong]
      have hFull := hAdd s.length
      rw [List.take_length,show s.length+1 = (sign::s).length from rfl,List.take_length] at hFull
      rw [hFull]

end HypersmoothCounterexamples.Comparisons


end
-- END COMPLETE MODULE ComparisonProof.SlidesTransportUnits

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesTransportMacro
section
                                           

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def corridorMacro {k N : ℕ} {I : SlideAlphabets k} (c : IntSite k)
    (X Y : CorridorTailProduct I N) : Prop :=
  ∀ j n, paddedMove (c j) (X j n) (Y j n)

def prefixCoefficients {k : ℕ} (c : IntSite k) (m : ℕ) : IntSite k :=
  fun j => if j.val < m then c j else 0

def mixCorridorTail {k N : ℕ} {I : SlideAlphabets k}
    (X Y : CorridorTailProduct I N) (m : ℕ) : CorridorTailProduct I N :=
  fun j => if j.val < m then Y j else X j

theorem slideMatInt_add {D k : ℕ} (T : SlideMatrix D k) (c e : IntSite k) :
    slideMatInt T (c+e) = slideMatInt T c + slideMatInt T e := by
  funext i
  simp [slideMatInt,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem slideMatInt_single {D k : ℕ} (T : SlideMatrix D k) (j : Fin k) (e : ℤ) (i : Fin D) :
    slideMatInt T (Pi.single j e) i = T i j * e := by
  unfold slideMatInt
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · simp

theorem slideMatInt_neg {D k : ℕ} (T : SlideMatrix D k) (c : IntSite k) :
    slideMatInt T (-c) = -slideMatInt T c := by
  funext i
  simp [slideMatInt,Pi.neg_apply]

theorem coefficientNorm_neg {k : ℕ} (c : IntSite k) :
    coefficientNorm (-c) = coefficientNorm c := by
  simp [coefficientNorm,Pi.neg_apply]

theorem natAbs_sum_bound {ι : Type*} {s : Finset ι} (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi hs =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left hs _)

theorem slideMatInt_natAbs_bound {D k : ℕ} (T : SlideMatrix D k) (J : ℕ)
    (hT : ∀ i j, (T i j).natAbs ≤ J) (c : IntSite k) (i : Fin D) :
    (slideMatInt T c i).natAbs ≤ J * coefficientNorm c := by
  unfold slideMatInt coefficientNorm
  rw [Finset.mul_sum]
  exact (natAbs_sum_bound _).trans (Finset.sum_le_sum fun j _ => by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (hT i j))

theorem natAbs_total_unitSlideSigns_le (e : ℤ) (m : ℕ) :
    (total ((unitSlideSigns e).take m)).natAbs ≤ e.natAbs := by
  obtain ⟨ha,hb⟩ := prefix_total_unitSlideSigns e m
  by_cases he : 0 ≤ e
  · rw [min_eq_left he] at ha
    rw [max_eq_right he] at hb
    omega
  · rw [min_eq_right (by omega : e ≤ 0)] at ha
    rw [max_eq_left (by omega : e ≤ 0)] at hb
    omega

theorem prefixCoefficients_add_single {k : ℕ} (c : IntSite k) (j : Fin k) :
    prefixCoefficients c (j.val+1) = prefixCoefficients c j.val + Pi.single j (c j) := by
  classical
  funext i
  by_cases hi : i=j
  · subst i
    simp [prefixCoefficients]
  · have hval : i.val ≠ j.val := fun h => hi (Fin.ext h)
    have hiff : i.val < j.val+1 ↔ i.val < j.val := by omega
    simp [prefixCoefficients,hiff,Pi.single_eq_of_ne hi]

theorem coefficientNorm_prefix_add_single {k : ℕ}
    (c : IntSite k) (j : Fin k) (z : ℤ) (hz : z.natAbs ≤ (c j).natAbs) :
    coefficientNorm (prefixCoefficients c j.val + Pi.single j z) ≤ coefficientNorm c := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i=j
  · subst i
    simpa [prefixCoefficients] using hz
  · simp only [Pi.add_apply,Pi.single_eq_of_ne hi,add_zero,prefixCoefficients]
    split <;> simp

theorem corridorMacro_forward_transport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a')
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : CorridorTailProduct I N} (hMove : corridorMacro c X Y)
    (v : IntSite D) (hv : ∀ i, (2 * K N : ℤ) ≤ v i) :
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y)
        (quadrantOfIntSite (v + slideMatInt (slideMatrix a a') c)) := by
  classical
  let T := slideMatrix a a'
  let s (m : ℕ) : IntSite D := v + slideMatInt T (prefixCoefficients c m)
  let w (m : ℕ) := mixCorridorTail X Y m
  have hT := slideMatrix_columns_bound hStab.2.2.2.2.2.1
  have hCrop : cropBound N ≤ K N := (hBounds.2.2.1 N hStab.2.2.1).2
  have hAll (m : ℕ) (hm : m ≤ k) :
      f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
        f (corridorTester hStab.1 hStab.2.1 (w m)) (quadrantOfIntSite (s m)) := by
    induction m with
    | zero =>
      have hw : w 0 = X := by funext j; simp [w,mixCorridorTail]
      have hs : s 0 = v := by funext i; simp [s,slideMatInt,prefixCoefficients]
      rw [hw,hs]
    | succ m ih =>
      let j : Fin k := ⟨m,by omega⟩
      have hOther (j' : Fin k) (hj' : j' ≠ j) : w m j' = w (m+1) j' := by
        have hVal : j'.val ≠ m := fun h => hj' (Fin.ext h)
        have hIff : j'.val < m ↔ j'.val < m+1 := by omega
        simp [w,mixCorridorTail,hIff]
      have hMoves (n : {n : ℕ // N ≤ n}) : paddedMove (c j) (w m j n) (w (m+1) j n) := by
        simpa [w,mixCorridorTail,j] using hMove j n
      have hWalk := one_component_corridor hOther hMoves
      have hSite (z : ℤ) : siteShiftBy (s m) (fun i => T i j) z =
          v + slideMatInt T (prefixCoefficients c m + Pi.single j z) := by
        funext i
        rw [slideMatInt_add]
        simp only [siteShiftBy,s,Pi.add_apply,slideMatInt_single]
        ring
      have hDeep (r : ℕ) (i : Fin D) :
          (cropBound N : ℤ) ≤ siteShiftBy (s m) (fun i => slideMatrix a a' i j)
            (total ((unitSlideSigns (c j)).take r)) i := by
        rw [show (fun i => slideMatrix a a' i j) = (fun i => T i j) from rfl,hSite]
        let z := total ((unitSlideSigns (c j)).take r)
        let e := prefixCoefficients c m + Pi.single j z
        have hz := natAbs_total_unitSlideSigns_le (c j) r
        have he : coefficientNorm e ≤ coefficientNorm c := coefficientNorm_prefix_add_single c j z hz
        have hDisp : (slideMatInt T e i).natAbs ≤ K N :=
          (slideMatInt_natAbs_bound T (cropBound N) hT e i).trans
            ((Nat.mul_le_mul_left _ he).trans hCoefficient.2.2)
        change (cropBound N : ℤ) ≤ v i + slideMatInt T e i
        have := hv i
        omega
      have hEq := paddedTail_walk_transport hStab j hWalk (s m) hDeep
      change _ = f (corridorTester hStab.1 hStab.2.1 (w (m+1)))
        (quadrantOfIntSite (siteShiftBy (s m) (fun i => T i j) (total (unitSlideSigns (c j))))) at hEq
      have hEnd : siteShiftBy (s m) (fun i => T i j) (total (unitSlideSigns (c j))) = s (m+1) := by
        rw [total_unitSlideSigns,hSite,← prefixCoefficients_add_single c j]
      rw [hEnd] at hEq
      exact (ih (Nat.le_of_succ_le hm)).trans hEq
  have hw : w k = Y := by funext j; simp [w,mixCorridorTail,j.isLt]
  have hs : prefixCoefficients c k = c := by funext j; simp [prefixCoefficients,j.isLt]
  simpa only [hw,s,hs] using hAll k le_rfl

theorem corridorMacro_reverse {k N : ℕ} {I : SlideAlphabets k} {c : IntSite k}
    {X Y : CorridorTailProduct I N} (h : corridorMacro c X Y) : corridorMacro (-c) Y X := by
  intro j n
  have hw := (h j n).reverse
  simpa only [inverse_unitSlideSigns,Pi.neg_apply] using hw

theorem corridorMacro_edge_transport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a')
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : CorridorTailProduct I N} {sgn : Bool} (hMove : oriented (corridorMacro c) sgn X Y)
    (v : IntSite D) (hv : ∀ i, (2 * K N : ℤ) ≤ v i) :
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y)
        (quadrantOfIntSite (siteShiftBy v (slideMatInt (slideMatrix a a') c) (step sgn))) := by
  cases sgn
  · have hNeg : coefficientWithin (slideMatrix a a') N (K N) (-c) := by
      simpa [coefficientWithin,coefficientNorm_neg,slideMatInt_neg,Pi.neg_apply] using hCoefficient
    have hEq := corridorMacro_forward_transport hStab hBounds (-c) hNeg (corridorMacro_reverse hMove) v hv
    rw [slideMatInt_neg] at hEq
    have hSite : siteShiftBy v (slideMatInt (slideMatrix a a') c) (step false) =
        v + (-slideMatInt (slideMatrix a a') c) := by funext i; simp [siteShiftBy,step]
    rwa [hSite]
  · have hEq := corridorMacro_forward_transport hStab hBounds c hCoefficient hMove v hv
    have hSite : siteShiftBy v (slideMatInt (slideMatrix a a') c) (step true) =
        v + slideMatInt (slideMatrix a a') c := by funext i; simp [siteShiftBy,step]
    rwa [hSite]

theorem corridorMacro_walk_transport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a')
    (hBounds : slideBounds b K) (c : IntSite k)
    (hCoefficient : coefficientWithin (slideMatrix a a') N (K N) c)
    {X Y : CorridorTailProduct I N} {s : List Bool} (hWalk : Walk (corridorMacro c) s X Y)
    (v : IntSite D) (hv : ∀ m i, (2 * K N : ℤ) ≤
      siteShiftBy v (slideMatInt (slideMatrix a a') c) (total (s.take m)) i) :
    f (corridorTester hStab.1 hStab.2.1 X) (quadrantOfIntSite v) =
      f (corridorTester hStab.1 hStab.2.1 Y)
        (quadrantOfIntSite (siteShiftBy v (slideMatInt (slideMatrix a a') c) (total s))) := by
  let t := slideMatInt (slideMatrix a a') c
  induction hWalk generalizing v with
  | nil w =>
    have hz : siteShiftBy v t 0 = v := by funext i; simp [siteShiftBy]
    rw [show total [] = 0 from rfl,hz]
  | @cons sign s X Y Z he hTail ih =>
    let w := siteShiftBy v t (step sign)
    have hStep0 (i : Fin D) : (2 * K N : ℤ) ≤ v i := by
      simpa [siteShiftBy,total] using hv 0 i
    have hOne := corridorMacro_edge_transport hStab hBounds c hCoefficient he v hStep0
    have hAdd (m : ℕ) : siteShiftBy w t (total (s.take m)) =
        siteShiftBy v t (total ((sign :: s).take (m+1))) := by
      funext i
      change v i + step sign*t i+total (s.take m)*t i =
        v i+(step sign+total (s.take m))*t i
      ring
    have hTailDeep (m : ℕ) (i : Fin D) :
        (2 * K N : ℤ) ≤ siteShiftBy w t (total (s.take m)) i := by
      rw [hAdd]
      exact hv (m+1) i
    have hLong := ih w hTailDeep
    change _ = f (corridorTester hStab.1 hStab.2.1 Y) (quadrantOfIntSite w) at hOne
    rw [hOne,hLong]
    have hFull := hAdd s.length
    rw [List.take_length,show s.length+1 = (sign::s).length from rfl,List.take_length] at hFull
    rw [hFull]

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SlidesTransportMacro

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesTransport
section
                                           

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def CorridorTransport {k D : ℕ} {A : Type*}
    (f : TesterSpace k → Quadrant D → A) (b K : ℕ → ℕ)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D) :
    Prop :=
  ∀ c : IntSite k, coefficientWithin (slideMatrix a a') N (K N) c →
    ∀ (j₀ : Fin k), c j₀ ≠ 0 → ∀ useSlide : Bool,
    ∀ x y : TesterSpace k, corridorPair I head b N j₀ useSlide x y →
    ∀ l ≥ N, ∃ p q : TesterSpace k, p ∈ slideBox I ∧ q ∈ slideBox I ∧ agreeBefore l p q ∧
      (let t := slideMatInt (slideMatrix a a') c
      ∀ v : IntSite D, (∀ m i, (2 * K N : ℤ) ≤ siteShiftBy v t (total ((slideSigns N l).take m)) i) →
        f x (quadrantOfIntSite v) = f p (quadrantOfIntSite (v+t)) ∧
        f y (quadrantOfIntSite v) = f q (quadrantOfIntSite (v+t)))

theorem corridorTransport_of_stabilization {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A} {code : A → Cantor}
    {b Q K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (hStab : SlideStabilization f code b Q I head N a a') (hBounds : slideBounds b K) :
    CorridorTransport f b K I head N a a' := by
  classical
  intro c hC j₀ hj₀ useSlide x y hPair l hl
  let X (side : Bool) := canonicalCorridorTail hStab.1 hBounds N j₀ useSlide side
  let F := corridorTester (N := N) hStab.1 hStab.2.1
  have hCoeff (j : Fin k) {n : ℕ} (hn : N ≤ n) : -(K n : ℤ) ≤ c j ∧ c j ≤ K n := by
    have h₁ : (c j).natAbs ≤ coefficientNorm c :=
      Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h := h₁.trans (hC.1.trans (hBounds.1 hn))
    omega
  have hex (side : Bool) (j : Fin k) (n : {n : ℕ // N ≤ n}) :
      ∃ z : PaddedSlideWord (I n.val j) (n.val+1) (slideLength N),
        Walk (paddedMove (c j)) (slideSigns N l) (X side j n) z ∧
        (n.val < l → z = X false j n) := by
    let flag := decide (side = true ∧ j = j₀)
    have hFlag (h : flag = true) : c j ≠ 0 := by
      have hEq := (of_decide_eq_true h).2
      simpa [hEq] using hj₀
    obtain ⟨z,hWalk,hSame⟩ := corridorWord_walk hBounds n.property (I n.val j)
      (hStab.1.1 n.val j) useSlide flag (c j) (hCoeff j n.property) hFlag l hl
    exact ⟨z,hWalk,fun hn => by simpa [X,canonicalCorridorTail] using hSame hn⟩
  choose Z hWalk hSame using hex
  have hPath (side : Bool) : Walk (corridorMacro c) (slideSigns N l) (X side) (Z side) := by
    exact Walk.pi (fun j => Walk.pi (hWalk side j))
  have hag : agreeBefore l (F (Z false)) (F (Z true)) := by
    intro n hn j
    by_cases hN : N ≤ n
    · change shellWord (F (Z false) j) n = shellWord (F (Z true) j) n
      unfold F
      rw [corridorTester_tail_word hStab.1 hStab.2.1 (Z false) j n hN,
        corridorTester_tail_word hStab.1 hStab.2.1 (Z true) j n hN,
        hSame false j ⟨n,hN⟩ hn,hSame true j ⟨n,hN⟩ hn]
    · exact (corridorTester_head_word hStab.1 hStab.2.1 (Z false) n (by omega) j).trans
        (corridorTester_head_word hStab.1 hStab.2.1 (Z true) n (by omega) j).symm
  refine ⟨F (Z false),F (Z true),corridorTester_mem hStab.1 hStab.2.1 _,
    corridorTester_mem hStab.1 hStab.2.1 _,hag,?_⟩
  dsimp only
  intro v hv
  have hPairEq := canonicalCorridorTail_tester_pair hPair hStab.1 hBounds hStab.2.1
  have hEnd : siteShiftBy v (slideMatInt (slideMatrix a a') c) (total (slideSigns N l)) =
      v + slideMatInt (slideMatrix a a') c := by
    funext i
    simp [siteShiftBy,total_slideSigns]
  have hx := corridorMacro_walk_transport hStab hBounds c hC (hPath false) v hv
  have hy := corridorMacro_walk_transport hStab hBounds c hC (hPath true) v hv
  rw [hEnd] at hx hy
  constructor
  · simpa [X,F,hPairEq.1] using hx
  · simpa [X,F,hPairEq.2] using hy

theorem positiveCorridorTransport_of_corridorTransport {k D : ℕ} {A : Type*}
    {f : TesterSpace k → Quadrant D → A}
    {b K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant D}
    (h : CorridorTransport f b K I head N a a') :
    PositiveCorridorTransport f b K I head N a a' := by
  intro c hC ht j hj x y hPair v hv l hl
  let t := slideMatInt (slideMatrix a a') c
  let w : IntSite D := fun i => v i
  obtain ⟨p,q,hp,hq,hag,hTrans⟩ := h c hC j hj false x y hPair l hl
  have hDeep (m : ℕ) (i : Fin D) :
      (2 * K N : ℤ) ≤ siteShiftBy w t (total ((slideSigns N l).take m)) i := by
    have hvi : (2 * K N : ℤ) ≤ v i := by exact_mod_cast hv i
    have hNon := mul_nonneg (prefix_slideSigns hl m).1 (ht i)
    exact hvi.trans (le_add_of_nonneg_right hNon)
  have h₁ : quadrantOfIntSite w = v := by funext i; simp [quadrantOfIntSite,w]
  have h₂ : quadrantOfIntSite (w+t) = fun i => v i+(t i).toNat := by
    funext i
    change ((v i : ℤ)+t i).toNat = v i+(t i).toNat
    have hn : 0 ≤ t i := ht i
    omega
  have hh := hTrans w hDeep
  rw [h₁,h₂] at hh
  exact ⟨p,q,hp,hq,hag,hh⟩

theorem stabilized_displacements_rank_proof (k D : ℕ) (hk : 1 ≤ k)
    (A : Type*) [MeasurableSpace A] [StandardBorelSpace A]
    (f : TesterSpace k → Quadrant D → A) (_hf : Measurable f)
    (hReduces : ∀ x y, TesterRel k x y ↔ ShiftRel D A (f x) (f y))
    (code : A → Cantor) (_hCode : Measurable code) (hInjective : Function.Injective code)
    (b Q K : ℕ → ℕ) (hBounds : slideBounds b K) (hChoices : nonnegativeChoicesFit D k K)
    (I : SlideAlphabets k) (head : TesterSpace k) (N : ℕ) (a a' : Fin k → Quadrant D)
    (hStabilized : SlideStabilization f code b Q I head N a a') :
    let T := slideMatrix a a'
    Function.Injective (slideMatReal T) ∧
      (∀ v ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ v i) → v = 0) ∧ k ≤ D - 1 := by
  exact stabilized_displacements_rank_of_positive_transport hk f hReduces code hInjective b Q K
    hBounds hChoices I head N a a' hStabilized
    (positiveCorridorTransport_of_corridorTransport (corridorTransport_of_stabilization hStabilized hBounds))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SlidesTransport

-- BEGIN COMPLETE MODULE ComparisonProof.SlidesBoundary
section
                                    
                                      

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

def slideIdentity (D : ℕ) : SlideMatrix D D := fun i j => if i=j then 1 else 0

theorem slideMatInt_identity {D : ℕ} (c : IntSite D) :
    slideMatInt (slideIdentity D) c = c := by
  funext i
  unfold slideMatInt
  rw [Finset.sum_eq_single i]
  · simp [slideIdentity]
  · intro j _ hj
    simp [slideIdentity,Ne.symm hj]
  · simp

theorem slideMatReal_identity {D : ℕ} (c : Fin D → ℝ) :
    slideMatReal (slideIdentity D) c = c := by
  funext i
  unfold slideMatReal
  rw [Finset.sum_eq_single i]
  · simp [slideIdentity]
  · intro j _ hj
    simp [slideIdentity,Ne.symm hj]
  · simp

def goodSlideMatrix {D k : ℕ} (T : SlideMatrix D k) : Prop :=
  Function.Injective (slideMatReal T) ∧
    ∀ x ∈ Set.range (slideMatReal T), (∀ i, 0 ≤ x i) → x = 0

theorem exists_integer_signedIdentity {k : ℕ} (hk : 0 < k) {T : SlideMatrix (k+1) k}
    (hT : goodSlideMatrix T) (i : Fin (k+1)) :
    ∃ c : IntSite k, c ⟨0,hk⟩ ≠ 0 ∧ slideMatInt T c i < 0 ∧
      (∀ h, h ≠ i → 0 < slideMatInt T c h) := by
  let W := slideIdentity (k+1)
  have hW : Function.Injective (slideMatReal W) := fun x y h => by
    simpa [W,slideMatReal_identity] using h
  have hPos (h j : Fin (k+1)) : 0 ≤ W h j := by
    simp only [W,slideIdentity]
    split <;> omega
  have hSub : Set.range (slideMatReal T) ⊆ Set.range (slideMatReal W) :=
    fun x _ => ⟨x,slideMatReal_identity x⟩
  obtain ⟨c,w,hEq,hc,hi,hh⟩ := exists_integer_signedChart hk T hT.1 hT.2 W hW hPos hSub i ⟨0,hk⟩
  rw [show slideMatInt W w = w from slideMatInt_identity w] at hEq
  exact ⟨c,hc,by rwa [hEq],by rwa [hEq]⟩

def signedIdentityChoicesFit {k : ℕ} (hk : 0 < k) (K : ℕ → ℕ) : Prop :=
  ∀ n ≥ 1, ∀ T : SlideMatrix (k+1) k, (∀ i j, (T i j).natAbs ≤ cropBound n) →
    goodSlideMatrix T → ∀ i : Fin (k+1),
    ∃ c : IntSite k, c ⟨0,hk⟩ ≠ 0 ∧
      slideMatInt T c i < 0 ∧ (∀ h, h ≠ i → 0 < slideMatInt T c h) ∧
      coefficientWithin T n (K n) c

theorem exists_signedIdentityChoices {k : ℕ} (hk : 0 < k) :
    ∃ b K : ℕ → ℕ, slideBounds b K ∧ enoughRanksForClosedWalks b ∧
      nonnegativeChoicesFit (k+1) k K ∧ signedIdentityChoicesFit hk K := by
  classical
  let c (T : SlideMatrix (k+1) k) (p : Option (Fin (k+1))) : IntSite k := match p with
    | none => if h : badSlideMatrix T then (exists_integer_nonnegativeCoefficients h).choose else 0
    | some i => if h : goodSlideMatrix T then (exists_integer_signedIdentity hk h i).choose else 0
  obtain ⟨b,K,hBounds,hRanks,hFit⟩ := exists_slideBudget c
  refine ⟨b,K,hBounds,hRanks,?_,?_⟩
  · intro n hn T hT hbad
    have hc : c T none ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T (c T none) i := by
      simpa [c,hbad] using (exists_integer_nonnegativeCoefficients hbad).choose_spec
    exact ⟨c T none,hc.1,hc.2,hFit n hn T hT none⟩
  · intro n hn T hT hg i
    have hc : c T (some i) ⟨0,hk⟩ ≠ 0 ∧ slideMatInt T (c T (some i)) i < 0 ∧
        (∀ h, h ≠ i → 0 < slideMatInt T (c T (some i)) h) := by
      simpa [c,hg] using (exists_integer_signedIdentity hk hg i).choose_spec
    exact ⟨c T (some i),hc.1,hc.2.1,hc.2.2,hFit n hn T hT (some i)⟩

def slideHeight (K : ℕ → ℕ) (l : ℕ) : ℕ :=
  (slidePeak (l+1)+5)*(K l+1)+l

theorem slideHeight_monotone {K : ℕ → ℕ} (hK : Monotone K) :
    Monotone (slideHeight K) := by
  intro l m hl
  unfold slideHeight
  gcongr
  · exact slidePeak_monotone (Nat.add_le_add_right hl _)
  · exact hK hl

theorem slideHeight_self_le (K : ℕ → ℕ) (l : ℕ) : l ≤ slideHeight K l :=
  Nat.le_add_left _ _

theorem boundary_shell_for_site {D N : ℕ} {K : ℕ → ℕ} (hK : Monotone K)
    (v : Quadrant D) (i : Fin D) (hmax : ∀ h, v h ≤ v i) (hvi : slideHeight K N < v i) :
    ∃ l > N, (∀ h, v h + K N ≤ slideHeight K l) ∧
      (slidePeak l+3)*K N < v i := by
  let P (l : ℕ) : Prop := v i+K N ≤ slideHeight K l
  have hP : ∃ l, P l := ⟨v i+K N,slideHeight_self_le K _⟩
  let l := Nat.find hP
  have hL : P l := Nat.find_spec hP
  have hl : N < l := by
    by_contra h
    have h' := slideHeight_monotone hK (show l ≤ N by omega)
    unfold P at hL
    omega
  have hlPrev : l-1 < l := by omega
  have hPrev : ¬ P (l-1) := Nat.find_min hP hlPrev
  have hPrevLower : (slidePeak l+3)*K N + K N ≤ slideHeight K (l-1) := by
    have hKn : K N ≤ K (l-1) := hK (by omega)
    unfold slideHeight
    rw [show l-1+1 = l by omega]
    calc
      (slidePeak l+3)*K N + K N = (slidePeak l+4)*K N := by ring
      _ ≤ (slidePeak l+5)*(K (l-1)+1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.le_add_right _ _
  unfold P at hPrev hL
  refine ⟨l,hl,fun h => (Nat.add_le_add_right (hmax h) _).trans hL,by omega⟩

theorem boundaryCorridor_deep {D N l : ℕ} {K : ℕ → ℕ}
    (hl : N ≤ l) (v : Quadrant D) (i : Fin D) (t : IntSite D)
    (hv : ∀ h, 2*K N ≤ v h)
    (hi : (slidePeak l+3)*K N < v i)
    (hT : ∀ h, (t h).natAbs ≤ K N)
    (hPos : ∀ h, h ≠ i → 0 < t h) :
    ∀ m h, (2*K N:ℤ) ≤ siteShiftBy (fun h => (v h:ℤ)) t (total ((slideSigns N l).take m)) h := by
  intro m h
  set z := total ((slideSigns N l).take m)
  obtain ⟨hz,hzP⟩ := prefix_slideSigns hl m
  change 0 ≤ z at hz
  change z ≤ (slidePeak l:ℤ) at hzP
  change (2*K N:ℤ) ≤ (v h:ℤ) + z*t h
  have hvZ : (2*K N:ℤ) ≤ v h := by exact_mod_cast hv h
  by_cases hh : h=i
  · subst h
    have hTi := hT i
    have hNeg : -(K N : ℤ) ≤ t i := by omega
    have hKZ : (0:ℤ) ≤ K N := by positivity
    have hmul : -(slidePeak l:ℤ)*(K N:ℤ) ≤ z*t i := by
      calc
        -(slidePeak l:ℤ)*(K N:ℤ) ≤ z * -(K N:ℤ) := by
          have := mul_le_mul_of_nonneg_right hzP hKZ
          linarith only [this,neg_mul (slidePeak l:ℤ) (K N:ℤ),mul_neg z (K N:ℤ)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hNeg hz
    have hiZ : ((slidePeak l:ℤ)+3)*(K N:ℤ) < v i := by exact_mod_cast hi
    nlinarith only [hmul,hiZ,hKZ]
  · exact hvZ.trans (le_add_of_nonneg_right (mul_nonneg hz (hPos h hh).le))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SlidesBoundary

-- BEGIN COMPLETE MODULE ComparisonProof.ResidualChartPlane
section
                                          
                                     
                                      

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def slidePlaneColumns {k : ℕ} (T : SlideMatrix (k + 2) k) : Fin (k + 1) → Fin (k + 2) → ℚ :=
  Fin.cases (fun _ => 1) (fun j i => (T i j : ℚ))

def slidePlane {k : ℕ} (T : SlideMatrix (k + 2) k) : Submodule ℚ (Fin (k + 2) → ℚ) :=
  Submodule.span ℚ (Set.range (slidePlaneColumns T))

theorem slidePlane_hasPositive {k : ℕ} (T : SlideMatrix (k + 2) k) :
    ∃ q : Fin (k + 2) → ℚ, q ∈ slidePlane T ∧ ∀ i, 0 < q i :=
  ⟨fun _ => 1, Submodule.subset_span ⟨0, rfl⟩, fun _ => zero_lt_one⟩

theorem slidePlane_contains_image {k : ℕ} (T : SlideMatrix (k + 2) k) :
    Set.range (slideMatReal T) ⊆ (realSpan (slidePlane T) : Set (Fin (k + 2) → ℝ)) := by
  rw [realSpan_eq_span_rationalGenerators (slidePlaneColumns T) (H := slidePlane T) rfl]
  rintro _ ⟨c, rfl⟩
  have eq : slideMatReal T c = ∑ j, c j • castRatVector (slidePlaneColumns T j.succ) := by
    funext i
    simp [slideMatReal, slidePlaneColumns, castRatVector, Finset.sum_apply, mul_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩)

theorem slidePlaneColumns_independent {k : ℕ} (T : SlideMatrix (k + 2) k) (hT : goodSlideMatrix T) :
    LinearIndependent ℝ (fun j => castRatVector (slidePlaneColumns T j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  rw [Fin.sum_univ_succ] at hc
  have he : c 0 • (fun _ : Fin (k + 2) => (1 : ℝ)) + slideMatReal T (fun l => c l.succ) = 0 := by
    convert hc using 1
    funext i
    simp [slideMatReal, slidePlaneColumns, castRatVector, Finset.sum_apply, mul_comm]
  have h0 : c 0 = 0 := by
    by_contra hneq
    let u : Fin (k + 2) → ℝ := fun _ => 1
    let M := slideLinearMap T
    have hm : M (fun l => c l.succ) = -(c 0 • u) := by
      change c 0 • u + M (fun l => c l.succ) = 0 at he
      exact eq_neg_of_add_eq_zero_right he
    have hs : (-(c 0)) • u ∈ M.range := by
      refine ⟨fun l => c l.succ, ?_⟩
      rw [hm, neg_smul]
    have hu : u ∈ M.range := (Submodule.smul_mem_iff M.range (neg_ne_zero.mpr hneq)).mp hs
    have hzero := hT.2 u hu (fun _ => zero_le_one)
    have hbad : (1 : ℝ) = 0 := congrFun hzero 0
    norm_num at hbad
  have hz : slideMatReal T (fun l => c l.succ) = slideMatReal T 0 := by
    rw [show slideMatReal T 0 = 0 by funext i; simp [slideMatReal]]
    simpa [h0] using he
  have eq := hT.1 hz
  exact Fin.cases h0 (fun l => congrFun eq l) j

theorem slidePlane_finrank {k : ℕ} (T : SlideMatrix (k + 2) k) (hT : goodSlideMatrix T) :
    Module.finrank ℚ (slidePlane T) = k + 1 := by
  rw [← realSpan_finrank, realSpan_eq_span_rationalGenerators (slidePlaneColumns T) (H := slidePlane T) rfl,
    finrank_span_eq_card (slidePlaneColumns_independent T hT), Fintype.card_fin]

def realIntegralNormal {D : ℕ} (L : Fin D → ℤ) : (Fin D → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, (L i : ℝ) * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem realIntegralNormal_intSite {D : ℕ} (L x : Fin D → ℤ) :
    realIntegralNormal L (fun i => (x i : ℝ)) = (NormalValue L x : ℝ) := by
  simp [realIntegralNormal, NormalValue, Int.cast_sum, Int.cast_mul]

theorem realIntegralNormal_site {D : ℕ} (L : Fin D → ℤ) (x : Quadrant D) :
    realIntegralNormal L (realSite x) = (NormalValue L (fun i => (x i : ℤ)) : ℝ) :=
  realIntegralNormal_intSite L _

theorem linearFunctional_sum_slots {K : Type*} [Field K] {D : ℕ}
    (f : (Fin D → K) →ₗ[K] K) (x : Fin D → K) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Pi.single i (x i) = x i • (Pi.single i 1 : Fin D → K) by
    funext j
    by_cases h : j = i <;> simp [Pi.single_apply, h]]
  simp [mul_comm]

theorem rationalPlane_integralNormal {D : ℕ} (H : Submodule ℚ (Fin (D + 1) → ℚ))
    (hDim : Module.finrank ℚ H = D)
    (hP : ∃ q ∈ H, ∀ i, 0 < q i) :
    ∃ L : Fin (D + 1) → ℤ, TwoSidedNormal L ∧ realSpan H = (realIntegralNormal L).ker := by
  classical
  have hProper : H < ⊤ := by
    refine lt_of_le_of_ne le_top fun eq => ?_
    rw [eq, finrank_top, Module.finrank_fin_fun] at hDim
    omega
  obtain ⟨f, hf, hKernel⟩ := H.exists_le_ker_of_lt_top hProper
  let coeff (i : Fin (D + 1)) := f (Pi.single i 1)
  obtain ⟨N, hN, L, hL⟩ := exists_clearRationalSite coeff
  have eqQ (i : Fin (D + 1)) : (N : ℚ) * coeff i = (L i : ℚ) := congrFun hL i
  have liftQ (x : Fin (D + 1) → ℚ) : ∑ i, (L i : ℚ) * x i = (N : ℚ) * f x := by
    rw [linearFunctional_sum_slots f x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← eqQ]
    dsimp only [coeff]
    ring
  have hNonzero : ∃ i, L i ≠ 0 := by
    by_contra! h
    apply hf
    apply LinearMap.ext
    intro x
    change f x = 0
    have hz : (N : ℚ) * f x = 0 := by
      rw [← liftQ]
      simp [h]
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hN.ne')
  obtain ⟨j, hj⟩ := hNonzero
  have hNonzeroReal : realIntegralNormal L ≠ 0 := by
    intro e
    have he := DFunLike.congr_fun e (Pi.single j 1)
    have hval : (L j : ℝ) = 0 := by
      change (∑ i, (L i : ℝ) * (Pi.single j (1 : ℝ) : Fin (D + 1) → ℝ) i) = 0 at he
      rw [Finset.sum_eq_single j] at he
      · simpa using he
      · intro i _ hi
        simp [hi]
      · simp
    exact hj (by exact_mod_cast hval)
  obtain ⟨p, hp, hpPos⟩ := hP
  have hZero : (∑ i, (L i : ℚ) * p i) = 0 := by
    rw [liftQ, LinearMap.mem_ker.mp (hKernel hp), mul_zero]
  have signs : TwoSidedNormal L := by
    constructor
    · by_contra! h
      have term (i : Fin (D + 1)) : 0 ≤ -((L i : ℚ) * p i) := by
        have h' : (L i : ℚ) ≤ 0 := by exact_mod_cast h i
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h' (hpPos i).le)
      have hs : (∑ i, -((L i : ℚ) * p i)) = 0 := by simp [Finset.sum_neg_distrib, hZero]
      have hj' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => term i)).mp hs j (Finset.mem_univ j)
      have hz : (L j : ℚ) * p j = 0 := by linarith
      have hz' := (mul_eq_zero.mp hz).resolve_right (hpPos j).ne'
      exact hj (by exact_mod_cast hz')
    · by_contra! h
      have term (i : Fin (D + 1)) : 0 ≤ (L i : ℚ) * p i :=
        mul_nonneg (by exact_mod_cast h i) (hpPos i).le
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => term i)).mp hZero j (Finset.mem_univ j)
      have hz' := (mul_eq_zero.mp hz).resolve_right (hpPos j).ne'
      exact hj (by exact_mod_cast hz')
  have sub : realSpan H ≤ (realIntegralNormal L).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    apply LinearMap.mem_ker.mpr
    have h := (liftQ q).trans (by rw [LinearMap.mem_ker.mp (hKernel hq), mul_zero])
    change ∑ i, (L i : ℝ) * (q i : ℝ) = 0
    exact_mod_cast h
  refine ⟨L, signs, Submodule.eq_of_le_of_finrank_eq sub ?_⟩
  rw [realSpan_finrank, hDim]
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hNonzeroReal
  rw [Module.finrank_fin_fun] at hr
  omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.ResidualChartPlane

-- BEGIN COMPLETE MODULE ComparisonProof.ResidualChartBudget
section
                                   
                                         

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open Filter

namespace HypersmoothCounterexamples.Comparisons

def chartIntMatrix {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) : SlideMatrix D r :=
  fun i j => W i j

theorem realChart_eq_slideReal {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) :
    realChart W = slideMatReal (chartIntMatrix W) := by
  funext c i
  simp [realChart_apply_sum, slideMatReal, chartIntMatrix]

def slideChartSpec {k : ℕ} (T : SlideMatrix (k + 2) k)
    (C : Finset (Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ)) : Prop :=
  (∀ W ∈ C, Function.Injective (realChart W) ∧
    Set.range (realChart W) = (realSpan (slidePlane T) : Set (Fin (k + 2) → ℝ)) ∧
    ∀ i, ∃ j, 0 < W i j) ∧
  (∀ z : ℕ → Quadrant (k + 2),
    (∃ a : Fin (k + 2) → ℝ, ∀ n, realSite (z n) - a ∈ realSpan (slidePlane T)) →
    (∀ m : ℕ, ∀ᶠ n in atTop, ∀ i, m ≤ z n i) →
    ∃ W ∈ C, ∃ (o : Quadrant (k + 2)) (subseq : ℕ → ℕ) (u : ℕ → Quadrant (k + 1)),
      StrictMono subseq ∧ (∀ n, z (subseq n) = o + natChart W (u n)) ∧
      (∀ m : ℕ, ∀ᶠ n in atTop, ∀ j, m ≤ u n j))

theorem exists_slideChartSpec {k : ℕ} (T : SlideMatrix (k + 2) k) (hT : goodSlideMatrix T) :
    ∃ C, slideChartSpec T C := by
  obtain ⟨C, h1, _, _, h2⟩ := affineHyperplaneCharts_proof (k + 2) (k + 1) (Nat.succ_pos _)
    (slidePlane T) (slidePlane_finrank T hT) (slidePlane_hasPositive T)
  exact ⟨C, h1, h2⟩

noncomputable def residualSlideCharts {k : ℕ} (T : SlideMatrix (k + 2) k) :
    Finset (Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) := by
  classical
  exact if h : goodSlideMatrix T then (exists_slideChartSpec T h).choose else ∅

theorem residualSlideCharts_spec {k : ℕ} (T : SlideMatrix (k + 2) k) (hT : goodSlideMatrix T) :
    slideChartSpec T (residualSlideCharts T) := by
  classical
  simpa [residualSlideCharts, hT] using (exists_slideChartSpec T hT).choose_spec

theorem residualChart_signed {k : ℕ} (hk : 0 < k) (T : SlideMatrix (k + 2) k)
    (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (hT : goodSlideMatrix T) (hW : W ∈ residualSlideCharts T)
    (i : Fin (k + 1)) :
    ∃ (c : IntSite k) (w : IntSite (k + 1)), slideMatInt T c = slideMatInt (chartIntMatrix W) w ∧
      c ⟨0, hk⟩ ≠ 0 ∧ w i < 0 ∧ ∀ j, j ≠ i → 0 < w j := by
  obtain ⟨hi, hr, _⟩ := (residualSlideCharts_spec T hT).1 W hW
  rw [realChart_eq_slideReal] at hi hr
  apply exists_integer_signedChart hk T hT.1 hT.2 (chartIntMatrix W) hi
    (fun i j => Int.natCast_nonneg _) _ i ⟨0, hk⟩
  rw [hr]
  exact slidePlane_contains_image T

noncomputable def residualSignedChoice {k : ℕ} (hk : 0 < k) (T : SlideMatrix (k + 2) k)
    (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (i : Fin (k + 1)) :
    IntSite k × IntSite (k + 1) := by
  classical
  exact if h : goodSlideMatrix T ∧ W ∈ residualSlideCharts T then
    let e := residualChart_signed hk T W h.1 h.2 i
    (e.choose, e.choose_spec.choose)
    else (0, 0)

theorem residualSignedChoice_spec {k : ℕ} (hk : 0 < k) (T : SlideMatrix (k + 2) k)
    (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (hT : goodSlideMatrix T) (hW : W ∈ residualSlideCharts T)
    (i : Fin (k + 1)) :
    let (c, w) := residualSignedChoice hk T W i
    slideMatInt T c = slideMatInt (chartIntMatrix W) w ∧
      c ⟨0,hk⟩ ≠ 0 ∧ w i < 0 ∧ ∀ j, j ≠ i → 0 < w j := by
  classical
  simpa [residualSignedChoice, hT, hW] using
    (residualChart_signed hk T W hT hW i).choose_spec.choose_spec

noncomputable def residualNonnegativeChoice {k : ℕ} (T : SlideMatrix (k + 2) k) : IntSite k := by
  classical
  exact if h : badSlideMatrix T then (exists_integer_nonnegativeCoefficients h).choose else 0

def chartRowBound {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) : ℕ :=
  Finset.univ.sup (fun i => ∑ j, W i j)

theorem row_sum_le_chartRowBound {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ) (i : Fin D) :
    (∑ j, W i j) ≤ chartRowBound W :=
  Finset.le_sup (f := fun i => ∑ j, W i j) (Finset.mem_univ i)

noncomputable def residualChartCost {k : ℕ} (hk : 0 < k) (T : SlideMatrix (k + 2) k)
    (n : ℕ) (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (i : Fin (k + 1)) : ℕ :=
  let cw := residualSignedChoice hk T W i
  slideWitnessCost T n cw.1 + (∑ j, (cw.2 j).natAbs) + chartRowBound W

noncomputable def residualStageCost {k : ℕ} (hk : 0 < k) (T : SlideMatrix (k + 2) k) (n : ℕ) : ℕ :=
  max (slideWitnessCost T n (residualNonnegativeChoice T))
    ((residualSlideCharts T).sup fun W => Finset.univ.sup (residualChartCost hk T n W))

noncomputable def residualStageBudget {k : ℕ} (hk : 0 < k) (n : ℕ) : ℕ := by
  letI := Fintype.ofFinite (BoundedSlideMatrices (k + 2) k (cropBound n))
  exact Finset.univ.sup
    (fun T : BoundedSlideMatrices (k + 2) k (cropBound n) => residualStageCost hk T.val n)

theorem residualStageCost_le_budget {k : ℕ} (hk : 0 < k) (n : ℕ) (T : SlideMatrix (k + 2) k)
    (hT : ∀ i j, (T i j).natAbs ≤ cropBound n) :
    residualStageCost hk T n ≤ residualStageBudget hk n := by
  let M := BoundedSlideMatrices (k + 2) k (cropBound n)
  letI : Fintype M := Fintype.ofFinite _
  let score (t : M) := residualStageCost hk t.val n
  let t : M := ⟨T, hT⟩
  change score t ≤ (Finset.univ : Finset M).sup score
  exact Finset.le_sup (f := score) (Finset.mem_univ t)

theorem residualChartCost_le_stageCost {k : ℕ} (hk : 0 < k) (n : ℕ) (T : SlideMatrix (k + 2) k)
    (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (hW : W ∈ residualSlideCharts T) (i : Fin (k + 1)) :
    residualChartCost hk T n W i ≤ residualStageCost hk T n := by
  exact (Finset.le_sup (f := residualChartCost hk T n W) (Finset.mem_univ i)).trans
    ((Finset.le_sup (f := fun V => Finset.univ.sup (residualChartCost hk T n V)) hW).trans (le_max_right _ _))

def residualSignedChoicesFit {k : ℕ} (hk : 0 < k) (K : ℕ → ℕ) : Prop :=
  ∀ n ≥ 1, ∀ T : SlideMatrix (k + 2) k, (∀ i j, (T i j).natAbs ≤ cropBound n) →
    goodSlideMatrix T → ∀ W ∈ residualSlideCharts T, ∀ i : Fin (k + 1),
      ∃ (c : IntSite k) (w : IntSite (k + 1)), slideMatInt T c = slideMatInt (chartIntMatrix W) w ∧
        c ⟨0,hk⟩ ≠ 0 ∧ w i < 0 ∧ (∀ j, j ≠ i → 0 < w j) ∧ coefficientWithin T n (K n) c ∧
        (∀ j, (w j).natAbs ≤ K n) ∧ chartRowBound W ≤ K n

theorem exists_residualSlideBudget {k : ℕ} (hk : 0 < k) :
    ∃ b K : ℕ → ℕ, slideBounds b K ∧ enoughRanksForClosedWalks b ∧
      nonnegativeChoicesFit (k + 2) k K ∧ residualSignedChoicesFit hk K := by
  classical
  let K : ℕ → ℕ := Nat.rec 1 fun n val =>
    max val (max (cropBound (n + 1)) (residualStageBudget hk (n + 1)))
  let r (n : ℕ) := slidePeak (n + 1) + (n + 1) + 2
  let b (n : ℕ) := 20 * r n * (K n + 1) + 10 * (slideLength n + 1)
  have hMon : Monotone K := monotone_nat_of_le_succ fun n =>
    show K n ≤ max (K n) _ from le_max_left _ _
  have hBound (n : ℕ) (hn : 1 ≤ n) : cropBound n ≤ K n ∧ residualStageBudget hk n ≤ K n := by
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨b, K, ⟨hMon,rfl,fun n hn => ⟨hMon (Nat.zero_le _),(hBound n hn).1⟩,fun _ => le_rfl⟩, ?_, ?_, ?_⟩
  · intro n
    change r n ≤ 2 * b n + 1
    calc
      r n ≤ 20 * r n := by omega
      _ ≤ 20 * r n * (K n+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ b n := Nat.le_add_right _ _
      _ ≤ 2 * b n + 1 := by omega
  · intro n hn T hT hbad
    let c := residualNonnegativeChoice T
    have h := (exists_integer_nonnegativeCoefficients hbad).choose_spec
    have hSpec : c ≠ 0 ∧ ∀ i, 0 ≤ slideMatInt T c i := by
      simpa [c, residualNonnegativeChoice, hbad] using h
    have hCost : slideWitnessCost T n c ≤ K n := by
      exact (le_max_left _ _).trans ((residualStageCost_le_budget hk n T hT).trans (hBound n hn).2)
    exact ⟨c, hSpec.1, hSpec.2, coefficientWithin_of_cost T n _ c hCost⟩
  · intro n hn T hT hGood W hW i
    let cw := residualSignedChoice hk T W i
    have h := residualSignedChoice_spec hk T W hGood hW i
    have hcost := (residualChartCost_le_stageCost hk n T W hW i).trans
      ((residualStageCost_le_budget hk n T hT).trans (hBound n hn).2)
    change slideWitnessCost T n cw.1 + (∑ j,(cw.2 j).natAbs) + chartRowBound W ≤ K n at hcost
    refine ⟨cw.1, cw.2, h.1, h.2.1, h.2.2.1, h.2.2.2, ?_, ?_, by omega⟩
    · exact coefficientWithin_of_cost T n _ cw.1 (by omega)
    · intro j
      have h : (cw.2 j).natAbs ≤ ∑ l, (cw.2 l).natAbs := Finset.single_le_sum
        (f := fun l => (cw.2 l).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hSum : (∑ l, (cw.2 l).natAbs) ≤ K n := by omega
      exact h.trans hSum

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.ResidualChartBudget

-- BEGIN COMPLETE MODULE ComparisonProof.ResidualChartTransport
section
                                          

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open HypersmoothCounterexamples.OverlapProof

namespace HypersmoothCounterexamples.Comparisons

def intChartSite {D : ℕ} (v : Quadrant D) : IntSite D := fun i => (v i : ℤ)

theorem intChartSite_natChart {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ)
    (u : Quadrant r) : intChartSite (natChart W u) = slideMatInt (chartIntMatrix W) (intChartSite u) := by
  funext i
  change ((∑ j, W i j * u j : ℕ) : ℤ) = ∑ j, (W i j : ℤ) * (u j : ℤ)
  push_cast
  rfl

theorem chart_translate_siteShiftBy {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ)
    (o : Quadrant D) (u : Quadrant r) (w : IntSite r) (z : ℤ) :
    siteShiftBy (intChartSite (o + natChart W u)) (slideMatInt (chartIntMatrix W) w) z =
      intChartSite o + slideMatInt (chartIntMatrix W) (siteShiftBy (intChartSite u) w z) := by
  have ho : intChartSite (o + natChart W u) = intChartSite o + intChartSite (natChart W u) := by
    funext i
    exact Nat.cast_add (o i) (natChart W u i)
  rw [ho, intChartSite_natChart]
  funext i
  simp only [siteShiftBy, Pi.add_apply, slideMatInt, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  have hz : (∑ j, z * (chartIntMatrix W i j * w j)) =
      ∑ j, chartIntMatrix W i j * (z * w j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hz, add_assoc]

theorem chartInt_lower {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ)
    (hRow : ∀ i, ∃ j, 0 < W i j) (u : IntSite r) (n : ℕ) (hu : ∀ j, (n : ℤ) ≤ u j) (i : Fin D) :
    (n : ℤ) ≤ slideMatInt (chartIntMatrix W) u i := by
  obtain ⟨j, hj⟩ := hRow i
  have hW : (1 : ℤ) ≤ (W i j : ℤ) := by exact_mod_cast hj
  have hnon (j : Fin r) : 0 ≤ u j := (Int.natCast_nonneg n).trans (hu j)
  have hp : u j ≤ (W i j : ℤ) * u j := by
    conv_lhs => rw [← one_mul (u j)]
    exact mul_le_mul_of_nonneg_right hW (hnon j)
  have hs : (W i j : ℤ) * u j ≤ ∑ j, (W i j : ℤ) * u j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (Int.natCast_nonneg _) (hnon j)) (Finset.mem_univ j)
  exact (hu j).trans (hp.trans hs)

theorem chartInt_upper {D r : ℕ} (W : Matrix (Fin D) (Fin r) ℕ)
    (u : IntSite r) (n M : ℕ) (hu : ∀ j, u j ≤ (n : ℤ))
    (hRow : chartRowBound W ≤ M) (i : Fin D) :
    slideMatInt (chartIntMatrix W) u i ≤ (n : ℤ) * (M : ℤ) := by
  have hrow : (∑ j, (W i j : ℤ)) ≤ (M : ℤ) := by
    exact_mod_cast (row_sum_le_chartRowBound W i).trans hRow
  change (∑ j, (W i j : ℤ) * u j) ≤ (n : ℤ) * (M : ℤ)
  calc
    _ ≤ ∑ j, (W i j : ℤ) * (n : ℤ) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hu j) (Int.natCast_nonneg _)
    _ = (∑ j, (W i j : ℤ)) * (n : ℤ) := (Finset.sum_mul ..).symm
    _ ≤ (M : ℤ) * (n : ℤ) := mul_le_mul_of_nonneg_right hrow (Int.natCast_nonneg _)
    _ = _ := mul_comm _ _

def residualReadRadius (K : ℕ → ℕ) (l : ℕ) : ℕ := l + slideHeight K l * K l

/-- The stabilized pair agrees at matching sites far out in each translated chart. -/
theorem corridorPair_chart_agrees {k : ℕ} (hk : 0 < k)
    {f : TesterSpace k → Quadrant (k + 2) → Bool} {code : Bool → Cantor}
    {b K : ℕ → ℕ} {I : SlideAlphabets k} {head : TesterSpace k}
    {N : ℕ} {a a' : Fin k → Quadrant (k + 2)}
    (hStab : SlideStabilization f code b (residualReadRadius K) I head N a a')
    (hBounds : slideBounds b K) (hSigned : residualSignedChoicesFit hk K)
    (hg : goodSlideMatrix (slideMatrix a a'))
    {x y : TesterSpace k} (hPair : corridorPair I head b N ⟨0,hk⟩ true x y)
    (W : Matrix (Fin (k + 2)) (Fin (k + 1)) ℕ) (hW : W ∈ residualSlideCharts (slideMatrix a a'))
    (o : Quadrant (k + 2)) :
    ∃ m : ℕ, ∀ u : Quadrant (k + 1), (∀ j, m ≤ u j) →
      f x (o + natChart W u) = f y (o + natChart W u) := by
  classical
  let T := slideMatrix a a'
  obtain ⟨_, _, hRow⟩ := (residualSlideCharts_spec T hg).1 W hW
  let B := max N (Finset.univ.sup o)
  have hNB : N ≤ B := le_max_left _ _
  have hK := hBounds.1 hNB
  have hO (i : Fin (k + 2)) : o i ≤ B :=
    (Finset.le_sup (f := o) (Finset.mem_univ i)).trans (le_max_right _ _)
  let m := 2 * K B + slideHeight K B + 1
  refine ⟨m, ?_⟩
  intro u hu
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ u
    ⟨(0 : Fin (k+1)), Finset.mem_univ _⟩
  have hiBig : slideHeight K B < u i := by have h := hu i; dsimp [m] at h; omega
  obtain ⟨l, hl, huSmall, huLarge⟩ := boundary_shell_for_site hBounds.1 u i
    (fun j => hi j (Finset.mem_univ j)) hiBig
  have hlN : N ≤ l := hNB.trans hl.le
  have hTBound := slideMatrix_columns_bound hStab.2.2.2.2.2.1
  obtain ⟨c, w, hCW, hC0, _, hPos, hFit, hWabs, hWrow⟩ :=
    hSigned N hStab.2.2.1 T hTBound hg W hW i
  have hUnit : ∀ j, 2 * K N ≤ u j := by
    intro j
    have h := hu j
    dsimp [m] at h
    omega
  have huBig : (slidePeak l+3) * K N < u i :=
    (Nat.mul_le_mul_left _ hK).trans_lt huLarge
  have hShift := boundaryCorridor_deep (N := N) hlN u i w hUnit huBig hWabs hPos
  let v := intChartSite (o + natChart W u)
  have hDeep (s : ℕ) (h : Fin (k + 2)) :
      (2 * K N : ℤ) ≤ siteShiftBy v (slideMatInt T c) (total ((slideSigns N l).take s)) h := by
    have eh := congrFun (chart_translate_siteShiftBy W o u w (total ((slideSigns N l).take s))) h
    rw [hCW, eh]
    have hLower := chartInt_lower W hRow _ (2 * K N) (hShift s) h
    push_cast at hLower
    change (2 * (K N : ℤ)) ≤ (o h : ℤ) + _
    exact hLower.trans (le_add_of_nonneg_left (Int.natCast_nonneg _))
  obtain ⟨p, q, hp, hq, hSame, hTrans⟩ :=
    corridorTransport_of_stabilization hStab hBounds c hFit ⟨0,hk⟩ hC0 true x y hPair l hlN
  have hSite : quadrantOfIntSite v = o + natChart W u := by
    funext h
    change ((o + natChart W u) h : ℤ).toNat = (o + natChart W u) h
    exact Int.toNat_natCast _
  have hE : f x (o + natChart W u) = f p (quadrantOfIntSite (v + slideMatInt T c)) ∧
      f y (o + natChart W u) = f q (quadrantOfIntSite (v + slideMatInt T c)) := by
    have h := hTrans v hDeep
    rw [hSite] at h
    exact h
  have hSmall (j : Fin (k + 1)) : siteShiftBy (intChartSite u) w 1 j ≤ (slideHeight K l : ℤ) := by
    change (u j : ℤ) + 1 * w j ≤ (slideHeight K l : ℤ)
    have hw := hWabs j
    have hs := huSmall j
    omega
  have hRadius (h : Fin (k + 2)) :
      quadrantOfIntSite (v + slideMatInt T c) h ≤ residualReadRadius K l := by
    change (v h + slideMatInt T c h).toNat ≤ _
    have hEq := congrFun (chart_translate_siteShiftBy W o u w 1) h
    rw [← hCW] at hEq
    simp only [siteShiftBy, one_mul] at hEq
    rw [hEq]
    have hRowN := hWrow.trans (hBounds.1 hlN)
    have hUp := chartInt_upper W _ (slideHeight K l) (K l) hSmall hRowN h
    have ho := (hO h).trans hl.le
    change ((o h : ℤ) + slideMatInt (chartIntMatrix W) (siteShiftBy (intChartSite u) w 1) h).toNat ≤ _
    unfold residualReadRadius
    push_cast
    omega
  rw [hE.1, hE.2]
  exact hStab.2.2.2.2.1 (inferInstance : Finite Bool) l p q hp hq hSame _ hRadius

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.ResidualChartTransport

-- BEGIN COMPLETE MODULE ComparisonProof.ResidualNonreduction
section
                                             
                                                                                  

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open Filter

namespace HypersmoothCounterexamples.Comparisons

theorem corridorPair_paddedSlide {k : ℕ} {b K : ℕ → ℕ} {I : SlideAlphabets k}
    {head : TesterSpace k} {N : ℕ} {j : Fin k} {x y : TesterSpace k}
    (hI : orderedSlideAlphabets I b) (hBounds : slideBounds b K) (hHead : head ∈ slideBox I)
    (hPair : corridorPair I head b N j true x y) :
    paddedSlide I N j x y := by
  refine ⟨hPair.1, hPair.2.1, corridorPair_positiveSlide hPair, ?_⟩
  let X (side : Bool) := canonicalCorridorTail hI hBounds N j true side
  have e := canonicalCorridorTail_tester_pair hPair hI hBounds hHead
  intro n hn q
  constructor
  · rw [← e.1, corridorTester_tail_word hI hHead (X false) j n hn]
    exact (X false j ⟨n,hn⟩).property q
  · rw [← e.2, corridorTester_tail_word hI hHead (X true) j n hn]
    exact (X true j ⟨n,hn⟩).property q

theorem slideMatReal_singleColumn {D k : ℕ} (T : SlideMatrix D k) (j : Fin k) :
    slideMatReal T (Pi.single j 1) = fun i => (T i j : ℝ) := by
  classical
  funext i
  unfold slideMatReal
  rw [Finset.sum_eq_single j]
  · simp
  · intro t _ ht
    simp [ht]
  · simp

theorem tester_notReducibleToResidual (k : ℕ) (hk : 0 < k) :
    ¬ BorelReducible (TesterRel k) (ResidualRel (k + 2)) := by
  classical
  rintro ⟨F, hF, hFRel⟩
  let f (x : TesterSpace k) := (F x).val
  have hf : Measurable f := measurable_subtype_coe.comp hF
  have hRel (x y : TesterSpace k) : TesterRel k x y ↔ ShiftRel (k + 2) Bool (f x) (f y) := hFRel x y
  let code (b : Bool) : Cantor := fun _ => b
  have hCode : Measurable code := measurable_of_countable code
  have hCodeInj : Function.Injective code := fun b a e => congrFun e 0
  obtain ⟨b, K, hBounds, hRanks, hChoices, hSigned⟩ := exists_residualSlideBudget hk
  let Q := residualReadRadius K
  obtain ⟨I, head, N, a, a', hStab⟩ :=
    stabilize_displacements k (k + 2) hk Bool f hf (fun x y => (hRel x y).mp)
      code hCode hCodeInj b Q hRanks
  let T := slideMatrix a a'
  have hRank := stabilized_displacements_rank_proof k (k + 2) hk Bool f hf hRel code hCode hCodeInj
    b Q K hBounds hChoices I head N a a' hStab
  have hGood : goodSlideMatrix T := ⟨hRank.1,hRank.2.1⟩
  let j : Fin k := ⟨0, hk⟩
  obtain ⟨x, y, hPair⟩ := exists_corridorPair hStab.1 hBounds hStab.2.1 N j true
  have actual := hStab.2.2.2.2.2.2 j x y hPair.2.2.1
    (corridorPair_paddedSlide hStab.1 hBounds hStab.2.1 hPair)
  let h : Fin (k + 2) → ℤ := fun i => T i j
  have hne : h ≠ 0 := by
    intro e
    have e' : slideMatReal T (Pi.single j 1) = slideMatReal T 0 := by
      rw [slideMatReal_singleColumn]
      funext i
      have hz := congrFun e i
      change T i j = 0 at hz
      simp [slideMatReal, hz]
    have hbad := congrFun (hGood.1 e') j
    simp at hbad
  obtain ⟨L, hL, hNormal⟩ :=
    rationalPlane_integralNormal (slidePlane T) (slidePlane_finrank T hGood) (slidePlane_hasPositive T)
  have hKernel : NormalValue L h = 0 := by
    have h' : (fun i => (h i : ℝ)) ∈ realSpan (slidePlane T) :=
      slidePlane_contains_image T ⟨Pi.single j 1, slideMatReal_singleColumn T j⟩
    rw [hNormal] at h'
    have e := LinearMap.mem_ker.mp h'
    rw [realIntegralNormal_intSite] at e
    exact_mod_cast e
  obtain ⟨level, hCof⟩ := (F y).property.2 L hL h hne hKernel
  choose mark hDepth hMark using hCof
  let neg : Quadrant (k + 2) := fun i => (-h i).toNat
  let pos : Quadrant (k + 2) := fun i => (h i).toNat
  let z (n : ℕ) := mark n + neg
  have zAffine : ∃ w : Fin (k + 2) → ℝ, ∀ n, realSite (z n) - w ∈ realSpan (slidePlane T) := by
    refine ⟨realSite (z 0), fun n => ?_⟩
    rw [hNormal, LinearMap.mem_ker, map_sub]
    have add' (n : ℕ) : realSite (z n) = realSite (mark n) + realSite neg := by
      funext i
      exact Nat.cast_add _ _
    rw [add' n, add' 0, map_add, map_add, realIntegralNormal_site L (mark n),
      realIntegralNormal_site L (mark 0), (hMark n).1, (hMark 0).1, sub_self]
  have zGrow (m : ℕ) : ∀ᶠ n in atTop, ∀ i, m ≤ z n i := by
    filter_upwards [eventually_ge_atTop m] with n hn
    intro i
    exact hn.trans ((hDepth n i).trans (Nat.le_add_right _ _))
  obtain ⟨W, hW, o, s, u, hs, hChart, huGrow⟩ :=
    (residualSlideCharts_spec T hGood).2 z zAffine zGrow
  obtain ⟨m, heq⟩ := corridorPair_chart_agrees hk hStab hBounds hSigned hGood hPair W hW o
  let M := Finset.univ.sup (a j)
  have hDepthSub : ∀ᶠ n in atTop, ∀ i, M ≤ z (s n) i :=
    hs.tendsto_atTop.eventually (zGrow M)
  obtain ⟨n, hd, hu⟩ := (hDepthSub.and (huGrow m)).exists
  have synchronous : f x (z (s n)) = f y (z (s n)) := by
    rw [hChart n]
    exact heq (u n) hu
  let site := z (s n) - a j
  have hn' (i : Fin (k + 2)) : a j i ≤ z (s n) i :=
    (Finset.le_sup (f := a j) (Finset.mem_univ i)).trans (hd i)
  have hLeft : site + a j = z (s n) := by
    funext i
    change z (s n) i - a j i + a j i = z (s n) i
    exact Nat.sub_add_cancel (hn' i)
  have hRight : site + a' j = mark (s n) + pos := by
    funext i
    have hD := hn' i
    change a j i ≤ mark (s n) i + (-h i).toNat at hD
    change mark (s n) i + (-h i).toNat - a j i + a' j i =
      mark (s n) i + (h i).toNat
    have hT : h i = (a' j i : ℤ) - (a j i : ℤ) := rfl
    omega
  have hActual := congrFun actual site
  change f x (site + a j) = f y (site + a' j) at hActual
  rw [hLeft, hRight] at hActual
  exact (hMark (s n)).2 (hActual.symm.trans synchronous)

theorem countableNotReducibleToResidual_proof
    (d : ℕ) (hd : 2 ≤ d) : ¬ BorelReducible (ShiftRel d ℕ) (ResidualRel (d + 1)) := by
  cases d with
  | zero => omega
  | succ k =>
    intro h
    exact tester_notReducibleToResidual k (by omega) ((tester_borelReduction k).trans h)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.ResidualNonreduction

-- BEGIN COMPLETE MODULE ComparisonProof.BenchFoundations
section
                                                 
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem bench_actionRel_equivalence {d : ℕ} {X : Type*}
    [AddAction (Quadrant d) X] : Equivalence (ActionRel (d := d) (X := X)) := by
  refine ⟨fun x => ⟨0, 0, rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a, b, h⟩
    exact ⟨b, a, h.symm⟩
  · rintro x y z ⟨a, b, h⟩ ⟨c, e, h'⟩
    refine ⟨c + a, b + e, ?_⟩
    rw [add_vadd, h, ← add_vadd, add_comm c b, add_vadd, h', ← add_vadd]

theorem bench_actionRel_translate {d : ℕ} {X : Type*} [AddAction (Quadrant d) X]
    (a : Quadrant d) (x : X) : ActionRel (d := d) x (a +ᵥ x) :=
  ⟨a, 0, (zero_vadd (Quadrant d) (a +ᵥ x)).symm⟩

theorem bench_actionRel_cantor {d : ℕ} {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) :
    BorelReducible (ActionRel (d := d) (X := X)) (ShiftRel d Cantor) := by
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  refine ⟨fun x a => code (a +ᵥ x), measurable_pi_lambda _ (fun a => hcode.comp (hT a)), ?_⟩
  intro x y
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, funext (fun v => ?_)⟩
    change code ((v + a) +ᵥ x) = code ((v + b) +ᵥ y)
    rw [add_vadd, add_vadd, h]
  · rintro ⟨a, b, h⟩
    refine ⟨a, b, hinj ?_⟩
    simpa [forward] using congrFun h (0 : Quadrant d)

theorem bench_eventualEq_equivalence {A : Type*} : Equivalence (@EventualEq A) := by
  refine ⟨fun x => ⟨0, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro x y ⟨n, hn⟩
    exact ⟨n, fun k hk => (hn k hk).symm⟩
  · rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨max n m, fun k hk =>
      (hn k ((le_max_left n m).trans hk)).trans (hm k ((le_max_right n m).trans hk))⟩

theorem bench_measurableSet_eventualEq {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {p : (ℕ → A) × (ℕ → A) | EventualEq p.1 p.2} := by
  classical
  have heq : {p : (ℕ → A) × (ℕ → A) | EventualEq p.1 p.2} =
      ⋃ n : ℕ, ⋂ k : ℕ, ⋂ _ : n ≤ k, {p : (ℕ → A) × (ℕ → A) | p.1 k = p.2 k} := by
    ext p
    simp [EventualEq]
  rw [heq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd)

theorem bench_hypersmooth_iff_borelReducible_E1 {X : Type*} [MeasurableSpace X]
    {E : X → X → Prop} : Hypersmooth E ↔ BorelReducible E E1 := by
  constructor
  · rintro ⟨F, hF, hMono, hUnion⟩
    choose q hq hClass using hF
    refine ⟨fun x n => q n x, measurable_pi_lambda _ hq, fun x y => ?_⟩
    change E x y ↔ EventualEq (fun n => q n x) (fun n => q n y)
    rw [hUnion]
    constructor
    · rintro ⟨n, hn⟩
      have hm : Monotone (fun k => F k x y) :=
        monotone_nat_of_le_succ (fun k => hMono k x y)
      exact ⟨n, fun k hk => (hClass k x y).mp (hm hk hn)⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, (hClass n x y).mpr (hn n le_rfl)⟩
  · intro h
    apply hypersmooth_of_borelReducible h
    obtain ⟨code, hcode, hinj⟩ :=
      MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ → Cantor)
    refine ⟨fun n x y => ∀ k, n ≤ k → x k = y k, ?_, ?_, fun _ _ => Iff.rfl⟩
    · intro n
      refine ⟨fun x => code (fun k => x (n + k)), ?_, ?_⟩
      · exact hcode.comp (measurable_pi_lambda _ (fun k => measurable_pi_apply (n + k)))
      · intro x y
        constructor
        · intro hxy
          exact congrArg code (funext (fun k => hxy _ (Nat.le_add_right _ _)))
        · intro hxy k hk
          simpa [Nat.add_sub_of_le hk] using congrFun (hinj hxy) (k - n)
    · intro n x y h k hk
      exact h k ((Nat.le_succ n).trans hk)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchFoundations

-- BEGIN COMPLETE MODULE ComparisonProof.BenchJumpQuotient
section
                                       

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- Only shifts lying in the image of the given subaction are used. -/
def SubactionFuture {d : ℕ} {M X : Type*} [AddMonoid M] [AddAction (Quadrant d) X]
    (e : M →+ Quadrant d) (x y : X) : Prop :=
  ∃ u v : M, e u +ᵥ x = e v +ᵥ y

/-- Code the subaction classes of named translates using a section of the
quotient. Cofinal kernel shifts allow the two witnesses to be padded. -/
theorem bench_quotient_jump_bounds {d : ℕ} {M G X : Type*}
    [AddMonoid M] [AddCommGroup G] [Countable G]
    [MeasurableSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (e : M →+ Quadrant d) (proj : Quadrant d →+ G) (sectionMap : G → Quadrant d)
    (hSection : Function.RightInverse sectionMap proj)
    (hAlign : ∀ a b : Quadrant d, proj a = proj b →
      ∃ u v : M, a + e u = b + e v)
    (hDeep : ∀ a : Quadrant d, ∃ u : M, a ≤ e u)
    (hSmall : BorelReducible (SubactionFuture (X := X) e) E1) :
    BorelReducible (ActionRel (d := d) (X := X)) (BernoulliJump (G := G) E1) ∧
      BorelReducible (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) := by
  obtain ⟨name, hName, hClass⟩ := hSmall
  let q (x : X) (g : G) := name (sectionMap g +ᵥ x)
  have hMeas (g : G) : Measurable (fun x => q x g) := hName.comp (hT (sectionMap g))
  have align {x y : X} {a b : Quadrant d} (hab : a +ᵥ x = b +ᵥ y) (g : G) :
      E1 (q x (g + (proj a - proj b))) (q y g) := by
    let A := sectionMap (g + (proj a - proj b))
    let B := sectionMap g
    have hAB : proj (A + b) = proj (B + a) := by
      rw [map_add, map_add]
      change proj (sectionMap (g + (proj a - proj b))) + proj b =
        proj (sectionMap g) + proj a
      rw [hSection, hSection]
      abel
    obtain ⟨m, n, hmn⟩ := hAlign (A + b) (B + a) hAB
    obtain ⟨v, hv⟩ := hDeep (fun i => max (a i) (b i))
    have hAv : a ≤ A + e m + e v := fun i =>
      ((le_max_left _ _).trans (hv i)).trans (by simp)
    have hBv : b ≤ B + e n + e v := fun i =>
      ((le_max_right _ _).trans (hv i)).trans (by simp)
    let c : Quadrant d := A + e m + e v - a
    have haEq : A + e m + e v = c + a := by
      ext i
      change (A i + e m i) + e v i = (A i + e m i + e v i - a i) + a i
      exact (Nat.sub_add_cancel (hAv i)).symm
    have hbEq : B + e n + e v = c + b := by
      ext i
      have hw := congrFun hmn i
      have ha := congrFun haEq i
      simp only [Pi.add_apply] at hw ha ⊢
      omega
    apply (hClass _ _).mp
    refine ⟨m + v, n + v, ?_⟩
    change e (m + v) +ᵥ (A +ᵥ x) = e (n + v) +ᵥ (B +ᵥ y)
    rw [← add_vadd, ← add_vadd, map_add, map_add]
    have hL : e m + e v + A = c + a := by
      rw [← haEq]
      ac_rfl
    have hR : e n + e v + B = c + b := by
      rw [← hbEq]
      ac_rfl
    rw [hL, hR, add_vadd, add_vadd, hab]
  have reflect (x y : X) (g h : G) (he : E1 (q x g) (q y h)) :
      ActionRel (d := d) x y := by
    obtain ⟨a, b, hab⟩ := (hClass _ _).mpr he
    exact ⟨e a + sectionMap g, e b + sectionMap h, by
      simpa only [add_vadd] using hab⟩
  constructor
  · refine ⟨q, measurable_pi_lambda _ hMeas, fun x y => ?_⟩
    constructor
    · rintro ⟨a, b, hab⟩
      exact ⟨proj a - proj b, align hab⟩
    · rintro ⟨c, h⟩
      exact reflect x y (0 + c) 0 (h 0)
  · obtain ⟨enumeration, hEnumeration⟩ := exists_surjective_nat G
    refine ⟨fun x i => q x (enumeration i),
      measurable_pi_lambda _ (fun i => hMeas (enumeration i)), fun x y => ?_⟩
    constructor
    · rintro ⟨a, b, hab⟩
      let c := proj a - proj b
      constructor
      · intro i
        obtain ⟨j, hj⟩ := hEnumeration (enumeration i - c)
        exact ⟨j, by simpa [hj, c] using align hab (enumeration i - c)⟩
      · intro j
        obtain ⟨i, hi⟩ := hEnumeration (enumeration j + c)
        exact ⟨i, by simpa [hi, c] using align hab (enumeration j)⟩
    · intro h
      obtain ⟨j, hj⟩ := h.1 0
      exact reflect x y (enumeration 0) (enumeration j) hj

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchJumpQuotient

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPlanarBasics
section
                                        
                                   
                           

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

/-- The planar observation criterion for spaces in the base universe. -/
def PlanarObservationCriterion : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant 2) X],
    (∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x)) →
    (∀ x : X, Function.Injective (fun a : Quadrant 2 => a +ᵥ x)) →
    ∀ (φ : ℕ → X → Quadrant 2 → Bool),
      (∀ i, Measurable (φ i)) →
      (∀ (i : ℕ) (a : Quadrant 2) (x : X),
        φ i (a +ᵥ x) = forward a (φ i x)) →
      (∀ (x : X) (v : Fin 2 → ℤ), (∀ i, IsEventualPeriod (φ i x) v) → v = 0) →
      Hypersmooth (ActionRel (d := 2) (X := X))

/-- A forward-invariant subtype carries a shift action along any monoid
homomorphism into its coordinate quadrant. -/
@[reducible] def bench_subtypeShiftAction {d : ℕ} {M A : Type*} [AddMonoid M]
    (P : (Quadrant d → A) → Prop)
    (hP : ∀ a x, P x → P (forward a x)) (e : M →+ Quadrant d) :
    AddAction M (Subtype P) where
  vadd u x := ⟨forward (e u) x.val, hP _ _ x.property⟩
  zero_vadd x := Subtype.ext (by
    change forward (e 0) x.val = x.val
    rw [map_zero, quadrantForward_zero])
  add_vadd u v x := Subtype.ext (by
    change forward (e (u + v)) x.val = forward (e u) (forward (e v) x.val)
    rw [map_add, forward_add_eq])

theorem bench_subtypeShift_measurable {d : ℕ} {M A : Type*} [AddMonoid M]
    [MeasurableSpace A] (P : (Quadrant d → A) → Prop)
    (hP : ∀ a x, P x → P (forward a x)) (e : M →+ Quadrant d) (a : M) :
    letI := bench_subtypeShiftAction P hP e
    Measurable (fun x : Subtype P => a +ᵥ x) :=
  ((forward_measurable (e a)).comp measurable_subtype_coe).subtype_mk

theorem bench_subtypeShift_free {d : ℕ} {M A : Type*} [AddMonoid M]
    (P : (Quadrant d → A) → Prop)
    (hP : ∀ a x, P x → P (forward a x)) (e : M →+ Quadrant d)
    (hInjective : Function.Injective e)
    (hfree : ∀ x : Subtype P, HasFreeTranslates x.val) :
    letI := bench_subtypeShiftAction P hP e
    ∀ x : Subtype P, Function.Injective (fun a : M => a +ᵥ x) :=
  fun x _ _ h => hInjective (hfree x (congrArg Subtype.val h))

theorem bench_subtypeShift_actionRel {d : ℕ} {A : Type*}
    (P : (Quadrant d → A) → Prop)
    (hP : ∀ a x, P x → P (forward a x)) (x y : Subtype P) :
    letI := bench_subtypeShiftAction P hP (AddMonoidHom.id (Quadrant d))
    ActionRel (d := d) x y ↔ ShiftRel d A x.val y.val := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, congrArg Subtype.val h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a, b, Subtype.ext h⟩

theorem bench_eventualPeriod_iff {d : ℕ} {A : Type*}
    (x : Quadrant d → A) (v : Fin d → ℤ) :
    IsEventualPeriod x v ↔ v ∈ periodGroup x := by
  simp only [IsEventualPeriod, mem_periodGroup]
  constructor <;> rintro ⟨a, b, hab, h⟩ <;> exact ⟨a, b, hab, h.symm⟩

theorem bench_not_period_of_cofinal_disagrees {d : ℕ} {A : Type*}
    {x : Quadrant d → A} {v : Fin d → ℤ} (hv : IsCofinal (Disagrees x v)) :
    ¬ IsEventualPeriod x v := by
  rintro ⟨a, b, hab, heq⟩
  let N := Finset.univ.sup a + Finset.univ.sup b
  obtain ⟨u, hu, hdiff⟩ := hv N
  have hAu (i : Fin d) : a i ≤ u i :=
    (Finset.le_sup (f := a) (Finset.mem_univ i)).trans ((Nat.le_add_right _ _).trans (hu i))
  let s : Quadrant d := fun i => u i + (v i).toNat - a i
  have hSa : s + a = fun i => u i + (v i).toNat := by
    funext i
    change (u i + (v i).toNat - a i) + a i = _
    exact Nat.sub_add_cancel ((hAu i).trans (Nat.le_add_right _ _))
  have hSb : s + b = fun i => u i + (-v i).toNat := by
    funext i
    have h := congrFun heq i
    change (u i + (v i).toNat - a i) + b i = u i + (-v i).toNat
    have := hAu i
    omega
  exact hdiff (by simpa [forward, hSa, hSb] using congrFun hab s)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPlanarBasics

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPlanarCode
section
                                        

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

/-- Appending an initial summand bit to a Cantor real. -/
def bench_tag (b : Bool) (r : Cantor) : Cantor
  | 0 => b
  | n + 1 => r n

theorem bench_tag_measurable (b : Bool) : Measurable (bench_tag b) := by
  apply measurable_pi_lambda
  intro n
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply n

theorem bench_tag_injective (b : Bool) : Injective (bench_tag b) :=
  fun _ _ h => funext fun i => congrFun h (i + 1)

theorem bench_tag_label {b c : Bool} {u v : Cantor} (h : bench_tag b u = bench_tag c v) :
    b = c :=
  congrFun h 0

theorem bench_sumShift_to_shift (d : ℕ) :
    BorelReducible (SumRel (ShiftRel d Cantor) (ShiftRel d Cantor)) (ShiftRel d Cantor) := by
  let g (b : Bool) (x : Quadrant d → Cantor) := bench_tag b ∘ x
  refine ⟨Sum.elim (g false) (g true), ?_, ?_⟩
  · exact (measurable_pi_lambda _ (fun i => (bench_tag_measurable false).comp
      (measurable_pi_apply i))).sumElim (measurable_pi_lambda _ (fun i =>
      (bench_tag_measurable true).comp (measurable_pi_apply i)))
  intro x y
  cases x <;> cases y
  · exact (shiftRel_letterMap_iff (bench_tag_injective false) _ _).symm
  · exact ⟨False.elim, fun ⟨_, _, h⟩ => Bool.false_ne_true (bench_tag_label (congrFun h 0))⟩
  · exact ⟨False.elim, fun ⟨_, _, h⟩ => Bool.false_ne_true (bench_tag_label (congrFun h 0)).symm⟩
  · exact (shiftRel_letterMap_iff (bench_tag_injective true) _ _).symm

theorem bench_sumRankOneJump_to_jump :
    BorelReducible (SumRel (BernoulliJump (G := ℤ) E1) (BernoulliJump (G := ℤ) E1))
      (BernoulliJump (G := ℤ) E1) := by
  let g (b : Bool) (x : ℤ → ℕ → Cantor) (i : ℤ) (n : ℕ) := bench_tag b (x i n)
  have hMeas (b : Bool) : Measurable (g b) :=
    measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun n =>
      (bench_tag_measurable b).comp ((measurable_pi_apply n).comp (measurable_pi_apply i))))
  have hPres (x y : ℤ → ℕ → Cantor) (b : Bool) :
      BernoulliJump (G := ℤ) E1 x y ↔ BernoulliJump (G := ℤ) E1 (g b x) (g b y) := by
    constructor
    · rintro ⟨c, h⟩
      refine ⟨c, fun i => ?_⟩
      obtain ⟨n, hn⟩ := h i
      exact ⟨n, fun k hk => congrArg (bench_tag b) (hn k hk)⟩
    · rintro ⟨c, h⟩
      refine ⟨c, fun i => ?_⟩
      obtain ⟨n, hn⟩ := h i
      exact ⟨n, fun k hk => bench_tag_injective b (hn k hk)⟩
  have hLabel {x y : ℤ → ℕ → Cantor} {b c : Bool}
      (h : BernoulliJump (G := ℤ) E1 (g b x) (g c y)) : b = c := by
    obtain ⟨_, hi⟩ := h
    obtain ⟨n, hn⟩ := hi 0
    exact bench_tag_label (hn n le_rfl)
  refine ⟨Sum.elim (g false) (g true), (hMeas false).sumElim (hMeas true), ?_⟩
  intro x y
  cases x <;> cases y
  · exact hPres _ _ false
  · exact ⟨False.elim, fun h => Bool.false_ne_true (hLabel h)⟩
  · exact ⟨False.elim, fun h => Bool.false_ne_true (hLabel h).symm⟩
  · exact hPres _ _ true

theorem bench_E1_square_to_E1 : BorelReducible (ProdRel E1 E1) E1 := by
  obtain ⟨code, hm, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (Cantor × Cantor)
  let f (x : (ℕ → Cantor) × (ℕ → Cantor)) (n : ℕ) := code (x.1 n, x.2 n)
  refine ⟨f, measurable_pi_lambda _ (fun n => hm.comp
    (((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd))), ?_⟩
  intro x y
  constructor
  · rintro ⟨⟨k,hk⟩, ⟨l,hl⟩⟩
    exact ⟨max k l, fun n hn => congrArg code (Prod.ext
      (hk n ((le_max_left _ _).trans hn)) (hl n ((le_max_right _ _).trans hn)))⟩
  · rintro ⟨k,hk⟩
    exact ⟨⟨k, fun n hn => congrArg Prod.fst (hinj (hk n hn))⟩,
      ⟨k, fun n hn => congrArg Prod.snd (hinj (hk n hn))⟩⟩

theorem bench_E1_to_planarShift : BorelReducible E1 (ShiftRel 2 Cantor) := by
  obtain ⟨code, hm, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ × Cantor)
  let g (x : ℕ → Cantor) (u : Quadrant 2) := code (u 0, x (u 0))
  refine ⟨g, measurable_pi_lambda _ (fun u => hm.comp
    (measurable_const.prodMk (measurable_pi_apply (u 0)))), ?_⟩
  intro x y
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨fun _ => n, fun _ => n, funext (fun u => ?_)⟩
    exact congrArg code (Prod.ext rfl (hn (u 0 + n) (Nat.le_add_left _ _)))
  · rintro ⟨a, b, hab⟩
    have hc (i : Quadrant 2) : ((i 0 + a 0), x (i 0 + a 0)) =
        ((i 0 + b 0), y (i 0 + b 0)) := hinj (congrFun hab i)
    have ha : a 0 = b 0 := by simpa using congrArg Prod.fst (hc 0)
    refine ⟨a 0, fun k hk => ?_⟩
    have hd := congrArg Prod.snd (hc (fun _ => k - a 0))
    simpa only [← ha, Nat.sub_add_cancel hk] using hd

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPlanarCode

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPlanarAbsorb
section
                                      
                                                                          

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

private abbrev Array := Quadrant 2 → Cantor

private def BitLayer (i : ℕ) (x : Array) : Quadrant 2 → Bool := fun u => x u i

private theorem layer_measurable (i : ℕ) : Measurable (BitLayer i) :=
  measurable_pi_lambda _ (fun u => (measurable_pi_apply i).comp (measurable_pi_apply u))

private def HasPeriodInEveryLayer (x : Array) (v : Fin 2 → ℤ) : Prop :=
  ∀ i : ℕ, v ∈ periodGroup (BitLayer i x)

private theorem periodInEveryLayer_measurable (v : Fin 2 → ℤ) :
    MeasurableSet {x : Array | HasPeriodInEveryLayer x v} := by
  simp only [HasPeriodInEveryLayer, setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_periodGroup_mem (A := Bool) v).preimage (layer_measurable i)

private theorem periodInEveryLayer_invariant {x y : Array} (h : CommonFuture x y)
    (v : Fin 2 → ℤ) : HasPeriodInEveryLayer x v ↔ HasPeriodInEveryLayer y v := by
  obtain ⟨a, b, hab⟩ := h
  have hl (i : ℕ) : CommonFuture (BitLayer i x) (BitLayer i y) :=
    ⟨a, b, congrArg (BitLayer i) hab⟩
  exact forall_congr' fun i => by rw [periodGroup_eq_of_commonFuture (hl i)]

private def ZeroIntersection (x : Array) : Prop :=
  ∀ v, HasPeriodInEveryLayer x v → v = 0

private theorem zeroIntersection_measurable : MeasurableSet (setOf ZeroIntersection) := by
  classical
  change MeasurableSet {x : Array | ∀ v : Fin 2 → ℤ, HasPeriodInEveryLayer x v → v = 0}
  simp only [setOf_forall]
  refine MeasurableSet.iInter fun v => ?_
  by_cases h : v = 0
  · simp [h]
  · simp only [h, imp_false]
    exact (periodInEveryLayer_measurable v).compl

private theorem zeroIntersection_invariant {x y : Array} (h : CommonFuture x y) :
    ZeroIntersection x ↔ ZeroIntersection y :=
  forall_congr' fun v => imp_congr (periodInEveryLayer_invariant h v) Iff.rfl

private theorem free_measurable : MeasurableSet {x : Array | HasFreeTranslates x} := by
  classical
  simp only [HasFreeTranslates, Injective, setOf_forall]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, imp_false]
    exact (measurableSet_eq_fun (forward_measurable (A := Cantor) a)
      (forward_measurable b)).compl

private theorem hasFree_forward (a : Quadrant 2) {x : Array} (hx : HasFreeTranslates x) :
    HasFreeTranslates (forward a x) := by
  intro b c h
  change forward b (forward a x) = forward c (forward a x) at h
  rw [forward_add_eq, forward_add_eq] at h
  exact add_right_cancel (hx h)

private abbrev AllFree := FreeArray 2 Cantor
private abbrev ZeroPart := {x : Array // HasFreeTranslates x ∧ ZeroIntersection x}
private abbrev NonzeroPart := {x : Array // HasFreeTranslates x ∧ ¬ ZeroIntersection x}

private def onZeroShift (x y : ZeroPart) : Prop := CommonFuture x.val y.val
private def onNonzeroShift (x y : NonzeroPart) : Prop := CommonFuture x.val y.val

private theorem zeroPart_forward (a : Quadrant 2) (x : Array)
    (hx : HasFreeTranslates x ∧ ZeroIntersection x) :
    HasFreeTranslates (forward a x) ∧ ZeroIntersection (forward a x) :=
  ⟨hasFree_forward a hx.1,
    (zeroIntersection_invariant (commonFuture_of_forward a x)).mp hx.2⟩

private def nonzeroForward (a : Quadrant 2) (x : NonzeroPart) : NonzeroPart :=
  ⟨forward a x.val, hasFree_forward a x.property.1,
    fun h => x.property.2 ((zeroIntersection_invariant (commonFuture_of_forward a x.val)).mpr h)⟩

private theorem zeroPart_hypersmooth (hplanar : PlanarObservationCriterion) :
    BorelReducible onZeroShift E1 := by
  let P (x : Array) := HasFreeTranslates x ∧ ZeroIntersection x
  have hm : MeasurableSet (setOf P) := free_measurable.inter zeroIntersection_measurable
  letI : StandardBorelSpace ZeroPart := hm.standardBorel
  let e := AddMonoidHom.id (Quadrant 2)
  letI := bench_subtypeShiftAction P zeroPart_forward e
  let obs (i : ℕ) (x : ZeroPart) := BitLayer i x.val
  have hH := hplanar ZeroPart
    (bench_subtypeShift_measurable P zeroPart_forward e)
    (bench_subtypeShift_free P zeroPart_forward e injective_id (fun x => x.property.1))
    obs (fun i => (layer_measurable i).comp measurable_subtype_coe) (fun _ _ _ => rfl)
    (fun x v h => x.property.2 v (fun i => (bench_eventualPeriod_iff _ _).mp (h i)))
  obtain ⟨f, hf, hr⟩ := bench_hypersmooth_iff_borelReducible_E1.mp hH
  exact ⟨f, hf, fun x y => (bench_subtypeShift_actionRel P zeroPart_forward x y).symm.trans
    (hr x y)⟩

private def plusPart (v : Fin 2 → ℤ) : Quadrant 2 := fun i => (v i).toNat

private theorem parts_equal_imply_period {A : Type*} {x : Quadrant 2 → A} {v : Fin 2 → ℤ}
    (h : forward (plusPart v) x = forward (plusPart (-v)) x) :
    v ∈ periodGroup x := by
  refine ⟨plusPart v, plusPart (-v), h, funext (fun i => ?_)⟩
  change (((v i).toNat : ℕ) : ℤ) - (((-v i).toNat : ℕ) : ℤ) = v i
  omega

private theorem exists_parts_equal_of_period {A : Type*} {x : Quadrant 2 → A}
    {v : Fin 2 → ℤ} (h : v ∈ periodGroup x) :
    ∃ a : Quadrant 2, forward (plusPart v) (forward a x) =
      forward (plusPart (-v)) (forward a x) := by
  obtain ⟨b, c, hb, hc⟩ := h
  let a : Quadrant 2 := b
  let p := plusPart v
  let q := plusPart (-v)
  have hbc : p + c = q + b := by
    funext i
    have e := congrFun hc i
    change (b i : ℤ) - c i = v i at e
    change (v i).toNat + c i = (-v i).toNat + b i
    omega
  refine ⟨a, ?_⟩
  rw [forward_add_eq, forward_add_eq]
  change forward (p + b) x = forward (q + b) x
  rw [← forward_add_eq, hb, forward_add_eq, hbc]

noncomputable section

attribute [local instance] Classical.propDecidable

private def chooseVector : ℕ → Fin 2 → ℤ :=
  Classical.choose (exists_surjective_nat (Fin 2 → ℤ))

private theorem chooseVector_surjective : Surjective chooseVector :=
  Classical.choose_spec (exists_surjective_nat (Fin 2 → ℤ))

private def VectorCandidate (x : NonzeroPart) (n : ℕ) : Prop :=
  chooseVector n ≠ 0 ∧ HasPeriodInEveryLayer x.val (chooseVector n)

private theorem vectorCandidate_exists (x : NonzeroPart) : ∃ n, VectorCandidate x n := by
  have h := x.property.2
  simp only [ZeroIntersection, not_forall] at h
  obtain ⟨v, hp, hv⟩ := h
  obtain ⟨n, rfl⟩ := chooseVector_surjective v
  exact ⟨n, hv, hp⟩

private def nonzeroVector (x : NonzeroPart) : Fin 2 → ℤ :=
  chooseVector (Nat.find (vectorCandidate_exists x))

private theorem nonzeroVector_measurable : Measurable nonzeroVector :=
  (measurable_of_countable chooseVector).comp (measurable_find vectorCandidate_exists
    (fun h => (MeasurableSet.const _).inter
      ((periodInEveryLayer_measurable (chooseVector h)).preimage measurable_subtype_coe)))

private theorem nonzeroVector_invariant {x y : NonzeroPart} (h : onNonzeroShift x y) :
    nonzeroVector x = nonzeroVector y := by
  have heq : VectorCandidate x = VectorCandidate y := by
    funext n
    exact propext (and_congr Iff.rfl (periodInEveryLayer_invariant h _))
  unfold nonzeroVector
  congr 1
  apply le_antisymm
  · apply Nat.find_min' (vectorCandidate_exists x)
    rw [heq]
    exact Nat.find_spec (vectorCandidate_exists y)
  · apply Nat.find_min' (vectorCandidate_exists y)
    rw [← heq]
    exact Nat.find_spec (vectorCandidate_exists x)

private def LayerDisagrees (x : NonzeroPart) (i : ℕ) : Prop :=
  forward (plusPart (nonzeroVector x)) (BitLayer i x.val) ≠
    forward (plusPart (-nonzeroVector x)) (BitLayer i x.val)

private theorem layerDisagrees_exists (x : NonzeroPart) : ∃ i, LayerDisagrees x i := by
  by_contra! h
  have hall : forward (plusPart (nonzeroVector x)) x.val =
      forward (plusPart (-nonzeroVector x)) x.val :=
    funext (fun u => funext (fun i => congrFun (not_not.mp (h i)) u))
  have hn : nonzeroVector x ≠ 0 := (Nat.find_spec (vectorCandidate_exists x)).1
  have hp : plusPart (nonzeroVector x) = plusPart (-nonzeroVector x) := x.property.1 hall
  apply hn
  funext i
  have hpi := congrFun hp i
  change (nonzeroVector x i).toNat = (-nonzeroVector x i).toNat at hpi
  exact (show nonzeroVector x i = 0 by omega)

private def clock (x : NonzeroPart) : ℕ := Nat.find (layerDisagrees_exists x)

private theorem clock_measurable : Measurable clock := by
  refine measurable_find layerDisagrees_exists fun i => ?_
  have hm : Measurable (fun p : (Fin 2 → ℤ) × NonzeroPart =>
      forward (plusPart p.1) (BitLayer i p.2.val)) := by
    refine measurable_from_prod_countable_right ?_
    intro v
    exact (forward_measurable (plusPart v)).comp ((layer_measurable i).comp measurable_subtype_coe)
  change MeasurableSet {x | _ ≠ _}
  have hNeg := (measurable_of_countable (fun v : Fin 2 → ℤ => -v)).comp
    nonzeroVector_measurable
  exact (measurableSet_eq_fun (hm.comp (nonzeroVector_measurable.prodMk measurable_id))
    (hm.comp (hNeg.prodMk measurable_id))).compl

private theorem clock_grows (x : NonzeroPart) (n : ℕ) :
    ∃ a : Quadrant 2, ∀ b : Quadrant 2, n ≤ clock (nonzeroForward (a + b) x) := by
  have hv : HasPeriodInEveryLayer x.val (nonzeroVector x) :=
    (Nat.find_spec (vectorCandidate_exists x)).2
  have h (i : Fin n) := exists_parts_equal_of_period (hv i.val)
  choose a ha using h
  let A : Quadrant 2 := fun k => Finset.univ.sup (fun i : Fin n => a i k)
  refine ⟨A, fun b => le_of_not_gt (fun hlt => ?_)⟩
  let z := nonzeroForward (A + b) x
  have hz : nonzeroVector z = nonzeroVector x :=
    nonzeroVector_invariant (commonFuture_symm (commonFuture_of_forward (A+b) x.val))
  let j : Fin n := ⟨clock z, hlt⟩
  have hj (k : Fin 2) : a j k ≤ A k + b k :=
    (Finset.le_sup (f := fun i : Fin n => a i k) (Finset.mem_univ j)).trans
      (Nat.le_add_right _ _)
  let c := A + b - a j
  have hc : c + a j = A + b := funext (fun k => Nat.sub_add_cancel (hj k))
  have hzprop : LayerDisagrees z (clock z) := Nat.find_spec (layerDisagrees_exists z)
  apply hzprop
  change forward (plusPart (nonzeroVector z)) (forward (A+b) (BitLayer j.val x.val)) =
    forward (plusPart (-nonzeroVector z)) (forward (A+b) (BitLayer j.val x.val))
  have align (s : Quadrant 2) :
      forward s (forward (A+b) (BitLayer j.val x.val)) =
        forward c (forward s (forward (a j) (BitLayer j.val x.val))) := by
    simp only [← hc, forward_add_eq]
    rw [add_left_comm s c (a j)]
  rw [hz, align, align, ha j]

private theorem nonzeroPart_absorbs :
    BorelReducible (ProdRel onNonzeroShift E1) (ShiftRel 2 Cantor) := by
  obtain ⟨code, hcode, hcode_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      (NonzeroPart × ℕ × (ℕ → Cantor))
  let D (x : NonzeroPart × (ℕ → Cantor)) (a : Quadrant 2) :=
    let z := nonzeroForward a x.1
    (z, clock z, fun j => x.2 (clock z + j))
  let f (x : NonzeroPart × (ℕ → Cantor)) (a : Quadrant 2) := code (D x a)
  have mZ (a : Quadrant 2) : Measurable (fun x : NonzeroPart × (ℕ → Cantor) =>
      nonzeroForward a x.1) :=
    ((forward_measurable a).comp (measurable_subtype_coe.comp measurable_fst)).subtype_mk
  have mN (a : Quadrant 2) : Measurable (fun x : NonzeroPart × (ℕ → Cantor) =>
      clock (nonzeroForward a x.1)) := clock_measurable.comp (mZ a)
  refine ⟨f, measurable_pi_lambda _ (fun a => hcode.comp ?_), ?_⟩
  · refine (mZ a).prodMk ((mN a).prodMk (measurable_pi_lambda _ fun j => ?_))
    have hEval : Measurable (fun p : ℕ × (ℕ → Cantor) => p.2 p.1) :=
      measurable_from_prod_countable_right (fun n => measurable_pi_apply n)
    exact hEval.comp (((mN a).add measurable_const).prodMk measurable_snd)
  intro x y
  constructor
  · rintro ⟨⟨a, b, hab⟩, ⟨n, hn⟩⟩
    let z := nonzeroForward a x.1
    obtain ⟨c, hc⟩ := clock_grows z n
    refine ⟨c+a, c+b, funext (fun u => congrArg code ?_)⟩
    have hState : nonzeroForward (u+(c+a)) x.1 = nonzeroForward (u+(c+b)) y.1 := by
      apply Subtype.ext
      change forward (u+(c+a)) x.1.val = forward (u+(c+b)) y.1.val
      simpa only [forward_add_eq, ← add_assoc] using congrArg (forward (u+c)) hab
    have hxState : nonzeroForward (u+(c+a)) x.1 = nonzeroForward (c+u) z := by
      apply Subtype.ext
      change forward (u+(c+a)) x.1.val = forward (c+u) (forward a x.1.val)
      rw [forward_add_eq]
      congr 1
      ac_rfl
    have hN := hc u
    rw [← hxState] at hN
    change D x (u+(c+a)) = D y (u+(c+b))
    dsimp only [D]
    rw [← hState]
    exact Prod.ext rfl (Prod.ext rfl (funext (fun j => hn _
      (hN.trans (Nat.le_add_right _ _)))))
  · rintro ⟨a, b, hab⟩
    have hD : D x a = D y b := by
      apply hcode_inj
      simpa only [forward, zero_add] using congrFun hab 0
    have hZ := congrArg Prod.fst hD
    refine ⟨⟨a,b,congrArg Subtype.val hZ⟩, clock (nonzeroForward a x.1), fun n hn => ?_⟩
    have hh := congrFun (congrArg (fun p => p.2.2) hD)
      (n - clock (nonzeroForward a x.1))
    change x.2 (clock (nonzeroForward a x.1) + _) =
      y.2 (clock (nonzeroForward b y.1) + _) at hh
    rw [← show nonzeroForward a x.1 = nonzeroForward b y.1 from hZ] at hh
    simpa only [Nat.add_sub_of_le hn] using hh

theorem bench_planarCantorAbsorption (hplanar : PlanarObservationCriterion) :
    BorelEquiv (ProdRel (ShiftRel 2 Cantor) E1) (ShiftRel 2 Cantor) := by
  classical
  constructor
  · apply (borelReducible_product_left E1 ((freeReplacement Cantor).1 2 (by omega))).trans
    have hl := (borelReducible_product_left E1 (zeroPart_hypersmooth hplanar)).trans
      (bench_E1_square_to_E1.trans bench_E1_to_planarShift)
    let g (x : AllFree × (ℕ → Cantor)) : (ZeroPart × (ℕ → Cantor)) ⊕
        (NonzeroPart × (ℕ → Cantor)) :=
      if h : ZeroIntersection x.1.val then Sum.inl (⟨x.1.val, x.1.property, h⟩,x.2)
      else Sum.inr (⟨x.1.val, x.1.property, h⟩,x.2)
    have hg : Measurable g := by
      let S : Set (AllFree × (ℕ → Cantor)) := {x | ZeroIntersection x.1.val}
      let f (x : S) : (ZeroPart × (ℕ → Cantor)) ⊕ (NonzeroPart × (ℕ → Cantor)) :=
        Sum.inl (⟨x.val.1.val, x.val.1.property, x.property⟩, x.val.2)
      let h (x : ↑(Sᶜ)) : (ZeroPart × (ℕ → Cantor)) ⊕ (NonzeroPart × (ℕ → Cantor)) :=
        Sum.inr (⟨x.val.1.val, x.val.1.property, x.property⟩, x.val.2)
      change Measurable (fun x => if hx : x ∈ S then f ⟨x, hx⟩ else h ⟨x, hx⟩)
      apply Measurable.dite (s := S)
      · exact measurable_inl.comp (((measurable_subtype_coe.comp
          (measurable_fst.comp measurable_subtype_coe)).subtype_mk).prodMk
            (measurable_snd.comp measurable_subtype_coe))
      · exact measurable_inr.comp (((measurable_subtype_coe.comp
          (measurable_fst.comp measurable_subtype_coe)).subtype_mk).prodMk
            (measurable_snd.comp measurable_subtype_coe))
      · exact zeroIntersection_measurable.preimage (measurable_subtype_coe.comp measurable_fst)
    have hSplit : BorelReducible (ProdRel (FreeShiftRel 2 Cantor) E1)
        (SumRel (ProdRel onZeroShift E1) (ProdRel onNonzeroShift E1)) := by
      refine ⟨g, hg, fun x y => ?_⟩
      by_cases hx : ZeroIntersection x.1.val <;> by_cases hy : ZeroIntersection y.1.val
      · simp only [g, dif_pos hx, dif_pos hy]
        rfl
      · simpa only [g, dif_pos hx, dif_neg hy, SumRel, iff_false] using
          (fun h : ProdRel (FreeShiftRel 2 Cantor) E1 x y =>
            hy ((zeroIntersection_invariant h.1).mp hx))
      · simpa only [g, dif_neg hx, dif_pos hy, SumRel, iff_false] using
          (fun h : ProdRel (FreeShiftRel 2 Cantor) E1 x y =>
            hx ((zeroIntersection_invariant h.1).mpr hy))
      · simp only [g, dif_neg hx, dif_neg hy]
        rfl
    exact hSplit.trans ((borelReducible_sum_map hl nonzeroPart_absorbs).trans
      (bench_sumShift_to_shift 2))
  · exact borelReducible_to_product_left _ E1 (fun _ _ => false)
      (bench_eventualEq_equivalence.refl _)

end

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPlanarAbsorb

-- BEGIN COMPLETE MODULE Solutions.StagingResidualHeadline
section
                                    
                                           
                                        
                                                                                  
                                                                                
                                                                                             

set_option autoImplicit false

open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

theorem HypersmoothCounterexamples.Comparisons.residualDecompositionAndBounds
    (d : ℕ) (hd : 2 ≤ d) :
    BorelEquiv (ShiftRel (d + 1) Bool) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) ∧
    ¬ BorelReducible (ShiftRel d ℕ) (ResidualRel (d + 1)) ∧
    BorelReducible (ProdRel (ShiftRel d Bool) E1) (ResidualRel (d + 1)) ∧
    BorelStrict (ResidualRel (d + 1)) (ShiftRel (d + 1) Bool) ∧
    BorelReducible (ProdRel (ShiftRel d Cantor) E1) (ShiftRel (d + 1) Bool) ∧
    BorelEquiv (ProdRel (ShiftRel 2 Cantor) E1) (ShiftRel 2 Cantor) := by
  have decomp := residualDisjointSum_proof d hd
  have noReduction := countableNotReducibleToResidual_proof d hd
  have prod := binaryProductToResidual d hd
  have intoSum :
      BorelReducible (ShiftRel d Cantor) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) :=
    ⟨Sum.inl, measurable_inl, fun _ _ => Iff.rfl⟩
  have strict : BorelStrict (ResidualRel (d + 1)) (ShiftRel (d + 1) Bool) :=
    ⟨borelReducible_from_subtype _ _, fun h => noReduction
      ((shiftRel_nat_to_cantor d).trans (intoSum.trans (decomp.2.trans h)))⟩
  exact ⟨decomp, noReduction, prod.1.trans prod.2, strict,
    cantorProductToBinary d (by omega), bench_planarCantorAbsorption hypersmooth_of_planar_observations⟩

end
-- END COMPLETE MODULE Solutions.StagingResidualHeadline

set_option autoImplicit false
set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples in
theorem solution
    (d : ℕ) (hd : 2 ≤ d) :
    BorelEquiv (ShiftRel (d + 1) Bool) (SumRel (ShiftRel d Cantor) (ResidualRel (d + 1))) ∧
    ¬ BorelReducible (ShiftRel d ℕ) (ResidualRel (d + 1)) ∧
    BorelReducible (ProdRel (ShiftRel d Bool) E1) (ResidualRel (d + 1)) ∧
    BorelStrict (ResidualRel (d + 1)) (ShiftRel (d + 1) Bool) ∧
    BorelReducible (ProdRel (ShiftRel d Cantor) E1) (ShiftRel (d + 1) Bool) ∧
    BorelEquiv (ProdRel (ShiftRel 2 Cantor) E1) (ShiftRel 2 Cantor) := by
  first
  | exact @HypersmoothCounterexamples.Comparisons.residualDecompositionAndBounds
  | apply @HypersmoothCounterexamples.Comparisons.residualDecompositionAndBounds <;> assumption

set_option pp.fullNames true in
#print axioms solution

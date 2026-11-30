-- Prove2me | solution 1 for HypersmoothCounterexamples.Comparisons.hypersmooth_of_planar_observations
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-11-27T17:40:01.742412+00:00
-- url     : https://prove2.me/submissions/93a9a5ff-9b9c-47f5-a7fb-ddcebfe9fba0

import Definitions.hex_10.hex_77.Def_Hypersmooth20261125
import Definitions.hex_0c.hex_ae.Def_QuadrantBenchmarks20261127
import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Order.WellFoundedSet
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Ring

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

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsCrop
section
                                   
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def periodDiagonal (d n : ℕ) : Quadrant d := fun _ => n

theorem quadrant_add_sub_of_le {d : ℕ} {a b : Quadrant d} (h : a ≤ b) :
    a + (b - a) = b := by
  funext i
  exact Nat.add_sub_of_le (h i)

theorem periodDiagonal_monotone (d : ℕ) : Monotone (periodDiagonal d) :=
  fun _ _ h _ => h

/-- Equal difference and enough padding convert a witnessing crop into any chosen pair. -/
theorem period_crop_eventually {d : ℕ} {A : Type u} {x : Quadrant d → A} {a b : Quadrant d}
    (h : cropDifference a b ∈ periodGroup x) :
    ∃ n : ℕ, ∀ m ≥ n,
      forward (a + periodDiagonal d m) x = forward (b + periodDiagonal d m) x := by
  obtain ⟨p, q, hpq, hh⟩ := h
  obtain ⟨N, hp⟩ := exists_diagonal_bound p
  refine ⟨N, fun m hm => ?_⟩
  let c := periodDiagonal d m
  have hle : p ≤ a + c := fun i => by
    change p i ≤ a i + m
    have := hp i
    omega
  let v := (a + c) - p
  have hav : p + v = a + c := quadrant_add_sub_of_le hle
  have hab : a + q = p + b := (signedCrop_eq_iff_add a b p q).mp hh.symm
  have hbv : q + v = b + c := by
    apply add_left_cancel (a := p)
    calc
      p + (q + v) = p + v + q := by abel
      _ = a + c + q := by rw [hav]
      _ = (a + q) + c := by abel
      _ = p + (b + c) := by rw [hab, add_assoc]
  rw [← hav, ← hbv, add_comm p v, add_comm q v,
    ← quadrantForward_add, ← quadrantForward_add, hpq]

/-- A nonzero pair representing the lattice congruence. -/
def PeriodPairs {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) : Set (Quadrant d × Quadrant d) :=
  {t | t ≠ 0 ∧ cropDifference t.1 t.2 ∈ P}

theorem finite_minimal_periodPairs {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) :
    {t | Minimal (· ∈ PeriodPairs P) t}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro a ha b hb hab hab'
  exact hab (le_antisymm hab' (hb.2 ha.1 hab'))

theorem crop_of_minimal_periodPairs {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (n : ℕ) (c : Quadrant d := periodDiagonal d n)
    (hmin : ∀ t, Minimal (· ∈ PeriodPairs (periodGroup x)) t →
      forward (t.1 + c) x = forward (t.2 + c) x) :
    ∀ a b : Quadrant d, cropDifference a b ∈ periodGroup x →
      forward (a + c) x = forward (b + c) x := by
  have hPWO : (PeriodPairs (periodGroup x)).IsPWO :=
    Set.isPWO_univ_iff.mpr (inferInstance : WellQuasiOrderedLE (Quadrant d × Quadrant d)) |>.mono
      (Set.subset_univ _)
  letI : WellFoundedLT (Quadrant d × Quadrant d) :=
    WellQuasiOrderedLE.to_wellFoundedLT
  have H (t : Quadrant d × Quadrant d) : cropDifference t.1 t.2 ∈ periodGroup x →
      forward (t.1 + c) x = forward (t.2 + c) x := by
    refine wellFounded_lt.induction (C := fun t : Quadrant d × Quadrant d =>
      cropDifference t.1 t.2 ∈ periodGroup x →
        forward (t.1 + c) x = forward (t.2 + c) x) t ?_
    intro t ih
    ·
      intro ht
      by_cases hzero : t = 0
      · rw [hzero]
        rfl
      obtain ⟨q, hqt, hq⟩ := hPWO.exists_le_minimal ⟨hzero, ht⟩
      let s : Quadrant d × Quadrant d := (t.1 - q.1, t.2 - q.2)
      have eq₁ : q.1 + s.1 = t.1 := quadrant_add_sub_of_le hqt.1
      have eq₂ : q.2 + s.2 = t.2 := quadrant_add_sub_of_le hqt.2
      have hqs : q + s = t := Prod.ext eq₁ eq₂
      have hslt : s < t := by
        apply lt_of_le_of_ne
        · exact ⟨fun i => Nat.sub_le _ _, fun i => Nat.sub_le _ _⟩
        · intro hs
          have hz : q + t = 0 + t := by rw [← hs, hqs, zero_add, hs]
          exact hq.1.1 (add_right_cancel hz)
      have hsum : cropDifference q.1 q.2 + cropDifference s.1 s.2 =
          cropDifference t.1 t.2 := by
        rw [← signedCrop_add, eq₁, eq₂]
      have hsP : cropDifference s.1 s.2 ∈ periodGroup x := by
        have hp := (periodGroup x).sub_mem ht hq.1.2
        rw [← hsum, add_comm, add_sub_cancel_right] at hp
        exact hp
      have hqeq := hmin q hq
      have hseq := ih s hslt hsP
      calc
        forward (t.1 + c) x = forward s.1 (forward (q.1 + c) x) := by
          rw [quadrantForward_add, ← eq₁]
          congr 1
          abel
        _ = forward q.2 (forward (s.1 + c) x) := by
          rw [hqeq, quadrantForward_add, quadrantForward_add]
          congr 1
          abel
        _ = forward (t.2 + c) x := by
          rw [hseq, quadrantForward_add, ← eq₂, add_assoc]
  exact fun a b => H (a, b)

def PeriodCropWorks {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (P : AddSubgroup (Fin d → ℤ)) (n : ℕ) : Prop :=
  ∀ a b : Quadrant d, cropDifference a b ∈ P →
    forward (a + periodDiagonal d n) x = forward (b + periodDiagonal d n) x

theorem exists_periodCropWorks {d : ℕ} {A : Type u} (x : Quadrant d → A) :
    ∃ n, PeriodCropWorks x (periodGroup x) n := by
  classical
  let S := (finite_minimal_periodPairs (periodGroup x)).toFinset
  have hN (q : Quadrant d × Quadrant d) :
      Minimal (· ∈ PeriodPairs (periodGroup x)) q →
        ∃ n, ∀ m ≥ n, forward (q.1 + periodDiagonal d m) x =
          forward (q.2 + periodDiagonal d m) x :=
    fun h => period_crop_eventually h.1.2
  let N (q : Quadrant d × Quadrant d) := if h : Minimal (· ∈ PeriodPairs (periodGroup x)) q
    then (hN q h).choose else 0
  let n := S.sup N
  refine ⟨n, crop_of_minimal_periodPairs x n _ fun q hq => ?_⟩
  have hqS : q ∈ S := (Set.Finite.mem_toFinset _).mpr hq
  have hle : N q ≤ n := Finset.le_sup (f := N) hqS
  simp only [N, dif_pos hq] at hle
  exact (hN q hq).choose_spec _ hle

theorem measurableSet_periodCropWorks {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (P : AddSubgroup (Fin d → ℤ)) (n : ℕ) :
    MeasurableSet {x : Quadrant d → A | PeriodCropWorks x P n} := by
  rw [show {x : Quadrant d → A | PeriodCropWorks x P n} =
      ⋂ a : Quadrant d, ⋂ b : Quadrant d, ⋂ (_ : cropDifference a b ∈ P),
        ⋂ u : Quadrant d, {x | x (u + (a + periodDiagonal d n)) =
          x (u + (b + periodDiagonal d n))} by
    ext x
    simp only [PeriodCropWorks, Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h a b hab u => congrFun (h a b hab) u, fun h a b hab => funext (h a b hab)⟩]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)

theorem periodStratum_exists_periodCropWorks {d : ℕ} {A : Type u}
    (P : AddSubgroup (Fin d → ℤ)) (x : PeriodStratum d A P) :
    ∃ n, PeriodCropWorks x.val P n := by
  have hP := (periodGroup_eq_iff_stratum P x.val).mpr x.property
  obtain ⟨n, hn⟩ := exists_periodCropWorks x.val
  exact ⟨n, fun a b h => hn a b (hP.symm ▸ h)⟩

noncomputable def canonicalPeriodDepth {d : ℕ} {A : Type u} {P : AddSubgroup (Fin d → ℤ)}
    (x : PeriodStratum d A P) : ℕ :=
  letI : ∀ n, Decidable (PeriodCropWorks x.val P n) := Classical.decPred _
  Nat.find (periodStratum_exists_periodCropWorks P x)

theorem canonicalPeriodDepth_spec {d : ℕ} {A : Type u} {P : AddSubgroup (Fin d → ℤ)}
    (x : PeriodStratum d A P) :
    PeriodCropWorks x.val P (canonicalPeriodDepth x) := by
  classical
  exact Nat.find_spec (periodStratum_exists_periodCropWorks P x)

theorem measurable_canonicalPeriodDepth {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (P : AddSubgroup (Fin d → ℤ)) :
    Measurable (canonicalPeriodDepth (P := P) (A := A)) := by
  classical
  exact measurable_find (periodStratum_exists_periodCropWorks P) fun n =>
    (measurableSet_periodCropWorks P n).preimage measurable_subtype_coe

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsCrop

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPeriodDepth
section
                                  
                             

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def OnePeriodWorks {d : ℕ} {A : Type u} (z : Quadrant d → A) (h : Fin d → ℤ) (m : ℕ) : Prop :=
  ∀ a b : Quadrant d, (∀ i, m ≤ a i) → (∀ i, m ≤ b i) → cropDifference a b = h → z a = z b

abbrev OnePeriodArray {d : ℕ} (A : Type u) (h : Fin d → ℤ) :=
  {z : Quadrant d → A // h ∈ periodGroup z}

theorem exists_onePeriodWorks {d : ℕ} {A : Type u} {h : Fin d → ℤ} (z : OnePeriodArray A h) :
    ∃ m, OnePeriodWorks z.val h m := by
  obtain ⟨m, hm⟩ := exists_periodCropWorks z.val
  refine ⟨m, fun a b ha hb hh => ?_⟩
  let p := a - periodDiagonal d m
  let q := b - periodDiagonal d m
  have hpa : p + periodDiagonal d m = a := by
    rw [add_comm]
    exact quadrant_add_sub_of_le ha
  have hqb : q + periodDiagonal d m = b := by
    rw [add_comm]
    exact quadrant_add_sub_of_le hb
  have hpq : cropDifference p q = h := by
    rw [← hh, ← hpa, ← hqb, signedCrop_add, signedCrop_same, add_zero]
  have hz := congrFun (hm p q (hpq.symm ▸ z.property)) 0
  simpa only [forward, zero_add, hpa, hqb] using hz

theorem measurableSet_onePeriodWorks {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (h : Fin d → ℤ) (m : ℕ) :
    MeasurableSet {z : Quadrant d → A | OnePeriodWorks z h m} := by
  rw [show {z : Quadrant d → A | OnePeriodWorks z h m} =
    ⋂ a : Quadrant d, ⋂ b : Quadrant d,
      ⋂ (_ : ∀ i, m ≤ a i), ⋂ (_ : ∀ i, m ≤ b i), ⋂ (_ : cropDifference a b = h),
        {z | z a = z b} by ext z; simp [OnePeriodWorks]]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)

noncomputable def onePeriodDepth {d : ℕ} {A : Type u} {h : Fin d → ℤ} (z : OnePeriodArray A h) : ℕ :=
  letI : ∀ m, Decidable (OnePeriodWorks z.val h m) := Classical.decPred _
  Nat.find (exists_onePeriodWorks z)

theorem onePeriodDepth_spec {d : ℕ} {A : Type u} {h : Fin d → ℤ} (z : OnePeriodArray A h) :
    OnePeriodWorks z.val h (onePeriodDepth z) := by
  classical
  exact Nat.find_spec (exists_onePeriodWorks z)

theorem measurable_onePeriodDepth {d : ℕ} {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    {h : Fin d → ℤ} : Measurable (onePeriodDepth (A := A) (h := h)) := by
  classical
  exact measurable_find exists_onePeriodWorks (fun n =>
    (measurableSet_onePeriodWorks (A := A) h n).preimage measurable_subtype_coe)

theorem bounded_crop_match_sites {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    {a b : Quadrant d} (e : forward a x = forward b y) (p : Quadrant d) (hp : b ≤ p) :
    x ((p - b) + a) = y p := by
  have hpa : p - b + b = p := by rw [add_comm]; exact quadrant_add_sub_of_le hp
  have he := congrFun e (p - b)
  simpa only [forward, hpa] using he

theorem onePeriodWorks_transfer {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    {a b : Quadrant d} {r m : ℕ} {h : Fin d → ℤ}
    (e : forward a x = forward b y) (hBound : ∀ i, b i ≤ r)
    (hWorks : OnePeriodWorks x h m) : OnePeriodWorks y h (m + r) := by
  intro p q hp hq he
  have bp : b ≤ p := fun i => by change b i ≤ p i; exact (hBound i).trans ((Nat.le_add_left r m).trans (hp i))
  have bq : b ≤ q := fun i => by change b i ≤ q i; exact (hBound i).trans ((Nat.le_add_left r m).trans (hq i))
  have hP : ∀ i, m ≤ ((p - b) + a) i := fun i => by
    change m ≤ p i - b i + a i
    have := hp i
    have := hBound i
    omega
  have hQ : ∀ i, m ≤ ((q - b) + a) i := fun i => by
    change m ≤ q i - b i + a i
    have := hq i
    have := hBound i
    omega
  have diff : cropDifference ((p - b) + a) ((q - b) + a) = h := by
    rw [← he]
    funext i
    change ((p i - b i + a i : ℕ) : ℤ) - ((q i - b i + a i : ℕ) : ℤ) =
      (p i : ℤ) - (q i : ℤ)
    have hbp : b i ≤ p i := bp i
    have hbq : b i ≤ q i := bq i
    omega
  rw [← bounded_crop_match_sites e p bp, ← bounded_crop_match_sites e q bq]
  exact hWorks _ _ hP hQ diff

theorem onePeriodDepth_close {d : ℕ} {A : Type u} {h : Fin d → ℤ}
    (x y : OnePeriodArray A h) {a b : Quadrant d} {r : ℕ}
    (hx : ∀ i, a i ≤ r) (hy : ∀ i, b i ≤ r)
    (he : forward a x.val = forward b y.val) :
    onePeriodDepth x ≤ onePeriodDepth y + r ∧ onePeriodDepth y ≤ onePeriodDepth x + r := by
  classical
  exact ⟨Nat.find_min' (exists_onePeriodWorks x)
    (onePeriodWorks_transfer he.symm hx (onePeriodDepth_spec y)),
    Nat.find_min' (exists_onePeriodWorks y) (onePeriodWorks_transfer he hy (onePeriodDepth_spec x))⟩

theorem eq_of_bounded_diff_modEq {a b r : ℕ}
    (ha : a ≤ b + r) (hb : b ≤ a + r) (he : a % (r + 1) = b % (r + 1)) : a = b := by
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp (show a ≡ b [MOD (r + 1)] from he)
  by_cases htz : t = 0
  · simp [htz] at ht
    omega
  · have hnon : 0 < t.natAbs := Int.natAbs_pos.mpr htz
    have h := congrArg Int.natAbs ht
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    have lower : r + 1 ≤ ((b : ℤ) - (a : ℤ)).natAbs := by
      rw [h]
      exact Nat.le_mul_of_pos_right _ hnon
    omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPeriodDepth

-- BEGIN COMPLETE MODULE ComparisonProof.BenchRayColors
section
                                       

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace HypersmoothCounterexamples.Comparisons

universe u

def NonconstantTail {A : Type u} (x : ℕ → A) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ x k ≠ x n

theorem nonconstantTail_shift {A : Type u} (x : ℕ → A) (t : ℕ) :
    NonconstantTail (fun n => x (n+t)) ↔ NonconstantTail x := by
  constructor
  · intro h n
    by_cases he : x (n+t) = x n
    · obtain ⟨k,hk,hne⟩ := h n
      exact ⟨k+t, by omega, fun e => hne (e.trans he.symm)⟩
    · exact ⟨n+t, by omega, he⟩
  · intro h n
    obtain ⟨k,hk,hne⟩ := h (n+t)
    exact ⟨k-t, by omega, by simpa only [Nat.sub_add_cancel (by omega : t ≤ k)] using hne⟩

theorem measurableSet_nonconstantTail {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : ℕ → A | NonconstantTail x} := by
  change MeasurableSet {x : ℕ → A | ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ x k ≠ x n}
  simp only [Set.setOf_forall, Set.setOf_exists]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter ((measurableSet_eq_fun (measurable_pi_apply k) (measurable_pi_apply n)).compl)

abbrev NonconstantTailSeq (A : Type u) := {x : ℕ → A // NonconstantTail x}

/-- The current letter and parity of its remaining run separate exact unilateral shifts. -/
theorem exists_nonconstantTail_palette (A : Type u) [MeasurableSpace A] [MeasurableEq A] :
    ∃ color : NonconstantTailSeq A → A × Fin 2, Measurable color ∧
      ∀ x y : NonconstantTailSeq A, (∀ k, y.val k = x.val (k+1)) → color x ≠ color y := by
  classical
  have hasExit (x : NonconstantTailSeq A) : ∃ k, x.val k ≠ x.val 0 := by
    obtain ⟨k,_,hk⟩ := x.property 0
    exact ⟨k,hk⟩
  let length (x : NonconstantTailSeq A) := Nat.find (hasExit x)
  have hApply (j : ℕ) : Measurable (fun x : NonconstantTailSeq A => x.val j) :=
    (measurable_pi_apply j).comp measurable_subtype_coe
  have lengthMeas : Measurable length :=
    measurable_find hasExit (fun k => (measurableSet_eq_fun (hApply k) (hApply 0)).compl)
  let parity (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨fun x => (x.val 0, parity (length x)),
    ((measurable_pi_apply 0).comp measurable_subtype_coe).prodMk
      ((measurable_of_countable parity).comp lengthMeas), ?_⟩
  intro x y h e
  have hFirst : x.val 0 = y.val 0 := congrArg Prod.fst e
  have h0 : length x ≠ 0 := fun h => by
    have hs : x.val (length x) ≠ x.val 0 := Nat.find_spec (hasExit x)
    rw [h] at hs
    exact hs rfl
  have hu : length y + 1 = length x := by
    have h1 : length x ≤ length y + 1 := Nat.find_min' (hasExit x) (by
      have hs : y.val (length y) ≠ y.val 0 := Nat.find_spec (hasExit y)
      rwa [h (length y), ← hFirst] at hs)
    have h2 : length y ≤ length x - 1 := Nat.find_min' (hasExit y) (by
      have hs : x.val (length x) ≠ x.val 0 := Nat.find_spec (hasExit x)
      rw [h, ← hFirst, show length x - 1 + 1 = length x by omega]
      exact hs)
    omega
  have hp : length x % 2 = length y % 2 := congrArg (fun p => p.2.val) e
  omega

def alongRay {d : ℕ} {A : Type u} (x : Quadrant d → A) (p u : Quadrant d) (n : ℕ) : A :=
  x (u + n • p)

theorem measurable_alongRay {d : ℕ} {A : Type u} [MeasurableSpace A] (p u : Quadrant d) :
    Measurable (fun x : Quadrant d → A => alongRay x p u) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def HasNonconstantRay {d : ℕ} {A : Type u} (x : Quadrant d → A) (p : Quadrant d) : Prop :=
  ∃ u : Quadrant d, NonconstantTail (alongRay x p u)

theorem measurableSet_hasNonconstantRay {d : ℕ} {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (p : Quadrant d) : MeasurableSet {x : Quadrant d → A | HasNonconstantRay x p} := by
  simp only [HasNonconstantRay, Set.setOf_exists]
  exact MeasurableSet.iUnion fun u =>
    measurableSet_nonconstantTail.preimage (measurable_alongRay p u)

theorem alongRay_forward {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (a p u : Quadrant d) (n : ℕ) :
    alongRay (forward a x) p u n = alongRay x p (u+a) n := by
  unfold alongRay forward
  congr 1
  abel

theorem alongRay_step {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (p u : Quadrant d) (n : ℕ) :
    alongRay (forward p x) p u n = alongRay x p u (n+1) := by
  unfold alongRay forward
  rw [succ_nsmul, add_assoc]

theorem hasNonconstantRay_crop {d : ℕ} {A : Type u} (x : Quadrant d → A)
    (p a : Quadrant d) (hp : ∀ i, 0 < p i) :
    HasNonconstantRay (forward a x) p ↔ HasNonconstantRay x p := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u+a, ?_⟩
    simpa only [show alongRay (forward a x) p u = alongRay x p (u+a) from
      funext (alongRay_forward x a p u)] using hu
  · rintro ⟨u,hu⟩
    obtain ⟨N,hN⟩ := exists_diagonal_bound a
    let v := (u + N • p) - a
    have ha : a ≤ u + N • p := fun i => by
      change a i ≤ u i + N * p i
      exact (hN i).trans ((Nat.le_mul_of_pos_right _ (hp i)).trans (Nat.le_add_left _ _))
    have hVa : v+a = u + N • p := by rw [add_comm]; exact quadrant_add_sub_of_le ha
    refine ⟨v, ?_⟩
    have hFun : alongRay (forward a x) p v = fun n => alongRay x p u (n+N) := by
      funext n
      rw [alongRay_forward, hVa]
      unfold alongRay
      rw [add_nsmul]
      congr 1
      abel
    rw [hFun]
    exact (nonconstantTail_shift _ _).mpr hu

abbrev NonconstantRayArray {d : ℕ} (A : Type u) (p : Quadrant d) :=
  {x : Quadrant d → A // HasNonconstantRay x p}

theorem exists_nonconstantRay_palette {d : ℕ} (A : Type u) [MeasurableSpace A] [MeasurableEq A]
    (p : Quadrant d) :
    ∃ color : NonconstantRayArray A p → A × Fin 2, Measurable color ∧
      ∀ x y : NonconstantRayArray A p, y.val = forward p x.val → color x ≠ color y := by
  classical
  obtain ⟨seqColor, hM, hProper⟩ := exists_nonconstantTail_palette A
  obtain ⟨site,hs⟩ := exists_surjective_nat (Quadrant d)
  let good (n : ℕ) (x : NonconstantRayArray A p) := NonconstantTail (alongRay x.val p (site n))
  have all (x : NonconstantRayArray A p) : ∃ n, good n x := by
    obtain ⟨u,hu⟩ := x.property
    obtain ⟨n,rfl⟩ := hs u
    exact ⟨n,hu⟩
  let index (x : NonconstantRayArray A p) := Nat.find (all x)
  let name (x : NonconstantRayArray A p) : NonconstantTailSeq A :=
    ⟨alongRay x.val p (site (index x)), Nat.find_spec (all x)⟩
  have hn : Measurable name := by
    apply Measurable.subtype_mk
    exact Measurable.find
      (f := fun n x => alongRay x.val p (site n)) (p := good)
      (fun n => (measurable_alongRay p (site n)).comp measurable_subtype_coe)
      (fun n => measurableSet_nonconstantTail.preimage
        ((measurable_alongRay p (site n)).comp measurable_subtype_coe)) all
  refine ⟨seqColor ∘ name, hM.comp hn, ?_⟩
  intro x y he
  have hG (n : ℕ) : good n y ↔ good n x := by
    change NonconstantTail (alongRay y.val p (site n)) ↔ NonconstantTail (alongRay x.val p (site n))
    rw [he, show alongRay (forward p x.val) p (site n) =
      (fun k => alongRay x.val p (site n) (k+1)) from funext (alongRay_step x.val p (site n))]
    exact nonconstantTail_shift _ _
  have idx : index x = index y := le_antisymm
    (Nat.find_min' (all x) ((hG _).mp (Nat.find_spec (all y))))
    (Nat.find_min' (all y) ((hG _).mpr (Nat.find_spec (all x))))
  apply hProper
  intro k
  change alongRay y.val p (site (index y)) k = alongRay x.val p (site (index x)) (k+1)
  rw [← idx, he, alongRay_step]

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchRayColors

-- BEGIN COMPLETE MODULE ComparisonProof.SiteAxis
section
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def axisSite {d : ℕ} (i : Fin d) (n : ℕ) : Quadrant d :=
  fun j => if j = i then n else 0

@[simp] theorem axisSite_zero {d : ℕ} (i : Fin d) : axisSite i 0 = 0 := by
  funext j
  simp [axisSite]

theorem axisSite_add {d : ℕ} (i : Fin d) (n m : ℕ) :
    axisSite i n + axisSite i m = axisSite i (n + m) := by
  funext j
  by_cases h : j = i <;> simp [axisSite, h]

theorem axisSite_ne_zero {d : ℕ} (i : Fin d) {n : ℕ} (hn : n ≠ 0) :
    axisSite i n ≠ 0 := by
  intro e
  apply hn
  simpa [axisSite] using congrFun e i

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.SiteAxis

-- BEGIN COMPLETE MODULE ComparisonProof.BenchAxisColors
section
                                     
                               

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def CofinalNonconstantRays {d : ℕ} {A : Type u} (x : Quadrant d → A) (p : Quadrant d) : Prop :=
  ∀ a : Quadrant d, ∃ v : Quadrant d, a ≤ v ∧ NonconstantTail (alongRay x p v)

theorem measurableSet_cofinalNonconstantRays {d : ℕ} {A : Type u}
    [MeasurableSpace A] [MeasurableEq A] (p : Quadrant d) :
    MeasurableSet {x : Quadrant d → A | CofinalNonconstantRays x p} := by
  simp only [CofinalNonconstantRays,Set.setOf_forall,Set.setOf_exists,Set.setOf_and]
  exact MeasurableSet.iInter fun a => MeasurableSet.iUnion fun v =>
    (MeasurableSet.const (a≤v)).inter
      (measurableSet_nonconstantTail.preimage (measurable_alongRay p v))

theorem cofinalNonconstantRays_hasNonconstantRay {d : ℕ} {A : Type u}
    {x : Quadrant d → A} {p : Quadrant d} (h : CofinalNonconstantRays x p) :
    HasNonconstantRay x p := by
  obtain ⟨v,_,hv⟩ := h 0
  exact ⟨v,hv⟩

theorem cofinalNonconstantRays_forward {d : ℕ} {A : Type u}
    (x : Quadrant d → A) (p a : Quadrant d) :
    CofinalNonconstantRays (forward a x) p ↔ CofinalNonconstantRays x p := by
  constructor
  · intro h b
    obtain ⟨v,hv,hv'⟩ := h b
    refine ⟨v+a,fun i => (hv i).trans (Nat.le_add_right _ _),?_⟩
    have he : alongRay (forward a x) p v = alongRay x p (v+a) :=
      funext (alongRay_forward x a p v)
    rwa [← he]
  · intro h b
    obtain ⟨v,hv,hv'⟩ := h (b+a)
    let w : Quadrant d := v-a
    have hW : b≤w := by
      intro i
      have h := hv i
      change b i+a i≤v i at h
      change b i≤v i-a i
      omega
    have hw : w+a=v := by
      funext i
      have h := hv i
      change b i+a i≤v i at h
      change (v i-a i)+a i=v i
      omega
    refine ⟨w,hW,?_⟩
    have he : alongRay (forward a x) p w = alongRay x p v := by
      funext n
      rw [alongRay_forward,hw]
    rwa [he]

theorem cofinalNonconstantRays_shiftRel {d : ℕ} {A : Type u}
    {x y : Quadrant d → A} (p : Quadrant d) (h : ShiftRel d A x y) :
    CofinalNonconstantRays x p ↔ CofinalNonconstantRays y p := by
  obtain ⟨a,b,he⟩ := h
  rw [← cofinalNonconstantRays_forward x p a, ← cofinalNonconstantRays_forward y p b,he]

abbrev CofinalNonconstantRayArray {d : ℕ} (A : Type u) (p : Quadrant d) :=
  {x : Quadrant d → A // CofinalNonconstantRays x p}

theorem exists_cofinalNonconstantRay_palette {d : ℕ} (A : Type u)
    [MeasurableSpace A] [MeasurableEq A] (p : Quadrant d) :
    ∃ color : CofinalNonconstantRayArray A p → A × Fin 2, Measurable color ∧
      ∀ x y : CofinalNonconstantRayArray A p, y.val = forward p x.val → color x ≠ color y := by
  obtain ⟨c,hc,hProper⟩ := exists_nonconstantRay_palette A p
  let includeRay (x : CofinalNonconstantRayArray A p) : NonconstantRayArray A p :=
    ⟨x.val,cofinalNonconstantRays_hasNonconstantRay x.property⟩
  exact ⟨c ∘ includeRay,hc.comp measurable_subtype_coe.subtype_mk,
    fun x y h => hProper (includeRay x) (includeRay y) h⟩

def horizontalRow {A : Type u} (x : Quadrant 2 → A) (j : ℕ) : ℕ → A :=
  fun i => x (axisSite (0:Fin 2) i+axisSite (1:Fin 2) j)

def HasHighNonconstantRows {A : Type u} (x : Quadrant 2 → A) : Prop :=
  ∀ b : ℕ, ∃ j > b, NonconstantTail (horizontalRow x j)

theorem measurable_horizontalRows {A : Type u} [MeasurableSpace A] :
    Measurable (@horizontalRow A) :=
  measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem horizontalRow_forward {A : Type u} (x : Quadrant 2 → A) (a : Quadrant 2)
    (j i : ℕ) : horizontalRow (forward a x) j i =
      horizontalRow x (j+a 1) (i+a 0) := by
  unfold horizontalRow forward
  congr 1
  funext k
  fin_cases k <;> simp [axisSite,add_assoc]

theorem exists_eventuallyConstantRows {A : Type u} {x : Quadrant 2 → A}
    (h : ¬ HasHighNonconstantRows x) :
    ∃ b : ℕ, ∀ j > b, ∃ a : ℕ, ∀ i ≥ a, horizontalRow x j i = horizontalRow x j a := by
  unfold HasHighNonconstantRows NonconstantTail at h
  push Not at h
  exact h

theorem horizontalRay_row {A : Type u} (x : Quadrant 2 → A) (v : Quadrant 2) :
    alongRay x (axisSite (0:Fin 2) 1) v = fun n => horizontalRow x (v 1) (n+v 0) := by
  funext n
  unfold alongRay horizontalRow
  congr 1
  funext i
  fin_cases i <;> simp [axisSite,nsmul_eq_mul,add_comm]

theorem highNonconstantRows_iff_cofinal {A : Type u} (x : Quadrant 2 → A) :
    HasHighNonconstantRows x ↔ CofinalNonconstantRays x (axisSite (0:Fin 2) 1) := by
  constructor
  · intro h a
    obtain ⟨j,hj,hj'⟩ := h (a 1)
    let v := axisSite (0:Fin 2) (a 0)+axisSite (1:Fin 2) j
    refine ⟨v,?_ , ?_⟩
    · intro i
      fin_cases i <;> simp [v,axisSite,hj.le]
    · rw [horizontalRay_row]
      have hjV : v 1 = j := by simp [v,axisSite]
      rw [hjV]
      exact (nonconstantTail_shift _ _).mpr hj'
  · intro h b
    obtain ⟨v,hv,hv'⟩ := h (axisSite (1:Fin 2) (b+1))
    have hb : b < v 1 := by
      have h := hv 1
      simp [axisSite] at h
      omega
    rw [horizontalRay_row] at hv'
    exact ⟨v 1,hb,(nonconstantTail_shift _ _).mp hv'⟩

theorem measurableSet_highNonconstantRows {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : Quadrant 2 → A | HasHighNonconstantRows x} := by
  simpa only [highNonconstantRows_iff_cofinal] using
    measurableSet_cofinalNonconstantRays (A := A) (axisSite (0:Fin 2) 1)

theorem highNonconstantRows_shiftRel {A : Type u} {x y : Quadrant 2 → A} (h : ShiftRel 2 A x y) :
    HasHighNonconstantRows x ↔ HasHighNonconstantRows y := by
  simp only [highNonconstantRows_iff_cofinal]
  exact cofinalNonconstantRays_shiftRel _ h

abbrev HighNonconstantRowArray (A : Type u) := {x : Quadrant 2 → A // HasHighNonconstantRows x}

theorem exists_highNonconstantRows_palette (A : Type u) [MeasurableSpace A] [MeasurableEq A] :
    ∃ color : HighNonconstantRowArray A → A × Fin 2, Measurable color ∧
      ∀ x y : HighNonconstantRowArray A, y.val = forward (axisSite (0:Fin 2) 1) x.val → color x≠color y := by
  obtain ⟨c,hc,hProper⟩ := exists_cofinalNonconstantRay_palette A (axisSite (0:Fin 2) 1)
  let includeRay (x : HighNonconstantRowArray A) : CofinalNonconstantRayArray A (axisSite (0:Fin 2) 1) :=
    ⟨x.val,(highNonconstantRows_iff_cofinal x.val).mp x.property⟩
  exact ⟨c ∘ includeRay,hc.comp measurable_subtype_coe.subtype_mk,
    fun x y h => hProper (includeRay x) (includeRay y) h⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchAxisColors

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

-- BEGIN COMPLETE MODULE ComparisonProof.BenchRowWalkIntersection
section
                           

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- If each increasing walk takes the first row with a last change further
right, two walks in the same quadrant must land on a common row. -/
theorem rowWalk_crossing {a b c d : ℕ → ℕ}
    (ha : StrictMono a) (hb : StrictMono b) (hc : StrictMono c) (hd : StrictMono d)
    (jump₁ : ∀ m n, b m < d n → a m < c n → b (m+1) ≤ d n)
    (jump₂ : ∀ n m, d n < b m → c n < a m → d (n+1) ≤ b m) :
    ∃ m n, b m = d n := by
  have cross {e : ℕ → ℕ} (he : StrictMono e) {r : ℕ} (h : e 0 < r) :
      ∃ k, e k < r ∧ r ≤ e (k+1) := by
    have ex : ∃ n, r ≤ e n := ⟨r, he.id_le r⟩
    let n := Nat.find ex
    have hn : 0 < n := by
      by_contra! hz
      have found : r ≤ e n := Nat.find_spec ex
      rw [Nat.eq_zero_of_le_zero hz] at found
      exact (not_le_of_gt h) found
    have hn' : n-1+1 = n := by omega
    refine ⟨n-1, ?_, by rw [hn']; exact Nat.find_spec ex⟩
    exact lt_of_not_ge (Nat.find_min ex (by omega))
  have ordered {a b c d : ℕ → ℕ}
      (_ha : StrictMono a) (hb : StrictMono b) (hc : StrictMono c) (hd : StrictMono d)
      (jump₁ : ∀ m n, b m < d n → a m < c n → b (m+1) ≤ d n)
      (jump₂ : ∀ n m, d n < b m → c n < a m → d (n+1) ≤ b m)
      (hStart : d 0 ≤ b 0) : ∃ m n, b m = d n := by
    rcases lt_or_eq_of_le hStart with hStart | hStart
    · obtain ⟨n, hleft, hright⟩ := cross hd hStart
      rcases lt_or_eq_of_le hright with hright | heq
      · obtain ⟨m, hlow, hhigh⟩ := cross hb hright
        have h₁ : d n < b m := hleft.trans_le (hb.monotone (Nat.zero_le _))
        have h₂ : b m < d (n+1) := hlow
        have hx : a m ≤ c n := le_of_not_gt
          (fun h => (not_le_of_gt h₂) (jump₂ n m h₁ h))
        have h := jump₁ m (n+1) h₂ (hx.trans_lt (hc (Nat.lt_succ_self n)))
        exact ⟨m+1,n+1,le_antisymm h hhigh⟩
      · exact ⟨0,n+1,heq⟩
    · exact ⟨0,0,hStart.symm⟩
  rcases le_total (d 0) (b 0) with h | h
  · exact ordered ha hb hc hd jump₁ jump₂ h
  · obtain ⟨n,m,hmn⟩ := ordered hc hd ha hb jump₂ jump₁ h
    exact ⟨m,n,hmn.symm⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchRowWalkIntersection

-- BEGIN COMPLETE MODULE ComparisonProof.BenchRowEnds
section
                                        
                                               

set_option autoImplicit false
open Set

namespace HypersmoothCounterexamples.Comparisons

def StableRowFrom {A : Type*} (r : ℕ → A) (a : ℕ) : Prop :=
  ∀ i, a ≤ i → r i = r (i+1)

theorem stableRowFrom_mono {A : Type*} {r : ℕ → A} {a b : ℕ}
    (hab : a ≤ b) (ha : StableRowFrom r a) : StableRowFrom r b :=
  fun _ hi => ha _ (hab.trans hi)

theorem stableRowFrom_iff_same {A : Type*} {r : ℕ → A} {a : ℕ} :
    StableRowFrom r a ↔ ∀ i ≥ a, r i = r a := by
  constructor
  · intro h i hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    induction j with
    | zero => simp
    | succ j ih =>
      exact (h (a+j) (Nat.le_add_right _ _)).symm.trans (ih (Nat.le_add_right _ _))
  · intro h i hi
    exact (h i hi).trans (h (i+1) (hi.trans (Nat.le_succ _))).symm

theorem stableRowFrom_shift {A : Type*} (r : ℕ → A) (a s : ℕ) :
    StableRowFrom (fun i => r (i+s)) a ↔ StableRowFrom r (a+s) := by
  constructor
  · intro h i hi
    have hs : s ≤ i := (Nat.le_add_left _ _).trans hi
    have ht : a ≤ i-s := by omega
    simpa only [Nat.sub_add_cancel hs, Nat.add_right_comm] using h (i-s) ht
  · intro h i hi
    simpa only [Nat.add_right_comm] using h (i+s) (Nat.add_le_add_right hi s)

theorem measurableSet_stableRowFrom {A : Type*} [MeasurableSpace A] [MeasurableEq A] (a : ℕ) :
    MeasurableSet {r : ℕ → A | StableRowFrom r a} := by
  change MeasurableSet {r : ℕ → A | ∀ i, a ≤ i → r i = r (i+1)}
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply (i+1))

def RowEndsUnbounded {A : Type*} (x : ℕ → ℕ → A) : Prop :=
  ∀ a b : ℕ, ∃ j > b, ¬ StableRowFrom (x j) a

theorem measurableSet_rowEndsUnbounded {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : ℕ → ℕ → A | RowEndsUnbounded x} := by
  change MeasurableSet {x : ℕ → ℕ → A | ∀ a b : ℕ, ∃ j > b, ¬ StableRowFrom (x j) a}
  simp only [Set.setOf_forall, Set.setOf_exists, Set.setOf_and]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun j =>
    (MeasurableSet.const _).inter ((measurableSet_stableRowFrom a).compl.preimage (measurable_pi_apply j))

theorem rowEndsUnbounded_shift {A : Type*} (x : ℕ → ℕ → A) (p : ℕ × ℕ) :
    RowEndsUnbounded (fun j i => x (j+p.2) (i+p.1)) ↔ RowEndsUnbounded x := by
  constructor
  · intro h a b
    obtain ⟨j,hj,hn⟩ := h a b
    refine ⟨j+p.2, by omega, fun hs => hn ?_⟩
    exact (stableRowFrom_shift _ _ _).mpr (stableRowFrom_mono (Nat.le_add_right _ _) hs)
  · intro h a b
    obtain ⟨j,hj,hn⟩ := h (a+p.1) (b+p.2)
    refine ⟨j-p.2, by omega, fun hs => hn ?_⟩
    simpa only [Nat.sub_add_cancel (by omega : p.2 ≤ j)] using (stableRowFrom_shift _ _ _).mp hs

theorem rowEndWitness_shift {A : Type*} {r : ℕ → A} {a s : ℕ}
    (hSa : s < a) (hs : StableRowFrom r a) (hbefore : r (a-1) ≠ r a) :
    StableRowFrom (fun i => r (i+s)) (a-s) ∧
      r (a-s-1+s) ≠ r (a-s+s) := by
  refine ⟨(stableRowFrom_shift _ _ _).mpr ?_, ?_⟩
  · rwa [Nat.sub_add_cancel hSa.le]
  · simpa only [show a-s-1+s = a-1 by omega, Nat.sub_add_cancel hSa.le] using hbefore

theorem rowEndWitness_unique {A : Type*} {r : ℕ → A} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hSa : StableRowFrom r a) (hSb : StableRowFrom r b)
    (hna : r (a-1) ≠ r a) (hnb : r (b-1) ≠ r b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have ht := hSa (b-1) (by omega)
    rw [Nat.sub_add_cancel hb] at ht
    exact (hnb ht).elim
  · exact h
  · have ht := hSb (a-1) (by omega)
    rw [Nat.sub_add_cancel ha] at ht
    exact (hna ht).elim

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchRowEnds

-- BEGIN COMPLETE MODULE ComparisonProof.BenchRowWalk
section
                                   

set_option autoImplicit false
open Set
open scoped Classical

namespace HypersmoothCounterexamples.Comparisons

def RowsAdmitWalk {A : Type*} (x : ℕ → ℕ → A) : Prop :=
  (∀ j, ∃ a, StableRowFrom (x j) a) ∧ RowEndsUnbounded x

abbrev RowWalkInput (A : Type*) := {x : ℕ → ℕ → A // RowsAdmitWalk x}

theorem measurableSet_rowsAdmitWalk {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : ℕ → ℕ → A | RowsAdmitWalk x} := by
  apply MeasurableSet.inter _ measurableSet_rowEndsUnbounded
  change MeasurableSet {x : ℕ → ℕ → A | ∀ j : ℕ, ∃ a, StableRowFrom (x j) a}
  simp only [Set.setOf_forall, Set.setOf_exists]
  exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun a =>
    (measurableSet_stableRowFrom a).preimage (measurable_pi_apply j)

noncomputable def rowEnd {A : Type*} (x : RowWalkInput A) (j : ℕ) : ℕ :=
  Nat.find (x.property.1 j)

theorem rowEnd_measurable {A : Type*} [MeasurableSpace A] [MeasurableEq A] (j : ℕ) :
    Measurable (fun x : RowWalkInput A => rowEnd x j) :=
  measurable_find (fun (x : RowWalkInput A) => x.property.1 j) fun a =>
    (measurableSet_stableRowFrom a).preimage ((measurable_pi_apply j).comp measurable_subtype_coe)

theorem rowEnd_stable {A : Type*} (x : RowWalkInput A) (j : ℕ) :
    StableRowFrom (x.val j) (rowEnd x j) :=
  Nat.find_spec (x.property.1 j)

theorem rowEnd_change {A : Type*} (x : RowWalkInput A) (j : ℕ) (hj : 0 < rowEnd x j) :
    x.val j (rowEnd x j - 1) ≠ x.val j (rowEnd x j) := by
  intro he
  have hstable : StableRowFrom (x.val j) (rowEnd x j - 1) := by
    intro i hi
    by_cases h : rowEnd x j ≤ i
    · exact rowEnd_stable x j i h
    · have e : i = rowEnd x j - 1 := by omega
      rw [e, Nat.sub_add_cancel hj]
      exact he
  have hle := Nat.find_min' (x.property.1 j) hstable
  change rowEnd x j ≤ rowEnd x j - 1 at hle
  omega

private theorem rowWalk_move_exists {A : Type*} (x : RowWalkInput A) (v : ℕ × ℕ) :
    ∃ j, v.2 < j ∧ v.1 < rowEnd x j := by
  obtain ⟨j,hj,hBad⟩ := x.property.2 v.1 v.2
  exact ⟨j,hj,lt_of_not_ge fun h => hBad (stableRowFrom_mono h (rowEnd_stable x j))⟩

private noncomputable def rowWalk_move {A : Type*} (x : RowWalkInput A) (v : ℕ × ℕ) : ℕ × ℕ :=
  let j := Nat.find (rowWalk_move_exists x v)
  (rowEnd x j, j)

private theorem rowWalk_move_measurable {A : Type*} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (fun p : RowWalkInput A × (ℕ × ℕ) => rowWalk_move p.1 p.2) := by
  let P (p : RowWalkInput A × (ℕ × ℕ)) (j : ℕ) := p.2.2 < j ∧ p.2.1 < rowEnd p.1 j
  have hm (j : ℕ) : MeasurableSet {p | P p j} := by
    apply MeasurableSet.inter
    · exact measurableSet_lt measurable_snd.snd measurable_const
    · exact measurableSet_lt measurable_snd.fst ((rowEnd_measurable j).comp measurable_fst)
  have he (p : RowWalkInput A × (ℕ × ℕ)) : ∃ j, P p j := rowWalk_move_exists p.1 p.2
  have hg (k : ℕ) : Measurable (fun p : RowWalkInput A × (ℕ × ℕ) => rowEnd p.1 k) :=
    (rowEnd_measurable k).comp measurable_fst
  have hF := Measurable.find (f := fun k p => rowEnd p.1 k) (p := fun k p => P p k) hg hm he
  exact hF.prodMk (measurable_find he hm)

noncomputable def rowWalk {A : Type*} (x : RowWalkInput A) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 => rowWalk_move x (rowWalk x n)

theorem rowWalk_measurable {A : Type*} [MeasurableSpace A] [MeasurableEq A] (n : ℕ) :
    Measurable (fun x : RowWalkInput A => rowWalk x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact rowWalk_move_measurable.comp (measurable_id.prodMk ih)

theorem rowWalk_strict {A : Type*} (x : RowWalkInput A) :
    StrictMono (fun n => (rowWalk x n).1) ∧ StrictMono (fun n => (rowWalk x n).2) := by
  constructor <;> apply strictMono_nat_of_lt_succ
  · exact fun n => (Nat.find_spec (rowWalk_move_exists x (rowWalk x n))).2
  · exact fun n => (Nat.find_spec (rowWalk_move_exists x (rowWalk x n))).1

theorem rowWalk_fst_eq {A : Type*} (x : RowWalkInput A) (n : ℕ) (hn : 0 < n) :
    (rowWalk x n).1 = rowEnd x (rowWalk x n).2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

theorem rowWalk_next_le {A : Type*} (x : RowWalkInput A) (n j : ℕ)
    (hj : (rowWalk x n).2 < j) (h : (rowWalk x n).1 < rowEnd x j) :
    (rowWalk x (n+1)).2 ≤ j :=
  Nat.find_min' (rowWalk_move_exists x (rowWalk x n)) ⟨hj,h⟩

/-- Last changes strictly inside a common tail occur at the same coordinates in both charts. -/
theorem rowEnd_match {A : Type*} (x y : RowWalkInput A) (p q : ℕ × ℕ) (b : ℕ)
    (he : ∀ j i, x.val (j+p.2) (i+p.1) = y.val (j+q.2) (i+q.1))
    (hx : p.1 < rowEnd x (b+p.2)) :
    rowEnd y (b+q.2) = rowEnd x (b+p.2) - p.1 + q.1 := by
  let a := rowEnd x (b+p.2)
  obtain ⟨hs, hd⟩ := rowEndWitness_shift hx (rowEnd_stable x (b+p.2))
    (rowEnd_change x _ (Nat.zero_lt_of_lt hx))
  have hEq : (fun i => x.val (b+p.2) (i+p.1)) = (fun i => y.val (b+q.2) (i+q.1)) :=
    funext (he b)
  have hStable : StableRowFrom (y.val (b+q.2)) (a-p.1+q.1) :=
    (stableRowFrom_shift _ _ _).mp (hEq ▸ hs)
  have hBefore : y.val (b+q.2) (a-p.1+q.1-1) ≠ y.val (b+q.2) (a-p.1+q.1) := by
    change x.val (b+p.2) (a-p.1-1+p.1) ≠ x.val (b+p.2) (a-p.1+p.1) at hd
    have ha : a-p.1+q.1-1 = a-p.1-1+q.1 := by dsimp [a] at *; omega
    rw [ha, ← he b (a-p.1-1), ← he b (a-p.1)]
    exact hd
  have hp : 0 < a-p.1+q.1 := by dsimp [a] at *; omega
  have hY : 0 < rowEnd y (b+q.2) := by
    by_contra! hz
    apply hBefore
    have hr := rowEnd_stable y (b+q.2) (a-p.1+q.1-1) (by omega)
    rwa [Nat.sub_add_cancel hp] at hr
  exact rowEndWitness_unique hY hp (rowEnd_stable y _) hStable (rowEnd_change y _ hY) hBefore

theorem rowEnd_of_crop {A : Type*} (x y : RowWalkInput A) (p : ℕ × ℕ)
    (he : ∀ j i, y.val j i = x.val (j+p.2) (i+p.1)) (b : ℕ) :
    rowEnd y b = rowEnd x (b+p.2) - p.1 := by
  let a := rowEnd x (b+p.2)
  have e : y.val b = (fun i => x.val (b+p.2) (i+p.1)) := funext (he b)
  have h1 : StableRowFrom (y.val b) (a-p.1) := by
    rw [e, stableRowFrom_shift]
    exact stableRowFrom_mono (by omega : a ≤ a-p.1+p.1) (rowEnd_stable x _)
  have h2 : StableRowFrom (x.val (b+p.2)) (rowEnd y b+p.1) := by
    rw [← stableRowFrom_shift, ← e]
    exact rowEnd_stable y b
  have hY : rowEnd y b ≤ a-p.1 := Nat.find_min' (y.property.1 b) h1
  have hX : a ≤ rowEnd y b+p.1 := Nat.find_min' (x.property.1 _) h2
  omega

theorem rowWalk_move_of_crop {A : Type*} (x y : RowWalkInput A) (p v : ℕ × ℕ)
    (he : ∀ j i, y.val j i = x.val (j+p.2) (i+p.1)) :
    rowWalk_move x (v+p) = rowWalk_move y v + p := by
  let jx := Nat.find (rowWalk_move_exists x (v+p))
  let jy := Nat.find (rowWalk_move_exists y v)
  have hX : v.2+p.2 < jx ∧ v.1+p.1 < rowEnd x jx :=
    Nat.find_spec (rowWalk_move_exists x (v+p))
  have hY : v.2 < jy ∧ v.1 < rowEnd y jy := Nat.find_spec (rowWalk_move_exists y v)
  have h1 : jx ≤ jy+p.2 := Nat.find_min' (rowWalk_move_exists x (v+p)) (by
    change v.2+p.2 < jy+p.2 ∧ v.1+p.1 < rowEnd x (jy+p.2)
    have heq := rowEnd_of_crop x y p he jy
    omega)
  have h2 : jy ≤ jx-p.2 := Nat.find_min' (rowWalk_move_exists y v) (by
    have heq := rowEnd_of_crop x y p he (jx-p.2)
    rw [Nat.sub_add_cancel (by omega : p.2 ≤ jx)] at heq
    omega)
  have hj : jx = jy+p.2 := by omega
  apply Prod.ext
  · change rowEnd x jx = rowEnd y jy+p.1
    have heq := rowEnd_of_crop x y p he jy
    rw [← hj] at heq
    omega
  · exact hj

theorem rowWalk_next_crop {A : Type*} (x y : RowWalkInput A) (n : ℕ)
    (he : ∀ j i, y.val j i = x.val (j+(rowWalk x n).2) (i+(rowWalk x n).1)) :
    rowWalk x (n+1) = rowWalk y 1 + rowWalk x n := by
  have h := rowWalk_move_of_crop x y (rowWalk x n) 0 he
  rw [zero_add] at h
  exact h

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchRowWalk

-- BEGIN COMPLETE MODULE ComparisonProof.BenchRowWalkAligned
section
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private def walkDepth (p : ℕ × ℕ) : ℕ := max p.1 p.2 + 1

private theorem walkDepth_fst {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :
    p.1 < (rowWalk x (m+walkDepth p)).1 := by
  have hp : p.1 < walkDepth p := Nat.lt_succ_of_le (le_max_left _ _)
  exact hp.trans_le ((Nat.le_add_left _ m).trans ((rowWalk_strict x).1.id_le (m+walkDepth p)))

private theorem walkDepth_snd {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :
    p.2 < (rowWalk x (m+walkDepth p)).2 := by
  have hp : p.2 < walkDepth p := Nat.lt_succ_of_le (le_max_right _ _)
  exact hp.trans_le ((Nat.le_add_left _ m).trans ((rowWalk_strict x).2.id_le (m+walkDepth p)))

private noncomputable def walkX {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :=
  (rowWalk x (m+walkDepth p)).1-p.1

private noncomputable def walkY {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :=
  (rowWalk x (m+walkDepth p)).2-p.2

private theorem walkX_strict {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) :
    StrictMono (walkX x p) := by
  intro i j hij
  have h := (rowWalk_strict x).1 (Nat.add_lt_add_right hij (walkDepth p))
  have hi := walkDepth_fst x p i
  change _ - p.1 < _ - p.1
  dsimp at h
  exact Nat.sub_lt_sub_right hi.le h

private theorem walkY_strict {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) :
    StrictMono (walkY x p) := by
  intro i j hij
  have h := (rowWalk_strict x).2 (Nat.add_lt_add_right hij (walkDepth p))
  have hi := walkDepth_snd x p i
  change _ - p.2 < _ - p.2
  dsimp at h
  exact Nat.sub_lt_sub_right hi.le h

private theorem walkX_shift {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :
    walkX x p m + p.1 = (rowWalk x (m+walkDepth p)).1 :=
  Nat.sub_add_cancel (walkDepth_fst x p m).le

private theorem walkY_shift {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :
    walkY x p m + p.2 = (rowWalk x (m+walkDepth p)).2 :=
  Nat.sub_add_cancel (walkDepth_snd x p m).le

private theorem walkRowEnd {A : Type*} (x : RowWalkInput A) (p : ℕ × ℕ) (m : ℕ) :
    rowEnd x (walkY x p m+p.2) = walkX x p m+p.1 := by
  rw [walkY_shift, walkX_shift, rowWalk_fst_eq x _ (by simp [walkDepth])]

private theorem walk_end_of_other {A : Type*} (x y : RowWalkInput A) (p q : ℕ × ℕ) (n : ℕ)
    (he : ∀ j i, x.val (j+p.2) (i+p.1) = y.val (j+q.2) (i+q.1)) :
    rowEnd x (walkY y q n + p.2) = walkX y q n+p.1 := by
  have hb : q.1 < rowEnd y (walkY y q n + q.2) := by
    rw [walkRowEnd, walkX_shift]
    exact walkDepth_fst y q n
  rw [rowEnd_match y x q p _ (fun j i => (he j i).symm) hb, walkRowEnd, walkX_shift]
  rfl

private theorem walk_no_jump {A : Type*} (x y : RowWalkInput A) (p q : ℕ × ℕ)
    (he : ∀ j i, x.val (j+p.2) (i+p.1) = y.val (j+q.2) (i+q.1))
    (m n : ℕ) (hy : walkY x p m < walkY y q n) (hx : walkX x p m < walkX y q n) :
    walkY x p (m+1) ≤ walkY y q n := by
  have hY : (rowWalk x (m+walkDepth p)).2 < walkY y q n+p.2 := by
    rw [← walkY_shift]
    exact Nat.add_lt_add_right hy _
  have hX : (rowWalk x (m+walkDepth p)).1 < rowEnd x (walkY y q n+p.2) := by
    rw [walk_end_of_other x y p q n he, ← walkX_shift]
    exact Nat.add_lt_add_right hx _
  have hh := rowWalk_next_le x (m+walkDepth p) (walkY y q n+p.2) hY hX
  change (rowWalk x (m+1+walkDepth p)).2-p.2 ≤ walkY y q n
  rw [show m+1+walkDepth p = m+walkDepth p+1 by omega]
  omega

/-- Two row walks eventually meet at exactly the same point of their common chart. -/
theorem rowWalk_aligned {A : Type*} (x y : RowWalkInput A) (p q : ℕ × ℕ)
    (he : ∀ j i, x.val (j+p.2) (i+p.1) = y.val (j+q.2) (i+q.1)) :
    ∃ (m n : ℕ) (t : ℕ × ℕ), rowWalk x m = t+p ∧ rowWalk y n = t+q := by
  obtain ⟨m,n,hy⟩ := rowWalk_crossing (walkX_strict x p) (walkY_strict x p)
    (walkX_strict y q) (walkY_strict y q) (walk_no_jump x y p q he)
    (walk_no_jump y x q p (fun j i => (he j i).symm))
  have hx : walkX x p m = walkX y q n := by
    have h := walk_end_of_other x y p q n he
    rw [← hy, walkRowEnd] at h
    exact Nat.add_right_cancel h
  refine ⟨m+walkDepth p,n+walkDepth q, (walkX y q n,walkY y q n), ?_, ?_⟩
  · apply Prod.ext
    · exact (walkX_shift x p m).symm.trans (congrArg (· + p.1) hx)
    · exact (walkY_shift x p m).symm.trans (congrArg (· + p.2) hy)
  · exact Prod.ext (walkX_shift y q n).symm (walkY_shift y q n).symm

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchRowWalkAligned

-- BEGIN COMPLETE MODULE ComparisonProof.BenchOneMap
section
                                       

set_option autoImplicit false

open Function Set

namespace HypersmoothCounterexamples.Comparisons

/-- Two points in the relation of a single selfmap have a common iterate. -/
def IteratedFuture {X : Type*} (f : X → X) (x y : X) : Prop :=
  ∃ a b : ℕ, f^[a] x = f^[b] y

private theorem iteratedFuture_equivalence {X : Type*} (f : X → X) :
    Equivalence (IteratedFuture f) := by
  refine ⟨fun x => ⟨0, 0, rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a, b, h⟩
    exact ⟨b, a, h.symm⟩
  · rintro x y z ⟨a, b, h⟩ ⟨c, d, h'⟩
    refine ⟨c + a, b + d, ?_⟩
    rw [iterate_add_apply, h, ← iterate_add_apply, add_comm c b,
      iterate_add_apply, h', ← iterate_add_apply]

private def Often {X : Type*} (f : X → X) (P : X → X → Prop) (x : X) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ P x (f^[k] x)

private theorem measurableSet_often {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : Measurable f) {P : X → X → Prop}
    (hP : MeasurableSet {p : X × X | P p.1 p.2}) :
    MeasurableSet {x | Often f P x} := by
  have heq : {x | Often f P x} =
      ⋂ n : ℕ, ⋃ k : ℕ, ⋃ _ : n ≤ k, (fun x => (x, f^[k] x)) ⁻¹' {p | P p.1 p.2} := by
    ext x
    simp [Often]
  rw [heq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => hP.preimage (measurable_id.prodMk (hf.iterate k))

private theorem often_transfer {X : Type*} {f : X → X} {x y : X}
    (hxy : IteratedFuture f x y) {P Q : X → Prop} (hPQ : ∀ z, P z ↔ Q z)
    (h : Often f (fun _ => P) x) : Often f (fun _ => Q) y := by
  obtain ⟨a, b, hab⟩ := hxy
  intro n
  obtain ⟨k, hk, hPk⟩ := h (n + a)
  have ha : a ≤ k := by omega
  refine ⟨(k - a) + b, by omega, (hPQ _).mp ?_⟩
  rw [iterate_add_apply, ← hab, ← iterate_add_apply, Nat.sub_add_cancel ha]
  exact hPk

private def initialBits {X : Type*} (c : X → Cantor) (n : ℕ) (x : X) : Fin n → Bool :=
  fun i => c x i.val

private theorem measurable_prefix {X : Type*} [MeasurableSpace X] {c : X → Cantor}
    (hc : Measurable c) (n : ℕ) : Measurable (initialBits c n) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp hc

/-- At each depth, take the lexicographically first prefix appearing
arbitrarily late along the orbit. -/
private noncomputable def clusterPrefix {X : Type*} (f : X → X) (c : X → Cantor) :
    (n : ℕ) → X → Fin n → Bool
  | 0 => fun _ i => Fin.elim0 i
  | n + 1 => fun x =>
    have := Classical.propDecidable (Often f (fun x z =>
      initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x)
    Fin.snoc (clusterPrefix f c n x)
      (if Often f (fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x
        then false else true)

private theorem prefix_succ {X : Type*} (c : X → Cantor) (n : ℕ) (z : X) :
    initialBits c (n + 1) z = Fin.snoc (initialBits c n z) (c z n) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [initialBits]
  · simp [initialBits]

private theorem clusterPrefix_often {X : Type*} (f : X → X) (c : X → Cantor)
    (n : ℕ) (x : X) : Often f (fun x z => initialBits c n z = clusterPrefix f c n x) x := by
  classical
  induction n with
  | zero =>
    exact fun k => ⟨k, le_rfl, Subsingleton.elim _ _⟩
  | succ n ih =>
    let P : X → X → Prop := fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false
    by_cases hP : Often f P x
    · intro k
      obtain ⟨m, hkm, hp, hbit⟩ := hP k
      refine ⟨m, hkm, ?_⟩
      change initialBits c (n + 1) (f^[m] x) = clusterPrefix f c (n + 1) x
      have ht : Often f (fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x :=
        hP
      simp only [prefix_succ, hp, hbit, clusterPrefix, if_pos ht]
    · have hNo : ∃ b : ℕ, ∀ k : ℕ, b ≤ k →
          ¬ (initialBits c n (f^[k] x) = clusterPrefix f c n x ∧ c (f^[k] x) n = false) := by
        simpa only [Often, P, not_forall, not_exists, not_and] using hP
      obtain ⟨b, hb⟩ := hNo
      intro k
      obtain ⟨m, hm, hpm⟩ := ih (max k b)
      have hbit : c (f^[m] x) n = true := by
        cases ht : c (f^[m] x) n with
        | true => rfl
        | false => exact (hb m ((le_max_right k b).trans hm) ⟨hpm, ht⟩).elim
      refine ⟨m, (le_max_left k b).trans hm, ?_⟩
      change initialBits c (n + 1) (f^[m] x) = clusterPrefix f c (n + 1) x
      have ht : ¬ Often f (fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false) x :=
        hP
      simp only [prefix_succ, hpm, hbit, clusterPrefix, if_neg ht]

private theorem clusterPrefix_invariant {X : Type*} {f : X → X} (c : X → Cantor)
    {x y : X} (hxy : IteratedFuture f x y) (n : ℕ) :
    clusterPrefix f c n x = clusterPrefix f c n y := by
  classical
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let P : X → Prop := fun z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false
    let Q : X → Prop := fun z => initialBits c n z = clusterPrefix f c n y ∧ c z n = false
    have heq : Often f (fun _ => P) x ↔ Often f (fun _ => Q) y :=
      ⟨often_transfer hxy (fun z => by simp [P, Q, ih]),
        often_transfer ((iteratedFuture_equivalence f).symm hxy)
          (fun z => by simp [P, Q, ih])⟩
    have hbit : (if Often f (fun _ => P) x then false else true) =
        (if Often f (fun _ => Q) y then false else true) := by rw [heq]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [clusterPrefix, Fin.snoc_last] using hbit
    · simpa only [clusterPrefix, Fin.snoc_castSucc] using congrFun ih j

private theorem measurable_clusterPrefix {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) (n : ℕ) :
    Measurable (clusterPrefix f c n) := by
  classical
  induction n with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ n ih =>
    let P : X → X → Prop := fun x z => initialBits c n z = clusterPrefix f c n x ∧ c z n = false
    have hP : MeasurableSet {p : X × X | P p.1 p.2} :=
      (measurableSet_eq_fun ((measurable_prefix hc n).comp measurable_snd)
        (ih.comp measurable_fst)).inter
        (((measurable_pi_apply n).comp (hc.comp measurable_snd)) (measurableSet_singleton false))
    have hbit : Measurable (fun x => if Often f P x then false else true) :=
      Measurable.ite (measurableSet_often hf hP) measurable_const measurable_const
    apply measurable_pi_lambda
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [clusterPrefix, P] using hbit
    · simpa [clusterPrefix] using (measurable_pi_apply i).comp ih

private noncomputable def clusterName {X : Type*} (f : X → X) (c : X → Cantor) (x : X) :
    Cantor := fun n => clusterPrefix f c (n + 1) x (Fin.last n)

private theorem clusterPrefix_name {X : Type*} (f : X → X) (c : X → Cantor)
    (x : X) (n : ℕ) (i : Fin n) : clusterPrefix f c n x i = clusterName f c x i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases rfl (fun j => ?_) i
    simpa only [clusterPrefix, Fin.snoc_castSucc, Fin.val_castSucc] using ih j

private theorem clusterName_invariant {X : Type*} {f : X → X} (c : X → Cantor)
    {x y : X} (hxy : IteratedFuture f x y) :
    clusterName f c x = clusterName f c y :=
  funext fun n => congrFun (clusterPrefix_invariant c hxy (n + 1)) _

private theorem measurable_clusterName {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) :
    Measurable (clusterName f c) :=
  measurable_pi_lambda _ fun n => (measurable_pi_apply (Fin.last n)).comp
    (measurable_clusterPrefix hf hc (n + 1))

private def PeriodicOrbit {X : Type*} (f : X → X) (x : X) : Prop :=
  ∃ a b : ℕ, a < b ∧ f^[a] x = f^[b] x

private theorem periodicOrbit_transfer {X : Type*} {f : X → X} {x y : X}
    (hxy : IteratedFuture f x y) (hp : PeriodicOrbit f x) : PeriodicOrbit f y := by
  obtain ⟨a, b, hab⟩ := hxy
  obtain ⟨r, s, hrs, hT⟩ := hp
  have hpad : f^[r + a] x = f^[s + a] x := by
    rw [add_comm r a, add_comm s a, iterate_add_apply, iterate_add_apply, hT]
  refine ⟨r + b, s + b, by omega, ?_⟩
  rwa [iterate_add_apply, iterate_add_apply, ← hab, ← iterate_add_apply, ← iterate_add_apply]

private theorem measurableSet_periodicOrbit {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {f : X → X} (hf : Measurable f) : MeasurableSet {x | PeriodicOrbit f x} := by
  have heq : {x | PeriodicOrbit f x} =
      ⋃ a : ℕ, ⋃ b : ℕ, ⋃ _ : a < b, {x | f^[a] x = f^[b] x} := by
    ext x
    simp [PeriodicOrbit]
  rw [heq]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => measurableSet_eq_fun (hf.iterate a) (hf.iterate b)

private theorem periodicOrbit_boundedRepresentation {X : Type*} {f : X → X} {x : X}
    {a b : ℕ} (hab : a < b) (hp : f^[a] x = f^[b] x) :
    ∀ t : ℕ, ∃ j < b, f^[t] x = f^[j] x := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < b
    · exact ⟨t, ht, rfl⟩
    · let t' := (t - b) + a
      have hlt : t' < t := by dsimp [t']; omega
      have htt : f^[t] x = f^[t'] x := by
        calc
          f^[t] x = f^[(t - b) + b] x := by rw [Nat.sub_add_cancel (by omega)]
          _ = f^[(t - b) + a] x := by rw [iterate_add_apply, iterate_add_apply, hp]
      obtain ⟨j, hj, heq⟩ := ih t' hlt
      exact ⟨j, hj, htt.trans heq⟩

private theorem periodicOrbit_name_realized {X : Type*} {f : X → X} (c : X → Cantor)
    {x : X} (hp : PeriodicOrbit f x) : ∃ t, c (f^[t] x) = clusterName f c x := by
  classical
  obtain ⟨a, b, hab, hperiod⟩ := hp
  by_contra! hn
  have hdiff : ∀ j : Fin b, ∃ i : ℕ, c (f^[j.val] x) i ≠ clusterName f c x i := by
    intro j
    by_contra! h
    exact hn j.val (funext h)
  choose d hd using hdiff
  let N := (Finset.univ.sup d) + 1
  obtain ⟨t, _, hprefix⟩ := clusterPrefix_often f c N x 0
  obtain ⟨j, hj, hrep⟩ := periodicOrbit_boundedRepresentation hab hperiod t
  let jj : Fin b := ⟨j, hj⟩
  have hDj : d jj < N := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ jj))
  have heq := congrFun hprefix (⟨d jj, hDj⟩ : Fin N)
  rw [clusterPrefix_name] at heq
  change c (f^[t] x) (d jj) = clusterName f c x (d jj) at heq
  rw [hrep] at heq
  exact hd jj heq

private def Marker {X : Type*} (f : X → X) (c : X → Cantor) (n : ℕ) (z : X) : Prop :=
  initialBits c n z = clusterPrefix f c n z ∧ c z ≠ clusterName f c z

private theorem measurableSet_marker {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) (n : ℕ) :
    MeasurableSet {z | Marker f c n z} :=
  (measurableSet_eq_fun (measurable_prefix hc n) (measurable_clusterPrefix hf hc n)).inter
    (measurableSet_eq_fun hc (measurable_clusterName hf hc)).compl

private theorem marker_eventually_avoided {X : Type*} (f : X → X) (c : X → Cantor)
    (z : X) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ Marker f c n z := by
  classical
  by_cases h : c z = clusterName f c z
  · exact ⟨0, fun _ _ hM => hM.2 h⟩
  · have hdiff : ∃ i : ℕ, c z i ≠ clusterName f c z i := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := hdiff
    refine ⟨i + 1, fun n hn hM => hi ?_⟩
    have hb := congrFun hM.1 (⟨i, by omega⟩ : Fin n)
    rwa [clusterPrefix_name] at hb

private theorem aperiodic_marker_hit {X : Type*} {f : X → X} {c : X → Cantor}
    (hc : Injective c) (n : ℕ) {x : X} (hx : ¬ PeriodicOrbit f x) :
    ∃ t, Marker f c n (f^[t] x) := by
  classical
  have rel (t : ℕ) : IteratedFuture f x (f^[t] x) := ⟨t, 0, rfl⟩
  have pref (t : ℕ) : clusterPrefix f c n (f^[t] x) = clusterPrefix f c n x :=
    (clusterPrefix_invariant c (rel t) n).symm
  have name (t : ℕ) : clusterName f c (f^[t] x) = clusterName f c x :=
    (clusterName_invariant c (rel t)).symm
  obtain ⟨t, _, ht⟩ := clusterPrefix_often f c n x 0
  by_cases h : c (f^[t] x) = clusterName f c x
  · obtain ⟨u, hu, hup⟩ := clusterPrefix_often f c n x (t + 1)
    refine ⟨u, pref u ▸ hup, ?_⟩
    rw [name u]
    intro heq
    exact hx ⟨t, u, by omega, hc (h.trans heq.symm)⟩
  · refine ⟨t, pref t ▸ ht, ?_⟩
    rwa [name t]

private theorem measurable_iterate_variable {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : Measurable f) {n : X → ℕ} (hn : Measurable n) :
    Measurable (fun x => f^[n x] x) := by
  intro S hS
  have hEq : (fun x => f^[n x] x) ⁻¹' S =
      ⋃ k : ℕ, (n ⁻¹' {k}) ∩ (f^[k] ⁻¹' S) := by
    ext x
    simp
  rw [hEq]
  exact MeasurableSet.iUnion fun k =>
    (hn (measurableSet_singleton k)).inter ((hf.iterate k) hS)

private def tagged (b : Bool) (s : Cantor) : Cantor
  | 0 => b
  | n + 1 => s n

private theorem measurable_tagged (b : Bool) : Measurable (tagged b) := by
  apply measurable_pi_lambda
  intro j
  cases j with
  | zero => exact measurable_const
  | succ j => exact measurable_pi_apply j

/-- The first hits of recurrent prefix markers give an eventual-equality code. -/
theorem bench_iteratedFuture_borelReducible_E1 {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (f : X → X) (hf : Measurable f) :
    BorelReducible (IteratedFuture f) E1 := by
  classical
  obtain ⟨c, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let P (n : ℕ) (x : X) (t : ℕ) : Prop := Marker f c n (f^[t] x) ∨ PeriodicOrbit f x
  have hit (n : ℕ) (x : X) : ∃ t, P n x t := by
    by_cases hx : PeriodicOrbit f x
    · exact ⟨0, Or.inr hx⟩
    · obtain ⟨t, ht⟩ := aperiodic_marker_hit hinj n hx
      exact ⟨t, Or.inl ht⟩
  let k (n : ℕ) (x : X) : ℕ := Nat.find (hit n x)
  have hm (n t : ℕ) : MeasurableSet {x | P n x t} :=
    ((measurableSet_marker hf hc n).preimage (hf.iterate t)).union
      (measurableSet_periodicOrbit hf)
  have hk (n : ℕ) : Measurable (k n) := measurable_find (hit n) (hm n)
  let q (x : X) (n : ℕ) :=
    if PeriodicOrbit f x then tagged true (clusterName f c x)
    else tagged false (c (f^[k n x] x))
  refine ⟨q, measurable_pi_lambda _ (fun n => ?_), fun x y => ?_⟩
  · exact Measurable.ite (measurableSet_periodicOrbit hf)
      ((measurable_tagged true).comp (measurable_clusterName hf hc))
      ((measurable_tagged false).comp (hc.comp (measurable_iterate_variable hf (hk n))))
  · constructor
    · intro hxy
      by_cases hx : PeriodicOrbit f x
      · have hy := periodicOrbit_transfer hxy hx
        exact ⟨0, fun n _ => by simp [q, hx, hy, clusterName_invariant c hxy]⟩
      · have hy : ¬ PeriodicOrbit f y := fun h =>
          hx (periodicOrbit_transfer ((iteratedFuture_equivalence f).symm hxy) h)
        obtain ⟨a, b, hab⟩ := hxy
        have finiteAvoid (z : X) (l : ℕ) :
            ∃ N : ℕ, ∀ t < l, ∀ n ≥ N, ¬ Marker f c n (f^[t] z) := by
          have H (i : Fin l) := marker_eventually_avoided f c (f^[i.val] z)
          choose m hm using H
          refine ⟨Finset.univ.sup m, fun t ht n hn => ?_⟩
          let i : Fin l := ⟨t, ht⟩
          have hle : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
          exact hm i n (hle.trans hn)
        obtain ⟨L, hL⟩ := finiteAvoid x a
        obtain ⟨M, hM⟩ := finiteAvoid y b
        refine ⟨max L M, fun n hn => ?_⟩
        have hitx : Marker f c n (f^[k n x] x) := (Nat.find_spec (hit n x)).resolve_right hx
        have hity : Marker f c n (f^[k n y] y) := (Nat.find_spec (hit n y)).resolve_right hy
        have hax : a ≤ k n x := le_of_not_gt (fun h => hL _ h n ((le_max_left L M).trans hn) hitx)
        have hby : b ≤ k n y := le_of_not_gt (fun h => hM _ h n ((le_max_right L M).trans hn) hity)
        have heq (r : ℕ) : f^[r + a] x = f^[r + b] y := by
          rw [iterate_add_apply, iterate_add_apply, hab]
        have hxy' : k n y ≤ k n x - a + b := Nat.find_min' (hit n y) (Or.inl (by
          rw [← heq, Nat.sub_add_cancel hax]
          exact hitx))
        have hyx' : k n x ≤ k n y - b + a := Nat.find_min' (hit n x) (Or.inl (by
          rw [heq, Nat.sub_add_cancel hby]
          exact hity))
        have hkEq : k n x - a + b = k n y := by omega
        have hstates : f^[k n x] x = f^[k n y] y := by
          simpa only [Nat.sub_add_cancel hax, hkEq] using heq (k n x - a)
        simp [q, hx, hy, hstates]
    · rintro ⟨n, hn⟩
      have heq := hn n le_rfl
      by_cases hx : PeriodicOrbit f x <;> by_cases hy : PeriodicOrbit f y
      · have heqn : clusterName f c x = clusterName f c y := by
          funext i
          simpa [q, hx, hy, tagged] using congrFun heq (i + 1)
        obtain ⟨a, ha⟩ := periodicOrbit_name_realized c hx
        obtain ⟨b, hb⟩ := periodicOrbit_name_realized c hy
        exact ⟨a, b, hinj (ha.trans (heqn.trans hb.symm))⟩
      · have := congrFun heq 0
        simp [q, hx, hy, tagged] at this
      · have := congrFun heq 0
        simp [q, hx, hy, tagged] at this
      · have hh : c (f^[k n x] x) = c (f^[k n y] y) := by
          funext i
          simpa [q, hx, hy, tagged] using congrFun heq (i + 1)
        exact ⟨k n x, k n y, hinj hh⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchOneMap

-- BEGIN COMPLETE MODULE ComparisonProof.BenchOneMapLag
section
                                  

set_option autoImplicit false

open Function Set

namespace HypersmoothCounterexamples.Comparisons

/- The recurrent-prefix construction specializes the marker argument in BenchOneMap
to record the time of a first hit, retaining exact displacement data. -/

private theorem lag_iteratedFuture_equivalence {X : Type*} (f : X → X) :
    Equivalence (IteratedFuture f) := by
  refine ⟨fun x => ⟨0, 0, rfl⟩, ?_, ?_⟩
  · rintro x y ⟨a, b, h⟩
    exact ⟨b, a, h.symm⟩
  · rintro x y z ⟨a, b, h⟩ ⟨c, d, h'⟩
    refine ⟨c + a, b + d, ?_⟩
    rw [iterate_add_apply, h, ← iterate_add_apply, add_comm c b,
      iterate_add_apply, h', ← iterate_add_apply]

private def LagOften {X : Type*} (f : X → X) (P : X → X → Prop) (x : X) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ P x (f^[k] x)

private theorem lag_measurableSet_often {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : Measurable f) {P : X → X → Prop}
    (hP : MeasurableSet {p : X × X | P p.1 p.2}) :
    MeasurableSet {x | LagOften f P x} := by
  have heq : {x | LagOften f P x} =
      ⋂ n : ℕ, ⋃ k : ℕ, ⋃ _ : n ≤ k, (fun x => (x, f^[k] x)) ⁻¹' {p | P p.1 p.2} := by
    ext x
    simp [LagOften]
  rw [heq]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => hP.preimage (measurable_id.prodMk (hf.iterate k))

private theorem lag_often_transfer {X : Type*} {f : X → X} {x y : X}
    (hxy : IteratedFuture f x y) {P Q : X → Prop} (hPQ : ∀ z, P z ↔ Q z)
    (h : LagOften f (fun _ => P) x) : LagOften f (fun _ => Q) y := by
  obtain ⟨a, b, hab⟩ := hxy
  intro n
  obtain ⟨k, hk, hPk⟩ := h (n + a)
  have ha : a ≤ k := by omega
  refine ⟨(k - a) + b, by omega, (hPQ _).mp ?_⟩
  rw [iterate_add_apply, ← hab, ← iterate_add_apply, Nat.sub_add_cancel ha]
  exact hPk

private def lag_initialBits {X : Type*} (c : X → Cantor) (n : ℕ) (x : X) : Fin n → Bool :=
  fun i => c x i.val

private theorem lag_measurable_prefix {X : Type*} [MeasurableSpace X] {c : X → Cantor}
    (hc : Measurable c) (n : ℕ) : Measurable (lag_initialBits c n) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp hc

/-- At each depth, take the lexicographically first prefix appearing
arbitrarily late along the orbit. -/
private noncomputable def lag_clusterPrefix {X : Type*} (f : X → X) (c : X → Cantor) :
    (n : ℕ) → X → Fin n → Bool
  | 0 => fun _ i => Fin.elim0 i
  | n + 1 => fun x =>
    have := Classical.propDecidable (LagOften f (fun x z =>
      lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false) x)
    Fin.snoc (lag_clusterPrefix f c n x)
      (if LagOften f (fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false) x
        then false else true)

private theorem lag_prefix_succ {X : Type*} (c : X → Cantor) (n : ℕ) (z : X) :
    lag_initialBits c (n + 1) z = Fin.snoc (lag_initialBits c n z) (c z n) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [lag_initialBits]
  · simp [lag_initialBits]

private theorem lag_clusterPrefix_often {X : Type*} (f : X → X) (c : X → Cantor)
    (n : ℕ) (x : X) : LagOften f (fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x) x := by
  classical
  induction n with
  | zero =>
    exact fun k => ⟨k, le_rfl, Subsingleton.elim _ _⟩
  | succ n ih =>
    let P : X → X → Prop := fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false
    by_cases hP : LagOften f P x
    · intro k
      obtain ⟨m, hkm, hp, hbit⟩ := hP k
      refine ⟨m, hkm, ?_⟩
      change lag_initialBits c (n + 1) (f^[m] x) = lag_clusterPrefix f c (n + 1) x
      have ht : LagOften f (fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false) x :=
        hP
      simp only [lag_prefix_succ, hp, hbit, lag_clusterPrefix, if_pos ht]
    · have hNo : ∃ b : ℕ, ∀ k : ℕ, b ≤ k →
          ¬ (lag_initialBits c n (f^[k] x) = lag_clusterPrefix f c n x ∧ c (f^[k] x) n = false) := by
        simpa only [LagOften, P, not_forall, not_exists, not_and] using hP
      obtain ⟨b, hb⟩ := hNo
      intro k
      obtain ⟨m, hm, hpm⟩ := ih (max k b)
      have hbit : c (f^[m] x) n = true := by
        cases ht : c (f^[m] x) n with
        | true => rfl
        | false => exact (hb m ((le_max_right k b).trans hm) ⟨hpm, ht⟩).elim
      refine ⟨m, (le_max_left k b).trans hm, ?_⟩
      change lag_initialBits c (n + 1) (f^[m] x) = lag_clusterPrefix f c (n + 1) x
      have ht : ¬ LagOften f (fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false) x :=
        hP
      simp only [lag_prefix_succ, hpm, hbit, lag_clusterPrefix, if_neg ht]

private theorem lag_clusterPrefix_invariant {X : Type*} {f : X → X} (c : X → Cantor)
    {x y : X} (hxy : IteratedFuture f x y) (n : ℕ) :
    lag_clusterPrefix f c n x = lag_clusterPrefix f c n y := by
  classical
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    let P : X → Prop := fun z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false
    let Q : X → Prop := fun z => lag_initialBits c n z = lag_clusterPrefix f c n y ∧ c z n = false
    have heq : LagOften f (fun _ => P) x ↔ LagOften f (fun _ => Q) y :=
      ⟨lag_often_transfer hxy (fun z => by simp [P, Q, ih]),
        lag_often_transfer ((lag_iteratedFuture_equivalence f).symm hxy)
          (fun z => by simp [P, Q, ih])⟩
    have hbit : (if LagOften f (fun _ => P) x then false else true) =
        (if LagOften f (fun _ => Q) y then false else true) := by rw [heq]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [lag_clusterPrefix, Fin.snoc_last] using hbit
    · simpa only [lag_clusterPrefix, Fin.snoc_castSucc] using congrFun ih j

private theorem lag_measurable_clusterPrefix {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) (n : ℕ) :
    Measurable (lag_clusterPrefix f c n) := by
  classical
  induction n with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ n ih =>
    let P : X → X → Prop := fun x z => lag_initialBits c n z = lag_clusterPrefix f c n x ∧ c z n = false
    have hP : MeasurableSet {p : X × X | P p.1 p.2} :=
      (measurableSet_eq_fun ((lag_measurable_prefix hc n).comp measurable_snd)
        (ih.comp measurable_fst)).inter
        (((measurable_pi_apply n).comp (hc.comp measurable_snd)) (measurableSet_singleton false))
    have hbit : Measurable (fun x => if LagOften f P x then false else true) :=
      Measurable.ite (lag_measurableSet_often hf hP) measurable_const measurable_const
    apply measurable_pi_lambda
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [lag_clusterPrefix, P] using hbit
    · simpa [lag_clusterPrefix] using (measurable_pi_apply i).comp ih

private noncomputable def lag_clusterName {X : Type*} (f : X → X) (c : X → Cantor) (x : X) :
    Cantor := fun n => lag_clusterPrefix f c (n + 1) x (Fin.last n)

private theorem lag_clusterPrefix_name {X : Type*} (f : X → X) (c : X → Cantor)
    (x : X) (n : ℕ) (i : Fin n) : lag_clusterPrefix f c n x i = lag_clusterName f c x i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases rfl (fun j => ?_) i
    simpa only [lag_clusterPrefix, Fin.snoc_castSucc, Fin.val_castSucc] using ih j

private theorem lag_clusterName_invariant {X : Type*} {f : X → X} (c : X → Cantor)
    {x y : X} (hxy : IteratedFuture f x y) :
    lag_clusterName f c x = lag_clusterName f c y :=
  funext fun n => congrFun (lag_clusterPrefix_invariant c hxy (n + 1)) _

private theorem lag_measurable_clusterName {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) :
    Measurable (lag_clusterName f c) :=
  measurable_pi_lambda _ fun n => (measurable_pi_apply (Fin.last n)).comp
    (lag_measurable_clusterPrefix hf hc (n + 1))

private def LagPeriodicOrbit {X : Type*} (f : X → X) (x : X) : Prop :=
  ∃ a b : ℕ, a < b ∧ f^[a] x = f^[b] x

private def LagMarker {X : Type*} (f : X → X) (c : X → Cantor) (n : ℕ) (z : X) : Prop :=
  lag_initialBits c n z = lag_clusterPrefix f c n z ∧ c z ≠ lag_clusterName f c z

private theorem lag_measurableSet_marker {X : Type*} [MeasurableSpace X] {f : X → X}
    {c : X → Cantor} (hf : Measurable f) (hc : Measurable c) (n : ℕ) :
    MeasurableSet {z | LagMarker f c n z} :=
  (measurableSet_eq_fun (lag_measurable_prefix hc n) (lag_measurable_clusterPrefix hf hc n)).inter
    (measurableSet_eq_fun hc (lag_measurable_clusterName hf hc)).compl

private theorem lag_marker_eventually_avoided {X : Type*} (f : X → X) (c : X → Cantor)
    (z : X) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ LagMarker f c n z := by
  classical
  by_cases h : c z = lag_clusterName f c z
  · exact ⟨0, fun _ _ hM => hM.2 h⟩
  · have hdiff : ∃ i : ℕ, c z i ≠ lag_clusterName f c z i := by
      by_contra! he
      exact h (funext he)
    obtain ⟨i, hi⟩ := hdiff
    refine ⟨i + 1, fun n hn hM => hi ?_⟩
    have hb := congrFun hM.1 (⟨i, by omega⟩ : Fin n)
    rwa [lag_clusterPrefix_name] at hb

private theorem lag_aperiodic_marker_hit {X : Type*} {f : X → X} {c : X → Cantor}
    (hc : Injective c) (n : ℕ) {x : X} (hx : ¬ LagPeriodicOrbit f x) :
    ∃ t, LagMarker f c n (f^[t] x) := by
  classical
  have rel (t : ℕ) : IteratedFuture f x (f^[t] x) := ⟨t, 0, rfl⟩
  have pref (t : ℕ) : lag_clusterPrefix f c n (f^[t] x) = lag_clusterPrefix f c n x :=
    (lag_clusterPrefix_invariant c (rel t) n).symm
  have name (t : ℕ) : lag_clusterName f c (f^[t] x) = lag_clusterName f c x :=
    (lag_clusterName_invariant c (rel t)).symm
  obtain ⟨t, _, ht⟩ := lag_clusterPrefix_often f c n x 0
  by_cases h : c (f^[t] x) = lag_clusterName f c x
  · obtain ⟨u, hu, hup⟩ := lag_clusterPrefix_often f c n x (t + 1)
    refine ⟨u, pref u ▸ hup, ?_⟩
    rw [name u]
    intro heq
    exact hx ⟨t, u, by omega, hc (h.trans heq.symm)⟩
  · refine ⟨t, pref t ▸ ht, ?_⟩
    rwa [name t]


/-- First recurrent-marker times record exact lags and synchronize states
on an aperiodic Borel orbit. -/
theorem exists_aperiodicIterationSynchronization {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (f : X → X) (hf : Measurable f)
    (hAperiodic : ∀ x : X, Function.Injective (fun n : ℕ => (f^[n]) x)) :
    ∃ k : ℕ → X → ℕ, (∀ n, Measurable (k n)) ∧
      ∀ (x y : X) (a b : ℕ), (f^[a]) x = (f^[b]) y →
        ∃ N : ℕ, ∀ n ≥ N,
          ((k n x : ℤ) - (k n y : ℤ) = (a : ℤ) - (b : ℤ)) ∧
          (f^[k n x]) x = (f^[k n y]) y := by
  classical
  obtain ⟨c, hc, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let P (n : ℕ) (x : X) (t : ℕ) : Prop := LagMarker f c n (f^[t] x)
  have hit (n : ℕ) (x : X) : ∃ t, P n x t :=
    lag_aperiodic_marker_hit hinj n (fun ⟨a,b,hab,he⟩ => hab.ne (hAperiodic x he))
  let k (n : ℕ) (x : X) : ℕ := Nat.find (hit n x)
  have hk (n : ℕ) : Measurable (k n) :=
    measurable_find (hit n) (fun t => (lag_measurableSet_marker hf hc n).preimage (hf.iterate t))
  have finiteAvoid (z : X) (l : ℕ) :
      ∃ N : ℕ, ∀ t < l, ∀ n ≥ N, ¬ LagMarker f c n (f^[t] z) := by
    have H (i : Fin l) := lag_marker_eventually_avoided f c (f^[i.val] z)
    choose m hm using H
    refine ⟨Finset.univ.sup m, fun t ht n hn => ?_⟩
    let i : Fin l := ⟨t, ht⟩
    have hle : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
    exact hm i n (hle.trans hn)
  refine ⟨k,hk,?_⟩
  intro x y a b hab
  obtain ⟨L, hL⟩ := finiteAvoid x a
  obtain ⟨M, hM⟩ := finiteAvoid y b
  refine ⟨max L M, fun n hn => ?_⟩
  have hitx : LagMarker f c n (f^[k n x] x) := Nat.find_spec (hit n x)
  have hity : LagMarker f c n (f^[k n y] y) := Nat.find_spec (hit n y)
  have hax : a ≤ k n x := le_of_not_gt (fun h => hL _ h n ((le_max_left L M).trans hn) hitx)
  have hby : b ≤ k n y := le_of_not_gt (fun h => hM _ h n ((le_max_right L M).trans hn) hity)
  have heq (r : ℕ) : f^[r + a] x = f^[r + b] y := by
    rw [iterate_add_apply, iterate_add_apply, hab]
  have hxy' : k n y ≤ k n x - a + b := Nat.find_min' (hit n y) (by
    change LagMarker f c n (f^[k n x - a + b] y)
    rw [← heq, Nat.sub_add_cancel hax]
    exact hitx)
  have hyx' : k n x ≤ k n y - b + a := Nat.find_min' (hit n x) (by
    change LagMarker f c n (f^[k n y - b + a] x)
    rw [heq, Nat.sub_add_cancel hby]
    exact hity)
  have offset : k n x - a + b = k n y := by omega
  exact ⟨by omega, by simpa only [Nat.sub_add_cancel hax, offset] using heq (k n x-a)⟩

theorem exists_aperiodicIterationPotentials {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (f : X → X) (hf : Measurable f)
    (hAperiodic : ∀ x : X, Function.Injective (fun n : ℕ => (f^[n]) x)) :
    ∃ k : ℕ → X → ℕ, (∀ n, Measurable (k n)) ∧
      ∀ (x y : X) (a b : ℕ), (f^[a]) x = (f^[b]) y →
        ∃ N : ℕ, ∀ n ≥ N, (k n x : ℤ) - (k n y : ℤ) = (a : ℤ) - (b : ℤ) := by
  obtain ⟨k,hk,hs⟩ := exists_aperiodicIterationSynchronization f hf hAperiodic
  exact ⟨k,hk,fun x y a b h => (hs x y a b h).imp fun _ hN n hn => (hN n hn).1⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchOneMapLag

-- BEGIN COMPLETE MODULE ComparisonProof.BenchCofinalFinite
section
                                       

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

private abbrev Word := Σ n : ℕ, Fin n → Bool

private def HasWord (r : Cantor) (w : Word) : Prop :=
  ∀ i : Fin w.1, r i.val = w.2 i

private theorem hasWord_measurable {X : Type*} [MeasurableSpace X]
    {r : X → Cantor} (hr : Measurable r) (w : Word) :
    MeasurableSet {x | HasWord (r x) w} := by
  simpa only [HasWord, setOf_forall] using
    (MeasurableSet.iInter fun i : Fin w.1 =>
      measurableSet_eq_fun ((measurable_pi_apply i.val).comp hr) measurable_const)

private theorem finite_words_determine {A : Type*} {S : Set A} (hS : S.Finite)
    (r : A → Cantor) (c : Cantor)
    (h : ∀ w : Word, HasWord c w → ∃ a ∈ S, HasWord (r a) w) :
    ∃ a ∈ S, r a = c := by
  classical
  by_contra! hn
  have hdiff (a : S) : ∃ i : ℕ, r a.val i ≠ c i :=
    not_forall.mp (funext_iff.not.mp (hn a a.property))
  choose i hi using hdiff
  letI : Fintype S := hS.fintype
  let k := Finset.univ.sup i + 1
  let w : Word := ⟨k, fun j => c j.val⟩
  obtain ⟨a, ha, haw⟩ := h w (fun _ => rfl)
  let b : S := ⟨a, ha⟩
  have hik : i b < k := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ b))
  exact hi b (haw ⟨i b, hik⟩)

/-- If a hypersmooth refinement of common futures has finite index on each
forward orbit, the cofinally represented refinement classes give a Borel
eventual-equality code for the entire common-future relation. -/
theorem bench_commonFuture_of_finite_orbit_refinement {d : ℕ} {X : Type*}
    [MeasurableSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (g : X → ℕ → Cantor) (hg : Measurable g)
    (hRefine : ∀ x y, E1 (g x) (g y) → ActionRel (d := d) x y)
    (hFinite : ∀ x : X, ∃ S : Finset (Quadrant d), ∀ a : Quadrant d,
      ∃ b ∈ S, E1 (g (a +ᵥ x)) (g (b +ᵥ x))) :
    Hypersmooth (ActionRel (d := d) (X := X)) := by
  classical
  apply bench_hypersmooth_iff_borelReducible_E1.mpr
  let F (x y : X) := E1 (g x) (g y)
  have hF : Equivalence F := bench_eventualEq_equivalence.comap g
  let Qual (x : X) (a : Quadrant d) : Prop :=
    ∀ b : Quadrant d, ∃ c : Quadrant d, F (a +ᵥ x) ((b + c) +ᵥ x)
  have hQualMeas (a : Quadrant d) : MeasurableSet {x | Qual x a} := by
    simp only [Qual, setOf_forall, setOf_exists]
    refine MeasurableSet.iInter (fun b => MeasurableSet.iUnion (fun c => ?_))
    exact bench_measurableSet_eventualEq.preimage
      ((hg.comp (hT a)).prodMk (hg.comp (hT (b + c))))
  have hQualTransfer {x y : X} {a : Quadrant d} (hxy : ActionRel (d := d) x y)
      (ha : Qual x a) : ∃ b, Qual y b ∧ F (a +ᵥ x) (b +ᵥ y) := by
    obtain ⟨u, v, huv⟩ := hxy
    obtain ⟨c, hac⟩ := ha u
    have hAlign (z : Quadrant d) : (u + z) +ᵥ x = (v + z) +ᵥ y := by
      rw [add_comm u z, add_comm v z, add_vadd, add_vadd, huv]
    rw [hAlign c] at hac
    refine ⟨v + c, ?_, hac⟩
    intro b
    obtain ⟨t, hat⟩ := ha (u + b)
    rw [add_assoc u b t, hAlign, ← add_assoc, add_comm v b, add_assoc] at hat
    exact ⟨v + t, hF.trans (hF.symm hac) hat⟩
  have hQualNonempty (x : X) : ∃ a, Qual x a := by
    by_contra! hn
    obtain ⟨S, hS⟩ := hFinite x
    have hObs (a : Quadrant d) : ∃ b : Quadrant d, ∀ c : Quadrant d,
        ¬ F (a +ᵥ x) ((b + c) +ᵥ x) := by
      simpa only [Qual, not_forall, not_exists] using hn a
    choose obs hobs using hObs
    obtain ⟨b, hb, hab⟩ := hS (∑ a ∈ S, obs a)
    have heq : obs b + (∑ a ∈ S.erase b, obs a) = ∑ a ∈ S, obs a :=
      Finset.add_sum_erase _ _ hb
    exact hobs b _ (heq.symm ▸ hF.symm hab)
  let Rep (x : X) (a : Quadrant d) : Prop := Qual x a ∧
    ∀ b : Quadrant d, Encodable.encode b < Encodable.encode a →
      Qual x b → ¬ F (a +ᵥ x) (b +ᵥ x)
  have hRepMeas (a : Quadrant d) : MeasurableSet {x | Rep x a} := by
    change MeasurableSet ({x | Qual x a} ∩ {x | ∀ b : Quadrant d,
      Encodable.encode b < Encodable.encode a → Qual x b → ¬ F (a +ᵥ x) (b +ᵥ x)})
    apply (hQualMeas a).inter
    simp only [setOf_forall]
    refine MeasurableSet.iInter (fun b => MeasurableSet.iInter (fun (_ : Encodable.encode b <
      Encodable.encode a) => ?_))
    have hm : MeasurableSet {x | F (a +ᵥ x) (b +ᵥ x)} :=
      bench_measurableSet_eventualEq.preimage ((hg.comp (hT a)).prodMk (hg.comp (hT b)))
    exact ((hQualMeas b).inter hm).compl.congr (Set.ext (fun _ => by simp))
  have hRepChoose {x : X} {a : Quadrant d} (ha : Qual x a) :
      ∃ b, Rep x b ∧ F (a +ᵥ x) (b +ᵥ x) := by
    let P (n : ℕ) : Prop := ∃ b : Quadrant d, Encodable.encode b = n ∧
      Qual x b ∧ F (a +ᵥ x) (b +ᵥ x)
    have hex : ∃ n, P n := ⟨Encodable.encode a, a, rfl, ha, hF.refl _⟩
    obtain ⟨b, hb, hbq, hab⟩ := Nat.find_spec hex
    exact ⟨b, ⟨hbq, fun c hc hcq hbc =>
      Nat.not_lt_of_ge (Nat.find_min' hex ⟨c, rfl, hcq, hF.trans hab hbc⟩)
        (hb ▸ hc)⟩, hab⟩
  have hRepEq {x : X} {a b : Quadrant d} (ha : Rep x a) (hb : Rep x b)
      (hab : F (a +ᵥ x) (b +ᵥ x)) : a = b := by
    rcases lt_trichotomy (Encodable.encode a) (Encodable.encode b) with hlt | heq | hgt
    · exact (hb.2 a hlt ha.1 (hF.symm hab)).elim
    · exact Encodable.encode_injective heq
    · exact (ha.2 b hgt hb.1 hab).elim
  have hRepFinite (x : X) : (setOf (Rep x)).Finite := by
    obtain ⟨S, hS⟩ := hFinite x
    choose sel hsel hlink using hS
    have hInj : Set.InjOn sel (setOf (Rep x)) := by
      intro a ha b hb heq
      exact hRepEq ha hb (hF.trans (hlink a) (heq ▸ hF.symm (hlink b)))
    exact Set.Finite.of_finite_image (S.finite_toSet.subset (by
      rintro _ ⟨a, _, rfl⟩
      exact hsel a)) hInj
  have hRepTransfer {x y : X} {a : Quadrant d} (hxy : ActionRel (d := d) x y)
      (ha : Rep x a) : ∃ b, Rep y b ∧ F (a +ᵥ x) (b +ᵥ y) := by
    obtain ⟨b, hb, hab⟩ := hQualTransfer hxy ha.1
    obtain ⟨c, hc, hbc⟩ := hRepChoose hb
    exact ⟨c, hc, hF.trans hab hbc⟩
  obtain ⟨code, hcode, hcodeInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ → Cantor)
  obtain ⟨word, hword⟩ := (exists_surjective_nat Word)
  let tail (x : X) (a : Quadrant d) (k : ℕ) := code (fun n => g (a +ᵥ x) (k+n))
  let C (x : X) (k n : ℕ) : Bool :=
    if ∃ a : Quadrant d, Rep x a ∧ HasWord (tail x a k) (word n) then true else false
  have hTailMeas (a : Quadrant d) (k : ℕ) : Measurable (fun x => tail x a k) :=
    hcode.comp (measurable_pi_lambda _ (fun n =>
      (measurable_pi_apply (k+n)).comp (hg.comp (hT a))))
  refine ⟨C, measurable_pi_lambda _ (fun k => measurable_pi_lambda _ (fun n => ?_)), ?_⟩
  · apply Measurable.ite _ measurable_const measurable_const
    simp only [setOf_exists]
    exact MeasurableSet.iUnion (fun a =>
      (hRepMeas a).inter (hasWord_measurable (hTailMeas a k) (word n)))
  intro x y
  have eventuallyTransfer {u v : X} (huv : ActionRel (d := d) u v) : ∃ k : ℕ,
      ∀ a : Quadrant d, Rep u a → ∀ l ≥ k, ∃ b : Quadrant d,
        Rep v b ∧ tail u a l = tail v b l := by
    let S := (hRepFinite u).toFinset
    have hS (a : S) : Rep u a.val :=
      (Set.Finite.mem_toFinset (hRepFinite u)).mp a.property
    have h (a : S) : ∃ b : Quadrant d, Rep v b ∧ F (a.val +ᵥ u) (b +ᵥ v) :=
      hRepTransfer huv (hS a)
    choose b hb hF' using h
    have hN (a : S) : ∃ N : ℕ, ∀ l ≥ N, g (a.val +ᵥ u) l = g (b a +ᵥ v) l :=
      hF' a
    choose N hN' using hN
    refine ⟨Finset.univ.sup N, fun a ha l hl => ?_⟩
    let a' : S := ⟨a, (Set.Finite.mem_toFinset (hRepFinite u)).mpr ha⟩
    have hle : N a' ≤ l := (Finset.le_sup (Finset.mem_univ a')).trans hl
    exact ⟨b a', hb a', congrArg code (funext (fun n =>
      hN' a' (l+n) (hle.trans (Nat.le_add_right _ _))))⟩
  constructor
  · intro hxy
    obtain ⟨a, ha⟩ := eventuallyTransfer hxy
    obtain ⟨b, hb⟩ := eventuallyTransfer (bench_actionRel_equivalence.symm hxy)
    refine ⟨max a b, fun k hk => funext (fun n => ?_)⟩
    have heq : (∃ c, Rep x c ∧ HasWord (tail x c k) (word n)) ↔
        (∃ c, Rep y c ∧ HasWord (tail y c k) (word n)) := by
      constructor
      · rintro ⟨c, hc, hcWord⟩
        obtain ⟨e, he, heEq⟩ := ha c hc k ((le_max_left _ _).trans hk)
        exact ⟨e, he, heEq ▸ hcWord⟩
      · rintro ⟨c, hc, hcWord⟩
        obtain ⟨e, he, heEq⟩ := hb c hc k ((le_max_right _ _).trans hk)
        exact ⟨e, he, heEq ▸ hcWord⟩
    simp [C, heq]
  · rintro ⟨k, hk⟩
    obtain ⟨a, hqa⟩ := hQualNonempty x
    obtain ⟨b, hb, _⟩ := hRepChoose hqa
    have hWords (w : Word) (hw : HasWord (tail x b k) w) :
        ∃ c ∈ setOf (Rep y), HasWord (tail y c k) w := by
      obtain ⟨n, rfl⟩ := hword w
      have hBit := congrFun (hk k le_rfl) n
      have hTrue : C x k n = true := if_pos ⟨b, hb, hw⟩
      have hTrue' : C y k n = true := hBit ▸ hTrue
      simpa [C] using hTrue'
    obtain ⟨c, _, heq⟩ := finite_words_determine (hRepFinite y) (fun a => tail y a k)
      (tail x b k) hWords
    have hRel : F (b +ᵥ x) (c +ᵥ y) := by
      refine ⟨k, fun n hn => ?_⟩
      simpa [Nat.add_sub_of_le hn] using (congrFun (hcodeInj heq) (n - k)).symm
    exact bench_actionRel_equivalence.trans (bench_actionRel_translate b x)
      (bench_actionRel_equivalence.trans (hRefine _ _ hRel)
        (bench_actionRel_equivalence.symm (bench_actionRel_translate c y)))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchCofinalFinite

-- BEGIN COMPLETE MODULE ComparisonProof.BenchSynchronizedCrops
section
                                         
                                                               
                                                           

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Function MeasureTheory

namespace HypersmoothCounterexamples.Comparisons

theorem measurable_variable_vadd {d : ℕ} {X : Type*} [MeasurableSpace X]
    [AddAction (Quadrant d) X] (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    {A : X → Quadrant d} (hA : Measurable A) :
    Measurable (fun x : X => A x +ᵥ x) := by
  intro S hS
  change MeasurableSet {x : X | A x +ᵥ x ∈ S}
  rw [show {x | A x +ᵥ x ∈ S} =
      ⋃ a : Quadrant d, {x | A x = a} ∩ {x | a +ᵥ x ∈ S} by
    ext x
    simp [And.comm]]
  exact MeasurableSet.iUnion fun a =>
    (hA (measurableSet_singleton a)).inter (hT a hS)

/-- Choose synchronized actual crops from a finite eventual-state refinement. -/
theorem exists_cofinalCrops_of_finite_orbit_refinement {d : ℕ} {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (A : ℕ → X → Quadrant d) (hA : ∀ n, Measurable (A n))
    (hFiniteStates : ∀ x : X, ∃ S : Finset (Quadrant d), ∀ a : Quadrant d,
      ∃ b ∈ S, EventualEq (fun n => A n (a +ᵥ x) +ᵥ (a +ᵥ x))
        (fun n => A n (b +ᵥ x) +ᵥ (b +ᵥ x))) :
    ∃ C : ℕ → X → Quadrant d, (∀ n, Measurable (C n)) ∧
      ∀ x y : X, ActionRel (d := d) x y →
        ∃ N : ℕ, ∀ n ≥ N, C n x +ᵥ x = C n y +ᵥ y := by
  classical
  let state (n : ℕ) (x : X) := A n x +ᵥ x
  have hState (n : ℕ) : Measurable (state n) := measurable_variable_vadd hT (hA n)
  obtain ⟨enc,hEnc,hInject⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let g (x : X) (n : ℕ) := enc (state n x)
  have hg : Measurable g := measurable_pi_lambda _ fun n => hEnc.comp (hState n)
  have hFinite (x : X) : ∃ S : Finset (Quadrant d), ∀ a : Quadrant d,
      ∃ b ∈ S, E1 (g (a +ᵥ x)) (g (b +ᵥ x)) := by
    obtain ⟨S,hS⟩ := hFiniteStates x
    refine ⟨S,fun a => ?_⟩
    obtain ⟨b,hb,N,hN⟩ := hS a
    exact ⟨b,hb,N,fun n hn => congrArg enc (hN n hn)⟩
  let F (x y : X) := E1 (g x) (g y)
  have hF : Equivalence F := bench_eventualEq_equivalence.comap g
  let Qual (x : X) (a : Quadrant d) : Prop :=
    ∀ b : Quadrant d, ∃ c : Quadrant d, F (a +ᵥ x) ((b + c) +ᵥ x)
  have hQualMeas (a : Quadrant d) : MeasurableSet {x | Qual x a} := by
    simp only [Qual, setOf_forall, setOf_exists]
    refine MeasurableSet.iInter (fun b => MeasurableSet.iUnion (fun c => ?_))
    exact bench_measurableSet_eventualEq.preimage
      ((hg.comp (hT a)).prodMk (hg.comp (hT (b + c))))
  have hQualTransfer {x y : X} {a : Quadrant d} (hxy : ActionRel (d := d) x y)
      (ha : Qual x a) : ∃ b, Qual y b ∧ F (a +ᵥ x) (b +ᵥ y) := by
    obtain ⟨u, v, huv⟩ := hxy
    obtain ⟨c, hac⟩ := ha u
    have hAlign (z : Quadrant d) : (u + z) +ᵥ x = (v + z) +ᵥ y := by
      rw [add_comm u z, add_comm v z, add_vadd, add_vadd, huv]
    rw [hAlign c] at hac
    refine ⟨v + c, ?_, hac⟩
    intro b
    obtain ⟨t, hat⟩ := ha (u + b)
    rw [add_assoc u b t, hAlign, ← add_assoc, add_comm v b, add_assoc] at hat
    exact ⟨v + t, hF.trans (hF.symm hac) hat⟩
  have hQualNonempty (x : X) : ∃ a, Qual x a := by
    by_contra! hn
    obtain ⟨S, hS⟩ := hFinite x
    have hObs (a : Quadrant d) : ∃ b : Quadrant d, ∀ c : Quadrant d,
        ¬ F (a +ᵥ x) ((b + c) +ᵥ x) := by
      simpa only [Qual, not_forall, not_exists] using hn a
    choose obs hobs using hObs
    obtain ⟨b, hb, hab⟩ := hS (∑ a ∈ S, obs a)
    have heq : obs b + (∑ a ∈ S.erase b, obs a) = ∑ a ∈ S, obs a :=
      Finset.add_sum_erase _ _ hb
    exact hobs b _ (heq.symm ▸ hF.symm hab)
  let Rep (x : X) (a : Quadrant d) : Prop := Qual x a ∧
    ∀ b : Quadrant d, Encodable.encode b < Encodable.encode a →
      Qual x b → ¬ F (a +ᵥ x) (b +ᵥ x)
  have hRepMeas (a : Quadrant d) : MeasurableSet {x | Rep x a} := by
    change MeasurableSet ({x | Qual x a} ∩ {x | ∀ b : Quadrant d,
      Encodable.encode b < Encodable.encode a → Qual x b → ¬ F (a +ᵥ x) (b +ᵥ x)})
    apply (hQualMeas a).inter
    simp only [setOf_forall]
    refine MeasurableSet.iInter (fun b => MeasurableSet.iInter (fun (_ : Encodable.encode b <
      Encodable.encode a) => ?_))
    have hm : MeasurableSet {x | F (a +ᵥ x) (b +ᵥ x)} :=
      bench_measurableSet_eventualEq.preimage ((hg.comp (hT a)).prodMk (hg.comp (hT b)))
    exact ((hQualMeas b).inter hm).compl.congr (Set.ext (fun _ => by simp))
  have hRepChoose {x : X} {a : Quadrant d} (ha : Qual x a) :
      ∃ b, Rep x b ∧ F (a +ᵥ x) (b +ᵥ x) := by
    let P (n : ℕ) : Prop := ∃ b : Quadrant d, Encodable.encode b = n ∧
      Qual x b ∧ F (a +ᵥ x) (b +ᵥ x)
    have hex : ∃ n, P n := ⟨Encodable.encode a, a, rfl, ha, hF.refl _⟩
    obtain ⟨b, hb, hbq, hab⟩ := Nat.find_spec hex
    exact ⟨b, ⟨hbq, fun c hc hcq hbc =>
      Nat.not_lt_of_ge (Nat.find_min' hex ⟨c, rfl, hcq, hF.trans hab hbc⟩)
        (hb ▸ hc)⟩, hab⟩
  have hRepEq {x : X} {a b : Quadrant d} (ha : Rep x a) (hb : Rep x b)
      (hab : F (a +ᵥ x) (b +ᵥ x)) : a = b := by
    rcases lt_trichotomy (Encodable.encode a) (Encodable.encode b) with hlt | heq | hgt
    · exact (hb.2 a hlt ha.1 (hF.symm hab)).elim
    · exact Encodable.encode_injective heq
    · exact (ha.2 b hgt hb.1 hab).elim
  have hRepFinite (x : X) : (setOf (Rep x)).Finite := by
    obtain ⟨S, hS⟩ := hFinite x
    choose sel hsel hlink using hS
    have hInj : Set.InjOn sel (setOf (Rep x)) := by
      intro a ha b hb heq
      exact hRepEq ha hb (hF.trans (hlink a) (heq ▸ hF.symm (hlink b)))
    exact Set.Finite.of_finite_image (S.finite_toSet.subset (by
      rintro _ ⟨a, _, rfl⟩
      exact hsel a)) hInj
  have hRepTransfer {x y : X} {a : Quadrant d} (hxy : ActionRel (d := d) x y)
      (ha : Rep x a) : ∃ b, Rep y b ∧ F (a +ᵥ x) (b +ᵥ y) := by
    obtain ⟨b, hb, hab⟩ := hQualTransfer hxy ha.1
    obtain ⟨c, hc, hbc⟩ := hRepChoose hb
    exact ⟨c, hc, hF.trans hab hbc⟩
  obtain ⟨enumerate, hEnumerate⟩ := exists_surjective_nat (Quadrant d)
  let key (n : ℕ) (x : X) (a : Quadrant d) := embeddingReal X (state n (a +ᵥ x))
  have keyMeas (n : ℕ) (a : Quadrant d) : Measurable (fun x => key n x a) :=
    (measurableEmbedding_embeddingReal X).measurable.comp ((hState n).comp (hT a))
  let best (n k : ℕ) (x : X) := Rep x (enumerate k) ∧
    ∀ b : Quadrant d, Rep x b → key n x (enumerate k) ≤ key n x b
  have bestExists (n : ℕ) (x : X) : ∃ k, best n k x := by
    obtain ⟨a,ha⟩ := hQualNonempty x
    obtain ⟨b,hb,_⟩ := hRepChoose ha
    obtain ⟨t,ht,hBest⟩ := Set.exists_min_image (setOf (Rep x)) (key n x)
      (hRepFinite x) ⟨b,hb⟩
    obtain ⟨k,rfl⟩ := hEnumerate t
    exact ⟨k,ht,hBest⟩
  have bestMeas (n k : ℕ) : MeasurableSet {x | best n k x} := by
    change MeasurableSet ({x | Rep x (enumerate k)} ∩
      {x | ∀ b : Quadrant d, Rep x b → key n x (enumerate k) ≤ key n x b})
    apply (hRepMeas _).inter
    rw [Set.setOf_forall]
    refine MeasurableSet.iInter fun b => ?_
    rw [show {x | Rep x b → key n x (enumerate k) ≤ key n x b} =
      {x | Rep x b}ᶜ ∪ {x | key n x (enumerate k) ≤ key n x b} by ext x; simp [imp_iff_not_or]]
    exact (hRepMeas b).compl.union (measurableSet_le (keyMeas n _) (keyMeas n b))
  let chooseRep (n : ℕ) (x : X) := enumerate (Nat.find (bestExists n x))
  let C (n : ℕ) (x : X) := A n (chooseRep n x +ᵥ x) + chooseRep n x
  have hBest (n : ℕ) (x : X) : Rep x (chooseRep n x) ∧
      ∀ b : Quadrant d, Rep x b → key n x (chooseRep n x) ≤ key n x b :=
    Nat.find_spec (bestExists n x)
  have hC (n : ℕ) : Measurable (C n) :=
    Measurable.find (f := fun k x => A n (enumerate k +ᵥ x) + enumerate k)
      (p := best n) (fun k =>
        (measurable_of_countable (fun a : Quadrant d => a + enumerate k)).comp
          ((hA n).comp (hT (enumerate k)))) (bestMeas n) (bestExists n)
  have eventuallyTransfer {u v : X} (huv : ActionRel (d := d) u v) : ∃ k : ℕ,
      ∀ a : Quadrant d, Rep u a → ∀ l ≥ k, ∃ b : Quadrant d,
        Rep v b ∧ key l u a = key l v b := by
    let S := (hRepFinite u).toFinset
    have hS (a : S) : Rep u a.val :=
      (Set.Finite.mem_toFinset (hRepFinite u)).mp a.property
    have h (a : S) : ∃ b : Quadrant d, Rep v b ∧ F (a.val +ᵥ u) (b +ᵥ v) :=
      hRepTransfer huv (hS a)
    choose b hb hF' using h
    have hN (a : S) : ∃ N : ℕ, ∀ l ≥ N, g (a.val +ᵥ u) l = g (b a +ᵥ v) l :=
      hF' a
    choose N hN' using hN
    refine ⟨Finset.univ.sup N, fun a ha l hl => ?_⟩
    let a' : S := ⟨a, (Set.Finite.mem_toFinset (hRepFinite u)).mpr ha⟩
    have hle : N a' ≤ l := (Finset.le_sup (Finset.mem_univ a')).trans hl
    exact ⟨b a', hb a', congrArg (embeddingReal X) (hInject (hN' a' l hle))⟩
  refine ⟨C,hC,?_⟩
  intro x y he
  obtain ⟨L,hL⟩ := eventuallyTransfer he
  obtain ⟨M,hM⟩ := eventuallyTransfer (bench_actionRel_equivalence.symm he)
  refine ⟨max L M,fun n hn => ?_⟩
  obtain ⟨b,hb,eb⟩ := hL (chooseRep n x) (hBest n x).1 n ((le_max_left _ _).trans hn)
  obtain ⟨a,ha,ea⟩ := hM (chooseRep n y) (hBest n y).1 n ((le_max_right _ _).trans hn)
  have e : key n x (chooseRep n x) = key n y (chooseRep n y) := by
    apply le_antisymm
    · rw [ea]
      exact (hBest n x).2 a ha
    · rw [eb]
      exact (hBest n y).2 b hb
  have ee := (measurableEmbedding_embeddingReal X).injective e
  change A n (chooseRep n x +ᵥ x) +ᵥ (chooseRep n x +ᵥ x) =
    A n (chooseRep n y +ᵥ y) +ᵥ (chooseRep n y +ᵥ y) at ee
  simpa only [← add_vadd] using ee

end HypersmoothCounterexamples.Comparisons
end
-- END COMPLETE MODULE ComparisonProof.BenchSynchronizedCrops

-- BEGIN COMPLETE MODULE ComparisonProof.BenchRowWalkAction
section
                                          
                                     
                                             

set_option autoImplicit false
open Function

namespace HypersmoothCounterexamples.Comparisons

/-- A measurable family of sheared row traces yields a one-map presentation
when common futures can be witnessed inside the same shear. -/
theorem synchronizedCrops_of_sheared_row_walk {X A : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace A] [MeasurableEq A] [AddAction (Quadrant 2) X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (hFree : ∀ x : X, Injective (fun a : Quadrant 2 => a +ᵥ x))
    (e : (ℕ × ℕ) →+ Quadrant 2) (hInjective : Injective e)
    (trace : X → RowWalkInput A) (hTrace : Measurable trace)
    (crop : ∀ (x : X) (p : ℕ × ℕ) (j i : ℕ),
      (trace (e p +ᵥ x)).val j i = (trace x).val (j+p.2) (i+p.1))
    (meet : ∀ x y : X, ActionRel (d := 2) x y → ∃ p q : ℕ × ℕ, e p +ᵥ x = e q +ᵥ y) :
    ∃ C : ℕ → X → Quadrant 2, (∀ n, Measurable (C n)) ∧
      ∀ x y : X, ActionRel (d := 2) x y →
        ∃ N : ℕ, ∀ n ≥ N, C n x +ᵥ x = C n y +ᵥ y := by
  let S (x : X) := e (rowWalk (trace x) 1) +ᵥ x
  have hStep : Measurable (fun x : X => e (rowWalk (trace x) 1)) :=
    (measurable_of_countable e).comp ((rowWalk_measurable 1).comp hTrace)
  have hS : Measurable S := measurable_variable_vadd hT hStep
  have iter (x : X) (n : ℕ) : S^[n] x = e (rowWalk (trace x) n) +ᵥ x := by
    induction n with
    | zero =>
      change x = e 0 +ᵥ x
      rw [map_zero, zero_vadd]
    | succ n ih =>
      rw [iterate_succ_apply', ih]
      unfold S
      rw [← add_vadd, ← map_add, ← rowWalk_next_crop (trace x)
        (trace (e (rowWalk (trace x) n) +ᵥ x)) n (crop x _)]
  have equiv (x y : X) : ActionRel (d := 2) x y ↔ IteratedFuture S x y := by
    constructor
    · intro h
      obtain ⟨p,q,hpq⟩ := meet x y h
      have hCrop (j i : ℕ) : (trace x).val (j+p.2) (i+p.1) = (trace y).val (j+q.2) (i+q.1) := by
        rw [← crop x p j i, hpq, crop y q j i]
      obtain ⟨m,n,t,hx,hy⟩ := rowWalk_aligned (trace x) (trace y) p q hCrop
      exact ⟨m,n,by rw [iter, iter, hx, hy, map_add, map_add, add_vadd, add_vadd, hpq]⟩
    · rintro ⟨m,n,h⟩
      rw [iter, iter] at h
      exact ⟨_,_,h⟩
  have aperiodic (x : X) : Injective (fun n : ℕ => S^[n] x) := by
    intro m n h
    change S^[m] x = S^[n] x at h
    rw [iter, iter] at h
    exact (rowWalk_strict (trace x)).1.injective (congrArg Prod.fst (hInjective (hFree x h)))
  obtain ⟨k,hk,hs⟩ := exists_aperiodicIterationSynchronization S hS aperiodic
  let C (n : ℕ) (x : X) := e (rowWalk (trace x) (k n x))
  have hCm (n : ℕ) : Measurable (C n) := by
    have hEval : Measurable (fun p : RowWalkInput A × ℕ => rowWalk p.1 p.2) :=
      measurable_from_prod_countable_left (fun j => rowWalk_measurable (A := A) j)
    exact (measurable_of_countable e).comp (hEval.comp (hTrace.prodMk (hk n)))
  refine ⟨C,hCm,fun x y h => ?_⟩
  obtain ⟨m,n,h⟩ := (equiv x y).mp h
  obtain ⟨N,hN⟩ := hs x y m n h
  exact ⟨N,fun j hj => by simpa only [C, ← iter] using (hN j hj).2⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchRowWalkAction

-- BEGIN COMPLETE MODULE ComparisonProof.BenchScaledCrops
section
                                         
                                  

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HypersmoothCounterexamples.Comparisons

universe u

abbrev BlockOffset {d : ℕ} (m : Quadrant d) :=
  (i : Fin d) → Fin (m i)

def blockOffsetSite {d : ℕ} {m : Quadrant d} (o : BlockOffset m) : Quadrant d :=
  fun i => (o i).val

def blockScale {d : ℕ} (m a : Quadrant d) : Quadrant d :=
  fun i => m i * a i

def blockDiv {d : ℕ} (m a : Quadrant d) : Quadrant d :=
  fun i => a i / m i

def blockMod {d : ℕ} (m : Quadrant d) (hm : ∀ i, 0 < m i) (a : Quadrant d) :
    BlockOffset m :=
  fun i => ⟨a i % m i, Nat.mod_lt _ (hm i)⟩

theorem blockScale_zero {d : ℕ} (m : Quadrant d) : blockScale m 0 = 0 := by
  funext i
  simp [blockScale]

theorem blockScale_add {d : ℕ} (m a b : Quadrant d) :
    blockScale m (a+b) = blockScale m a + blockScale m b := by
  funext i
  simp [blockScale, Nat.mul_add]

theorem block_div_mod {d : ℕ} (m : Quadrant d) (hm : ∀ i, 0 < m i) (a : Quadrant d) :
    blockScale m (blockDiv m a) + blockOffsetSite (blockMod m hm a) = a := by
  funext i
  exact Nat.div_add_mod (a i) (m i)

def ScaledActionRel {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (m : Quadrant d) (x y : X) : Prop :=
  ∃ a b : Quadrant d, blockScale m a +ᵥ x = blockScale m b +ᵥ y

/-- A rectangular submonoid sees only finitely many classes in any forward orbit. -/
theorem hypersmooth_of_scaled_crops {d : ℕ} {X : Type u}
    [MeasurableSpace X] [AddAction (Quadrant d) X]
    (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (hF : Hypersmooth (ScaledActionRel (X := X) m)) :
    Hypersmooth (ActionRel (d := d) (X := X)) := by
  classical
  obtain ⟨g,hg,hEg⟩ := bench_hypersmooth_iff_borelReducible_E1.mp hF
  apply bench_commonFuture_of_finite_orbit_refinement hT g hg
  · intro x y he
    obtain ⟨a,b,hab⟩ := (hEg x y).mpr he
    exact ⟨blockScale m a, blockScale m b, hab⟩
  · intro x
    let R : Finset (Quadrant d) := Finset.univ.image (blockOffsetSite (m := m))
    refine ⟨R, ?_⟩
    intro a
    let b := blockOffsetSite (blockMod m hm a)
    refine ⟨b, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hEg _ _).mp ?_⟩
    refine ⟨0, blockDiv m a, ?_⟩
    rw [blockScale_zero, zero_vadd, ← add_vadd, block_div_mod]

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchScaledCrops

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPlanarBlocks
section
                                       
                                       

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

abbrev BlockAlphabet {d : ℕ} (m : Quadrant d) (A : Type u) :=
  BlockOffset m → A

def blockName {d : ℕ} {A : Type u} (m : Quadrant d) (x : Quadrant d → A) :
    Quadrant d → BlockAlphabet m A :=
  fun a r => x (blockScale m a + blockOffsetSite r)

def blockDecode {d : ℕ} {A : Type u} (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (x : Quadrant d → BlockAlphabet m A) : Quadrant d → A :=
  fun a => x (blockDiv m a) (blockMod m hm a)

theorem blockDiv_attach {d : ℕ} (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (a : Quadrant d) (r : BlockOffset m) :
    blockDiv m (blockScale m a + blockOffsetSite r) = a := by
  funext i
  change (m i * a i + (r i).val) / m i = a i
  rw [Nat.mul_add_div (hm i), Nat.div_eq_of_lt (r i).isLt, add_zero]

theorem blockMod_attach {d : ℕ} (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (a : Quadrant d) (r : BlockOffset m) :
    blockMod m hm (blockScale m a + blockOffsetSite r) = r := by
  funext i
  apply Fin.ext
  change (m i * a i + (r i).val) % m i = (r i).val
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (r i).isLt]

def blockNameEquiv {d : ℕ} (A : Type u) (m : Quadrant d) (hm : ∀ i, 0 < m i) :
    (Quadrant d → A) ≃ (Quadrant d → BlockAlphabet m A) where
  toFun := blockName m
  invFun := blockDecode m hm
  left_inv x := by funext a; simp only [blockDecode, blockName, block_div_mod m hm a]
  right_inv x := by
    funext a r
    simp only [blockName, blockDecode, blockDiv_attach m hm a r, blockMod_attach m hm a r]

theorem measurable_blockName {d : ℕ} {A : Type u} [MeasurableSpace A] (m : Quadrant d) :
    Measurable (blockName (A := A) m) :=
  measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun r => measurable_pi_apply _

theorem measurable_blockDecode {d : ℕ} {A : Type u} [MeasurableSpace A]
    (m : Quadrant d) (hm : ∀ i, 0 < m i) :
    Measurable (blockDecode (A := A) m hm) :=
  measurable_pi_lambda _ fun a =>
    (measurable_pi_apply (blockMod m hm a)).comp (measurable_pi_apply (blockDiv m a))

theorem blockName_forward {d : ℕ} {A : Type u} (m a : Quadrant d) (x : Quadrant d → A) :
    blockName m (forward (blockScale m a) x) = forward a (blockName m x) := by
  funext b r
  change x (blockScale m b + blockOffsetSite r + blockScale m a) =
    x (blockScale m (b+a) + blockOffsetSite r)
  rw [blockScale_add]
  congr 1
  abel

theorem blockName_scaled_match {d : ℕ} {A : Type u} (m : Quadrant d)
    (hm : ∀ i, 0 < m i) (a b : Quadrant d) (x y : Quadrant d → A) :
    forward (blockScale m a) x = forward (blockScale m b) y ↔
      forward a (blockName m x) = forward b (blockName m y) := by
  rw [← blockName_forward, ← blockName_forward]
  exact (blockNameEquiv A m hm).injective.eq_iff.symm

def directionBlockSize {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => max 1 (h i).natAbs

theorem directionBlockSize_positive {d : ℕ} (h : Fin d → ℤ) (i : Fin d) :
    0 < directionBlockSize h i := (by decide : 0 < (1 : ℕ)).trans_le (le_max_left _ _)

def directionPositiveUnit {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => if 0 < h i then 1 else 0

def directionNegativeUnit {d : ℕ} (h : Fin d → ℤ) : Quadrant d :=
  fun i => if h i < 0 then 1 else 0

def directionUnitLag {d : ℕ} (h : Fin d → ℤ) : Fin d → ℤ :=
  cropDifference (directionPositiveUnit h) (directionNegativeUnit h)

theorem directionBlockSize_neg {d : ℕ} (h : Fin d → ℤ) :
    directionBlockSize (-h) = directionBlockSize h := by
  funext i
  simp [directionBlockSize]

theorem directionBlockScale_pos {d : ℕ} (h : Fin d → ℤ) :
    blockScale (directionBlockSize h) (directionPositiveUnit h) = periodPositivePart h := by
  funext i
  by_cases H : 0 < h i
  · have pos : 0 < (h i).natAbs := Int.natAbs_pos.mpr H.ne'
    have eq : (h i).natAbs = (h i).toNat := by omega
    simp [blockScale, directionBlockSize, directionPositiveUnit, periodPositivePart, H,
      eq, max_eq_right (show 1 ≤ (h i).toNat by omega)]
  · have eq : (h i).toNat = 0 := by omega
    simp [blockScale, directionPositiveUnit, periodPositivePart, H, eq]

theorem directionBlockScale_neg {d : ℕ} (h : Fin d → ℤ) :
    blockScale (directionBlockSize h) (directionNegativeUnit h) = periodNegativePart h := by
  rw [← directionBlockSize_neg]
  have he : directionNegativeUnit h = directionPositiveUnit (-h) := by
    funext i
    simp [directionNegativeUnit, directionPositiveUnit]
  rw [he, directionBlockScale_pos]
  rfl

theorem blockScale_cropDifference {d : ℕ} (m a b : Quadrant d) :
    cropDifference (blockScale m a) (blockScale m b) = fun i => (m i : ℤ) * cropDifference a b i := by
  funext i
  change ((m i * a i : ℕ) : ℤ) - ((m i * b i : ℕ) : ℤ) = (m i : ℤ) * ((a i : ℤ) - (b i : ℤ))
  push_cast
  ring

theorem directionUnitLag_to_lag {d : ℕ} (h : Fin d → ℤ) :
    (fun i => (directionBlockSize h i : ℤ) * directionUnitLag h i) = h := by
  unfold directionUnitLag
  rw [← blockScale_cropDifference, directionBlockScale_pos, directionBlockScale_neg,
    signedCrop_positive_negative]

theorem blockName_direction_match {d : ℕ} {A : Type u} (x y : Quadrant d → A) (h : Fin d → ℤ) :
    forward (periodPositivePart h) x = forward (periodNegativePart h) y ↔
      forward (directionPositiveUnit h) (blockName (directionBlockSize h) x) =
      forward (directionNegativeUnit h) (blockName (directionBlockSize h) y) := by
  rw [← directionBlockScale_pos h, ← directionBlockScale_neg h]
  exact blockName_scaled_match _ (directionBlockSize_positive h) _ _ _ _

theorem blockName_direction_period {d : ℕ} {A : Type u} (x : Quadrant d → A) (h : Fin d → ℤ) :
    h ∈ periodGroup x ↔ directionUnitLag h ∈ periodGroup (blockName (directionBlockSize h) x) := by
  let m := directionBlockSize h
  constructor
  · intro hp
    obtain ⟨n,hn⟩ := exists_onePeriodWorks (⟨x,hp⟩ : OnePeriodArray A h)
    let a := directionPositiveUnit h + periodDiagonal d n
    let b := directionNegativeUnit h + periodDiagonal d n
    have hAB : cropDifference a b = directionUnitLag h := by
      dsimp only [a,b]
      rw [signedCrop_add, signedCrop_same, add_zero]
      rfl
    have hLag : cropDifference (blockScale m a) (blockScale m b) = h := by
      rw [blockScale_cropDifference, hAB]
      exact directionUnitLag_to_lag h
    refine ⟨a,b,(blockName_scaled_match _ (directionBlockSize_positive h) _ _ _ _).mp ?_,hAB⟩
    funext u
    apply hn
    · intro i
      change n ≤ u i + m i * (directionPositiveUnit h i + n)
      have h := Nat.le_mul_of_pos_left (directionPositiveUnit h i + n) (show 0 < m i from directionBlockSize_positive h i)
      omega
    · intro i
      change n ≤ u i + m i * (directionNegativeUnit h i + n)
      have h := Nat.le_mul_of_pos_left (directionNegativeUnit h i + n) (show 0 < m i from directionBlockSize_positive h i)
      omega
    · rw [signedCrop_add, signedCrop_same, zero_add]
      exact hLag
  · rintro ⟨a,b,e,hAB⟩
    refine ⟨blockScale m a, blockScale m b,
      (blockName_scaled_match _ (directionBlockSize_positive h) _ _ _ _).mpr e, ?_⟩
    rw [blockScale_cropDifference, hAB]
    exact directionUnitLag_to_lag h

theorem bounded_witness_normalized_crop {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    {a b : Quadrant d} {h : Fin d → ℤ} {r : ℕ}
    (ha : ∀ i, a i ≤ r) (hab : cropDifference a b = h)
    (e : forward a x = forward b y) :
    forward (periodPositivePart h) (forward (periodDiagonal d r) x) =
      forward (periodNegativePart h) (forward (periodDiagonal d r) y) := by
  let p := periodPositivePart h + periodDiagonal d r
  let q := periodNegativePart h + periodDiagonal d r
  let v := p - a
  have hp : a ≤ p := fun i => (ha i).trans (Nat.le_add_left _ _)
  have hP : a + v = p := quadrant_add_sub_of_le hp
  have hL : cropDifference p q = cropDifference a b := by
    change cropDifference (periodPositivePart h + periodDiagonal d r)
      (periodNegativePart h + periodDiagonal d r) = _
    rw [signedCrop_add, signedCrop_same, add_zero, signedCrop_positive_negative, hab]
  have hQ : b + v = q := by
    apply add_left_cancel (a := a)
    calc
      a + (b+v) = (a+v)+b := by abel
      _ = p+b := by rw [hP]
      _ = a+q := (signedCrop_eq_iff_add _ _ _ _).mp hL
  have eq : forward p x = forward q y := by
    have e' := congrArg (forward v) e
    simpa only [quadrantForward_add, add_comm v a, add_comm v b, hP, hQ] using e'
  simpa only [quadrantForward_add] using eq

theorem bounded_witness_block_edge {d : ℕ} {A : Type u} {x y : Quadrant d → A}
    {a b : Quadrant d} {h : Fin d → ℤ} {r : ℕ}
    (ha : ∀ i, a i ≤ r) (hab : cropDifference a b = h)
    (e : forward a x = forward b y) :
    forward (directionPositiveUnit h) (blockName (directionBlockSize h) (forward (periodDiagonal d r) x)) =
      forward (directionNegativeUnit h) (blockName (directionBlockSize h) (forward (periodDiagonal d r) y)) :=
  (blockName_direction_match _ _ h).mp (bounded_witness_normalized_crop ha hab e)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPlanarBlocks

-- BEGIN COMPLETE MODULE ComparisonProof.BenchScaledSection
section
                                       

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

def scaledSectionSaturation {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (m : Quadrant d) (W : Set X) : Set X :=
  {x | ∃ r : BlockOffset m, blockOffsetSite r +ᵥ x ∈ W}

theorem measurableSet_scaledSectionSaturation {d : ℕ} {X : Type u} [MeasurableSpace X]
    [AddAction (Quadrant d) X] (m : Quadrant d)
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) {W : Set X} (hW : MeasurableSet W) :
    MeasurableSet (scaledSectionSaturation m W) := by
  simp only [scaledSectionSaturation, Set.setOf_exists]
  exact MeasurableSet.iUnion fun r => hW.preimage (hT (blockOffsetSite r))

theorem scaledSectionSaturation_invariant {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (m : Quadrant d) (hm : ∀ i, 0 < m i) (W : Set X)
    (hW : ∀ x y, ScaledActionRel m x y → (x ∈ W ↔ y ∈ W))
    {x y : X} (h : ActionRel (d := d) x y) :
    x ∈ scaledSectionSaturation m W ↔ y ∈ scaledSectionSaturation m W := by
  have dir {x y : X} (h : ActionRel (d := d) x y) :
      x ∈ scaledSectionSaturation m W → y ∈ scaledSectionSaturation m W := by
    rintro ⟨r,hr⟩
    obtain ⟨a,b,he⟩ := h
    let c := blockScale m a + blockOffsetSite r
    have hc : a ≤ c := fun i => by
      change a i ≤ m i * a i + (r i).val
      exact (Nat.le_mul_of_pos_left _ (hm i)).trans (Nat.le_add_right _ _)
    let t := c - a
    have ht : t + a = c := by rw [add_comm]; exact quadrant_add_sub_of_le hc
    let z := t+b
    let r' := blockMod m hm z
    refine ⟨r', (hW _ _ ?_).mp hr⟩
    refine ⟨a, blockDiv m z, ?_⟩
    rw [← add_vadd, ← add_vadd, block_div_mod m hm z]
    change c +ᵥ x = (t+b) +ᵥ y
    rw [← ht, add_vadd, add_vadd, he]
  exact ⟨dir h, dir (by obtain ⟨a,b,e⟩ := h; exact ⟨b,a,e.symm⟩)⟩

/-- Hypersmoothness on a scaled-invariant section extends to its ordinary saturation. -/
theorem hypersmooth_of_scaled_section {d : ℕ} {X : Type u} [MeasurableSpace X]
    [AddAction (Quadrant d) X] (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (W : Set X) (hWm : MeasurableSet W)
    (hWi : ∀ x y, ScaledActionRel m x y → (x ∈ W ↔ y ∈ W))
    (hW : Hypersmooth (fun x y : W => ScaledActionRel m x.val y.val)) :
    Hypersmooth (fun x y : scaledSectionSaturation m W => ActionRel (d := d) x.val y.val) := by
  classical
  let U := scaledSectionSaturation m W
  have hU (a : Quadrant d) (x : U) : a +ᵥ x.val ∈ U :=
    (scaledSectionSaturation_invariant m hm W hWi
      (show ActionRel (d := d) x.val (a +ᵥ x.val) from ⟨a,0,by rw [zero_vadd]⟩)).mp x.property
  letI : AddAction (Quadrant d) U := {
    vadd a x := ⟨a +ᵥ x.val,hU a x⟩
    zero_vadd x := Subtype.ext (zero_vadd _ _)
    add_vadd a b x := Subtype.ext (add_vadd _ _ _) }
  have hUAct (a : Quadrant d) : Measurable (fun x : U => a +ᵥ x) :=
    ((hT a).comp measurable_subtype_coe).subtype_mk
  have actionMatch (x y : U) :
      ActionRel (d := d) x y ↔ ActionRel (d := d) x.val y.val := by
    constructor
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,congrArg Subtype.val e⟩
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,Subtype.ext e⟩
  haveI : Nonempty (BlockOffset m) := ⟨fun i => ⟨0,hm i⟩⟩
  obtain ⟨enumerate,hEnumerate⟩ := exists_surjective_nat (BlockOffset m)
  let offset : ℕ → BlockOffset m
    | 0 => fun i => ⟨0,hm i⟩
    | n+1 => enumerate n
  have hoff : blockOffsetSite (offset 0) = (0 : Quadrant d) := rfl
  let good (n : ℕ) (x : U) := blockOffsetSite (offset n) +ᵥ x.val ∈ W
  have hg (x : U) : ∃ n, good n x := by
    obtain ⟨r,hr⟩ := x.property
    obtain ⟨n,rfl⟩ := hEnumerate r
    exact ⟨n+1,hr⟩
  let pick (x : U) := blockOffsetSite (offset (Nat.find (hg x)))
  let select (x : U) : W := ⟨pick x +ᵥ x.val, Nat.find_spec (hg x)⟩
  have selectMeas : Measurable select := by
    apply Measurable.subtype_mk
    have hM (n : ℕ) : Measurable (fun x : U => blockOffsetSite (offset n) +ᵥ x.val) :=
      (hT _).comp measurable_subtype_coe
    exact Measurable.find (f := fun n x => blockOffsetSite (offset n) +ᵥ x.val) (p := good)
      hM (fun n => hWm.preimage (hM n)) hg
  have select_eq (x : U) (hx : x.val ∈ W) : (select x).val = x.val := by
    have e : Nat.find (hg x) = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hg x)
      (show good 0 x by simpa only [good, hoff, zero_vadd] using hx))
    change blockOffsetSite (offset (Nat.find (hg x))) +ᵥ x.val = x.val
    rw [e, hoff, zero_vadd]
  obtain ⟨g,hgm,hgr⟩ := bench_hypersmooth_iff_borelReducible_E1.mp hW
  have power : Hypersmooth (ActionRel (d := d) (X := U)) := by
    apply bench_commonFuture_of_finite_orbit_refinement hUAct (g ∘ select) (hgm.comp selectMeas)
    · intro x y h
      obtain ⟨a,b,e⟩ := (hgr _ _).mpr h
      apply (actionMatch x y).mpr
      refine ⟨blockScale m a + pick x,blockScale m b + pick y,?_⟩
      simpa only [add_vadd] using e
    · intro x
      let R : Finset (Quadrant d) := Finset.univ.image (blockOffsetSite (m := m))
      refine ⟨R,fun a => ?_⟩
      let w := a +ᵥ x
      let z := pick w + a
      let b := blockOffsetSite (blockMod m hm z)
      let v := b +ᵥ x
      have same : ScaledActionRel m (select w).val v.val := by
        refine ⟨0,blockDiv m z,?_⟩
        rw [blockScale_zero, zero_vadd]
        change pick w +ᵥ (a +ᵥ x.val) = blockScale m (blockDiv m z) +ᵥ (b +ᵥ x.val)
        rw [← add_vadd, ← add_vadd, block_div_mod m hm z]
      have vW : v.val ∈ W := (hWi _ _ same).mp (select w).property
      have same' : ScaledActionRel m (select w).val (select v).val := by
        rw [select_eq v vW]
        exact same
      exact ⟨b, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hgr _ _).mp same'⟩
  exact hypersmooth_of_borelReducible ⟨id, measurable_id, fun x y => (actionMatch x y).symm⟩ power

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchScaledSection

-- BEGIN COMPLETE MODULE ComparisonProof.BenchSchneiderDirection
section
                                        
                                         
                                        

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- On the complement of an invariant hypersmooth part, the indicated directed shift admits a finite palette. -/
def UnitDirectionDichotomy (A : Type u) [MeasurableSpace A] (p q : Quadrant 2) : Prop :=
  ∃ W : Set (FreeArray 2 A), MeasurableSet W ∧
    (∀ x y, FreeShiftRel 2 A x y → (x ∈ W ↔ y ∈ W)) ∧
    Hypersmooth (fun x y : W => FreeShiftRel 2 A x.val y.val) ∧
    ∃ k : ℕ, ∃ color : ↥(Wᶜ) → Fin k, Measurable color ∧
      ∀ x y : ↥(Wᶜ), forward p x.val.val = forward q y.val.val → color x ≠ color y

theorem freeTranslates_forward {d : ℕ} {A : Type u} (a : Quadrant d)
    {x : Quadrant d → A} (h : HasFreeTranslates x) : HasFreeTranslates (forward a x) := by
  apply (periodGroup_eq_bot_iff _).mp
  rw [periodGroup_forward]
  exact (periodGroup_eq_bot_iff _).mpr h

theorem hasFreeTranslates_blockName {d : ℕ} {A : Type u} (m : Quadrant d) (hm : ∀ i, 0 < m i)
    {x : Quadrant d → A} (h : HasFreeTranslates x) : HasFreeTranslates (blockName m x) := by
  intro a b e
  have hEq := h ((blockName_scaled_match m hm a b x x).mpr e)
  funext i
  have hr := congrFun hEq i
  change m i * a i = m i * b i at hr
  exact Nat.eq_of_mul_eq_mul_left (hm i) hr

def freeBlockName {d : ℕ} {A : Type u} (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (x : FreeArray d A) : FreeArray d (BlockAlphabet m A) :=
  ⟨blockName m x.val, hasFreeTranslates_blockName m hm x.property⟩

theorem measurable_freeBlockName {d : ℕ} {A : Type u} [MeasurableSpace A]
    (m : Quadrant d) (hm : ∀ i, 0 < m i) :
    Measurable (freeBlockName (A := A) m hm) :=
  ((measurable_blockName m).comp measurable_subtype_coe).subtype_mk

theorem directionUnits_bounds {d : ℕ} (h : Fin d → ℤ) (i : Fin d) :
    directionPositiveUnit h i ≤ 1 ∧ directionNegativeUnit h i ≤ 1 ∧
      (directionPositiveUnit h i = 0 ∨ directionNegativeUnit h i = 0) := by
  unfold directionPositiveUnit directionNegativeUnit
  by_cases hp : 0 < h i
  · have hn : ¬ h i < 0 := not_lt_of_ge hp.le
    simp [hp,hn]
  · by_cases hn : h i < 0 <;> simp [hp,hn]

theorem directionUnits_ne {d : ℕ} {h : Fin d → ℤ} (hn : h ≠ 0) :
    directionPositiveUnit h ≠ directionNegativeUnit h := by
  intro he
  apply hn
  rw [← directionUnitLag_to_lag h]
  funext i
  simp [directionUnitLag,he,signedCrop_same]

/-- A unit direction decomposition lifts to every integer displacement with that sign pattern. -/
theorem lift_unitDirectionDichotomy (A : Type u) [MeasurableSpace A]
    (h : Fin 2 → ℤ)
    (hBase : UnitDirectionDichotomy (BlockAlphabet (directionBlockSize h) A)
      (directionPositiveUnit h) (directionNegativeUnit h)) :
    ∃ U : Set (FreeArray 2 A), MeasurableSet U ∧
      (∀ x y, FreeShiftRel 2 A x y → (x ∈ U ↔ y ∈ U)) ∧
      Hypersmooth (fun x y : U => FreeShiftRel 2 A x.val y.val) ∧
      ∀ r : ℕ, ∃ k : ℕ, ∃ color : ↥(Uᶜ) → Fin k, Measurable color ∧
        ∀ (x y : ↥(Uᶜ)) (a b : Quadrant 2),
          (∀ i, a i ≤ r) → cropDifference a b = h →
          forward a x.val.val = forward b y.val.val → color x ≠ color y := by
  obtain ⟨W,hWm,hWi,hWH,k,c,hc,hcProp⟩ := hBase
  let m := directionBlockSize h
  have hm := directionBlockSize_positive h
  let X := FreeArray 2 A
  let hForward (a : Quadrant 2) (x : Quadrant 2 → A) (hx : HasFreeTranslates x) :=
    freeTranslates_forward a hx
  letI : AddAction (Quadrant 2) X :=
    bench_subtypeShiftAction HasFreeTranslates hForward (AddMonoidHom.id _)
  have hT (a : Quadrant 2) : Measurable (fun x : X => a +ᵥ x) :=
    bench_subtypeShift_measurable HasFreeTranslates hForward (AddMonoidHom.id _) a
  let code := freeBlockName (A := A) m hm
  have hCode : Measurable code := measurable_freeBlockName m hm
  have scaledMatch (x y : X) :
      ScaledActionRel m x y ↔ FreeShiftRel 2 (BlockAlphabet m A) (code x) (code y) := by
    constructor
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,(blockName_scaled_match m hm a b _ _).mp (congrArg Subtype.val e)⟩
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,Subtype.ext ((blockName_scaled_match m hm a b _ _).mpr e)⟩
  have fullMatch (x y : X) : ActionRel (d := 2) x y ↔ FreeShiftRel 2 A x y :=
    bench_subtypeShift_actionRel HasFreeTranslates hForward x y
  let V : Set X := code ⁻¹' W
  let U := scaledSectionSaturation m V
  have hV : MeasurableSet V := hWm.preimage hCode
  have hVinv (x y : X) (e : ScaledActionRel m x y) : x ∈ V ↔ y ∈ V :=
    hWi _ _ ((scaledMatch x y).mp e)
  have hVHyp : Hypersmooth (fun x y : V => ScaledActionRel m x.val y.val) := by
    let g (x : V) : W := ⟨code x.val,x.property⟩
    apply hypersmooth_of_borelReducible _ hWH
    exact ⟨g,(hCode.comp measurable_subtype_coe).subtype_mk, fun x y => scaledMatch x.val y.val⟩
  have hUinv (x y : X) (e : FreeShiftRel 2 A x y) : x ∈ U ↔ y ∈ U :=
    scaledSectionSaturation_invariant m hm V hVinv ((fullMatch x y).mpr e)
  have hUHyp := hypersmooth_of_scaled_section m hm hT V hV hVinv hVHyp
  refine ⟨U, measurableSet_scaledSectionSaturation m hT hV, hUinv, ?_, ?_⟩
  · exact hypersmooth_of_borelReducible
      ⟨id,measurable_id,fun x y : U => (fullMatch x.val y.val).symm⟩ hUHyp
  · intro r
    let a := periodDiagonal 2 r
    have hGood (x : ↥(Uᶜ)) : code (a +ᵥ x.val) ∈ Wᶜ := by
      intro hW
      let zero : BlockOffset m := fun i => ⟨0,hm i⟩
      have h0 : blockOffsetSite zero = (0 : Quadrant 2) := rfl
      have hx' : a +ᵥ x.val ∈ U := by
        refine ⟨zero,?_⟩
        rw [h0,zero_vadd]
        exact hW
      have hTranslate : FreeShiftRel 2 A x.val (a +ᵥ x.val) :=
        (fullMatch _ _).mp ⟨a,0,by rw [zero_vadd]⟩
      exact x.property ((hUinv _ _ hTranslate).mpr hx')
    let g (x : ↥(Uᶜ)) : ↥(Wᶜ) := ⟨code (a +ᵥ x.val), hGood x⟩
    have hg : Measurable g :=
      (hCode.comp ((hT a).comp measurable_subtype_coe)).subtype_mk
    refine ⟨k,c ∘ g,hc.comp hg, ?_⟩
    intro x y s t hs hst e
    apply hcProp
    exact bounded_witness_block_edge hs hst e

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchSchneiderDirection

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

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPeriodSaturation
section
                                      
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def periodRationalSpan {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) : Submodule ℚ (Fin d → ℚ) :=
  Submodule.span ℚ (rationalSite '' (P : Set (Fin d → ℤ)))

theorem periodRationalSpan_to_integralMultiple {d : ℕ} (P : AddSubgroup (Fin d → ℤ))
    {x : Fin d → ℚ} (hx : x ∈ periodRationalSpan P) :
    ∃ (n : ℕ) (v : Fin d → ℤ), 0 < n ∧ v ∈ P ∧ (n : ℚ) • x = rationalSite v := by
  classical
  unfold periodRationalSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨1, v, Nat.one_pos, hv, one_smul _ _⟩
  | zero =>
    exact ⟨1, 0, Nat.one_pos, P.zero_mem, by simp [rationalSite]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,v,hm,hv,hvx⟩ := hx
    obtain ⟨n,w,hn,hw,hwy⟩ := hy
    refine ⟨m*n, n • v + m • w, Nat.mul_pos hm hn, P.add_mem (P.nsmul_mem hv n) (P.nsmul_mem hw m), ?_⟩
    funext i
    have hp := congrFun hvx i
    have hq := congrFun hwy i
    change (m : ℚ) * x i = (v i : ℚ) at hp
    change (n : ℚ) * y i = (w i : ℚ) at hq
    change (((m*n : ℕ) : ℚ)) * (x i + y i) = ((n * v i + m * w i : ℤ) : ℚ)
    push_cast
    rw [← hp, ← hq]
    ring
  | smul a x _ hx =>
    obtain ⟨m,v,hm,hv,hvx⟩ := hx
    refine ⟨a.den*m, a.num • v, Nat.mul_pos a.den_pos hm, P.zsmul_mem hv _, ?_⟩
    funext i
    have hp := congrFun hvx i
    change (m : ℚ) * x i = (v i : ℚ) at hp
    have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have hNum : (a.den : ℚ) * a = a.num := by
      have h := (eq_div_iff hd).mp a.num_div_den.symm
      rwa [mul_comm] at h
    change (((a.den*m : ℕ) : ℚ)) * (a * x i) = ((a.num * v i : ℤ) : ℚ)
    push_cast
    rw [← hp, ← hNum]
    ring

theorem periodRationalSpan_mem_iff {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) {v : Fin d → ℤ} :
    rationalSite v ∈ periodRationalSpan P ↔ ∃ n : ℕ, 0 < n ∧ n • v ∈ P := by
  constructor
  · intro hv
    obtain ⟨n,w,hn,hw,he⟩ := periodRationalSpan_to_integralMultiple P hv
    refine ⟨n, hn, ?_⟩
    have eq : n • v = w := by
      funext i
      have h := congrFun he i
      change (n : ℚ) * (v i : ℚ) = (w i : ℚ) at h
      change (n : ℤ) * v i = w i
      exact_mod_cast h
    exact eq.symm ▸ hw
  · rintro ⟨n,hn,hv⟩
    have hmem : rationalSite (n • v) ∈ periodRationalSpan P :=
      Submodule.subset_span ⟨_,hv,rfl⟩
    have hScale : rationalSite (n • v) = (n : ℚ) • rationalSite v := by
      funext i
      change ((n * v i : ℤ) : ℚ) = (n : ℚ) * (v i : ℚ)
      push_cast
      rfl
    rw [hScale] at hmem
    exact (Submodule.smul_mem_iff _ (show (n : ℚ) ≠ 0 by exact_mod_cast hn.ne')).mp hmem

theorem periodRationalSpan_monotone {d : ℕ} :
    Monotone (periodRationalSpan (d := d)) := by
  intro P Q h
  exact Submodule.span_mono (Set.image_mono h)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPeriodSaturation

-- BEGIN COMPLETE MODULE ComparisonProof.BenchObservationStrata
section
                                            

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace HypersmoothCounterexamples.Comparisons

universe u

def observationPrefix {d : ℕ} {X : Type u} (φ : ℕ → X → Quadrant d → Bool)
    (n : ℕ) (x : X) (u : Quadrant d) (i : Fin (n + 1)) : Bool := φ i.val x u

theorem measurable_observationPrefix {d : ℕ} {X : Type u} [MeasurableSpace X]
    (φ : ℕ → X → Quadrant d → Bool) (hφ : ∀ i, Measurable (φ i)) (n : ℕ) :
    Measurable (observationPrefix φ n) := by
  apply measurable_pi_lambda
  intro u
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply u).comp (hφ i.val)

theorem observationPrefix_covariant {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (φ : ℕ → X → Quadrant d → Bool)
    (hCov : ∀ i (a : Quadrant d) x, φ i (a +ᵥ x) = forward a (φ i x))
    (n : ℕ) (a : Quadrant d) (x : X) :
    observationPrefix φ n (a +ᵥ x) = forward a (observationPrefix φ n x) := by
  funext u i
  exact congrFun (hCov i.val a x) u

theorem observationPrefix_periodGroup {d : ℕ} {X : Type u}
    (φ : ℕ → X → Quadrant d → Bool) (n : ℕ) (x : X) (v : Fin d → ℤ) :
    v ∈ periodGroup (observationPrefix φ n x) ↔ ∀ i ≤ n, v ∈ periodGroup (φ i x) := by
  constructor
  · rintro ⟨a, b, he, lag⟩ i hi
    let j : Fin (n+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    refine ⟨a,b,?_,lag⟩
    funext u
    exact congrFun (congrFun he u) j
  · intro h
    let p := periodPositivePart v
    let q := periodNegativePart v
    have hv : cropDifference p q = v := signedCrop_positive_negative v
    have existsCrop (i : Fin (n+1)) : ∃ m : ℕ, ∀ t ≥ m,
        forward (p + periodDiagonal d t) (φ i.val x) = forward (q + periodDiagonal d t) (φ i.val x) :=
      period_crop_eventually (hv.symm ▸ h i.val (Nat.le_of_lt_succ i.isLt))
    choose m hm using existsCrop
    let b := Finset.univ.sup m
    refine ⟨p + periodDiagonal d b, q + periodDiagonal d b, ?_, ?_⟩
    · funext u i
      exact congrFun (hm i b (Finset.le_sup (f := m) (Finset.mem_univ i))) u
    · rw [signedCrop_add, signedCrop_same, add_zero, hv]

theorem observationPrefix_periodGroup_antitone {d : ℕ} {X : Type u}
    (φ : ℕ → X → Quadrant d → Bool) (x : X) :
    Antitone (fun n => periodGroup (observationPrefix φ n x)) := by
  intro i j h v hv
  rw [observationPrefix_periodGroup] at hv ⊢
  exact fun t ht => hv t (ht.trans h)

noncomputable def observationRank {d : ℕ} {X : Type u} (φ : ℕ → X → Quadrant d → Bool)
    (n : ℕ) (x : X) : ℕ :=
  Module.finrank ℚ (periodRationalSpan (periodGroup (observationPrefix φ n x)))

theorem measurable_observationRank {d : ℕ} {X : Type u} [MeasurableSpace X]
    (φ : ℕ → X → Quadrant d → Bool) (hφ : ∀ i, Measurable (φ i)) (n : ℕ) :
    Measurable (observationRank φ n) := by
  letI : Countable (AddSubgroup (Fin d → ℤ)) := countable_periodSubgroups d
  apply measurable_to_countable'
  intro k
  rw [show observationRank φ n ⁻¹' {k} =
      ⋃ P : AddSubgroup (Fin d → ℤ), ⋃ (_ : Module.finrank ℚ (periodRationalSpan P) = k),
        {x | periodGroup (observationPrefix φ n x) = P} by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨P, h, hP⟩
      unfold observationRank
      rw [hP, h]]
  exact MeasurableSet.iUnion fun P => MeasurableSet.iUnion fun _ =>
    (measurableSet_periodGroup_eq P).preimage (measurable_observationPrefix φ hφ n)

def observationRankStratum {d : ℕ} {X : Type u} (φ : ℕ → X → Quadrant d → Bool)
    (N : ℕ) (P : AddSubgroup (Fin d → ℤ)) : Set X :=
  {x | periodGroup (observationPrefix φ N x) = P ∧
    (∀ n : ℕ, Module.finrank ℚ (periodRationalSpan P) ≤ observationRank φ n x) ∧
    ∀ n < N, Module.finrank ℚ (periodRationalSpan P) < observationRank φ n x}

theorem measurableSet_observationRankStratum {d : ℕ} {X : Type u} [MeasurableSpace X]
    (φ : ℕ → X → Quadrant d → Bool) (hφ : ∀ i, Measurable (φ i)) (N : ℕ)
    (P : AddSubgroup (Fin d → ℤ)) : MeasurableSet (observationRankStratum φ N P) := by
  rw [show observationRankStratum φ N P =
    {x | periodGroup (observationPrefix φ N x) = P} ∩
      ((⋂ n : ℕ, {x | Module.finrank ℚ (periodRationalSpan P) ≤ observationRank φ n x}) ∩
       ⋂ n : Fin N, {x | Module.finrank ℚ (periodRationalSpan P) < observationRank φ n.val x}) by
    ext x
    simp only [observationRankStratum, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h n => h n.val n.isLt, fun h n hn => h ⟨n, hn⟩⟩]
  exact ((measurableSet_periodGroup_eq P).preimage (measurable_observationPrefix φ hφ N)).inter
    ((MeasurableSet.iInter fun n => measurableSet_le measurable_const (measurable_observationRank φ hφ n)).inter
      (MeasurableSet.iInter fun n => measurableSet_lt measurable_const (measurable_observationRank φ hφ n.val)))

theorem exists_mem_observationRankStratum {d : ℕ} {X : Type u}
    (φ : ℕ → X → Quadrant d → Bool) (x : X) :
    ∃ N P, x ∈ observationRankStratum φ N P := by
  classical
  have h : ∃ r : ℕ, ∃ i, observationRank φ i x = r := ⟨_, 0, rfl⟩
  let r := Nat.find h
  have hasRank : ∃ i, observationRank φ i x = r := Nat.find_spec h
  let N := Nat.find hasRank
  let P := periodGroup (observationPrefix φ N x)
  have hRank : Module.finrank ℚ (periodRationalSpan P) = r := Nat.find_spec hasRank
  have hLower (n : ℕ) : r ≤ observationRank φ n x := Nat.find_min' h ⟨n, rfl⟩
  refine ⟨N, P, rfl, ?_, ?_⟩
  · intro n
    rw [hRank]
    exact hLower n
  · intro n hn
    rw [hRank]
    exact lt_of_le_of_ne (hLower n) (fun he =>
      (not_le_of_gt hn) (Nat.find_min' hasRank he.symm))

theorem observationRankStratum_invariant {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (φ : ℕ → X → Quadrant d → Bool)
    (hCov : ∀ i (a : Quadrant d) x, φ i (a +ᵥ x) = forward a (φ i x))
    (N : ℕ) (P : AddSubgroup (Fin d → ℤ)) (x y : X) (hRel : ActionRel (d := d) x y) :
    x ∈ observationRankStratum φ N P ↔ y ∈ observationRankStratum φ N P := by
  obtain ⟨a,b,h⟩ := hRel
  have hf (n : ℕ) : CommonFuture (observationPrefix φ n x) (observationPrefix φ n y) :=
    ⟨a,b,by rw [← observationPrefix_covariant φ hCov, ← observationPrefix_covariant φ hCov, h]⟩
  have hP (n : ℕ) : periodGroup (observationPrefix φ n x) = periodGroup (observationPrefix φ n y) :=
    periodGroup_eq_of_commonFuture (hf n)
  have hr (n : ℕ) : observationRank φ n x = observationRank φ n y := by
    unfold observationRank
    rw [hP]
  simp only [observationRankStratum, Set.mem_setOf_eq, hP, hr]

theorem observationRankStratum_span_stable {d : ℕ} {X : Type u}
    (φ : ℕ → X → Quadrant d → Bool) {N : ℕ} {P : AddSubgroup (Fin d → ℤ)}
    {x : X} (hx : x ∈ observationRankStratum φ N P) {n : ℕ} (hN : N ≤ n) :
    periodRationalSpan (periodGroup (observationPrefix φ n x)) = periodRationalSpan P := by
  have hle : periodRationalSpan (periodGroup (observationPrefix φ n x)) ≤
    periodRationalSpan (periodGroup (observationPrefix φ N x)) :=
    periodRationalSpan_monotone (observationPrefix_periodGroup_antitone φ x hN)
  rw [show periodGroup (observationPrefix φ N x) = P from hx.1] at hle
  refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
  exact hx.2.1 n

def periodRationalSaturation {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) : AddSubgroup (Fin d → ℤ) where
  carrier := {v | rationalSite v ∈ periodRationalSpan P}
  zero_mem' := by simpa [rationalSite] using (periodRationalSpan P).zero_mem
  add_mem' := by
    intro a b ha hb
    have eq : rationalSite (a+b) = rationalSite a + rationalSite b := by funext i; exact Int.cast_add _ _
    change rationalSite (a+b) ∈ periodRationalSpan P
    rw [eq]
    exact (periodRationalSpan P).add_mem ha hb
  neg_mem' := by
    intro a ha
    have eq : rationalSite (-a) = -rationalSite a := by funext i; exact Int.cast_neg _
    change rationalSite (-a) ∈ periodRationalSpan P
    rw [eq]
    exact (periodRationalSpan P).neg_mem ha

theorem observationRankStratum_torsion {d : ℕ} {X : Type u}
    (φ : ℕ → X → Quadrant d → Bool) {N : ℕ} {P : AddSubgroup (Fin d → ℤ)}
    {x : X} (hx : x ∈ observationRankStratum φ N P) {v : Fin d → ℤ}
    (hv : v ∈ periodRationalSaturation P) (i : ℕ) :
    ∃ k : ℕ, 0 < k ∧ k • v ∈ periodGroup (φ i x) := by
  have hS := observationRankStratum_span_stable φ hx (le_max_left N i)
  have h : rationalSite v ∈ periodRationalSpan (periodGroup (observationPrefix φ (max N i) x)) := by
    rw [hS]
    exact hv
  obtain ⟨k, hk, hkv⟩ := (periodRationalSpan_mem_iff _).mp h
  exact ⟨k, hk, (observationPrefix_periodGroup φ _ x _).mp hkv i (le_max_right _ _)⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchObservationStrata

-- BEGIN COMPLETE MODULE ComparisonProof.BenchInvariantCover
section
                                       
                                             

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace HypersmoothCounterexamples.Comparisons

universe u v

/-- Countably many invariant Borel pieces can use their own classifiers. -/
theorem bench_hypersmooth_of_countable_invariant_cover {X : Type u} [MeasurableSpace X]
    {J : Type v} [Countable J] [Nonempty J]
    (E : X → X → Prop) (S : J → Set X) (hS : ∀ j, MeasurableSet (S j))
    (hCover : ∀ x, ∃ j, x ∈ S j)
    (hInv : ∀ x y, E x y → ∀ j, x ∈ S j ↔ y ∈ S j)
    (hSmooth : ∀ j, Hypersmooth (fun x y : S j => E x.val y.val)) :
    Hypersmooth E := by
  classical
  apply bench_hypersmooth_iff_borelReducible_E1.mpr
  obtain ⟨j, hj⟩ := exists_surjective_nat J
  have hC (x : X) : ∃ n, x ∈ S (j n) := by
    obtain ⟨a, ha⟩ := hCover x
    obtain ⟨n, rfl⟩ := hj a
    exact ⟨n, ha⟩
  let chosen (x : X) := Nat.find (hC x)
  choose f hf hFr using fun n => bench_hypersmooth_iff_borelReducible_E1.mp (hSmooth (j n))
  obtain ⟨code,hcode,hcodeInj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (ℕ × Cantor)
  let labeled (n : ℕ) (x : S (j n)) (k : ℕ) := code (n, f n x k)
  have labelMeas (n : ℕ) : Measurable (labeled n) := by
    apply measurable_pi_lambda
    intro k
    exact hcode.comp (measurable_const.prodMk ((measurable_pi_apply k).comp (hf n)))
  let sample (n : ℕ) (x : X) : ℕ → Cantor :=
    if h : x ∈ S (j n) then labeled n ⟨x,h⟩ else fun _ _ => false
  have sampleMeas (n : ℕ) : Measurable (sample n) :=
    Measurable.dite (labelMeas n) measurable_const (hS (j n))
  let result (x : X) := sample (chosen x) x
  refine ⟨result, Measurable.find sampleMeas (fun n => hS (j n)) hC, ?_⟩
  intro x y
  have hx : x ∈ S (j (chosen x)) := Nat.find_spec (hC x)
  have hy : y ∈ S (j (chosen y)) := Nat.find_spec (hC y)
  have form (z : X) (k : ℕ) : result z k = code (chosen z, f (chosen z) ⟨z, Nat.find_spec (hC z)⟩ k) := by
    unfold result sample
    rw [dif_pos (Nat.find_spec (hC z))]
  have same (he : E x y) : chosen x = chosen y := by
    exact le_antisymm (Nat.find_min' _ ((hInv x y he _).mpr hy))
      (Nat.find_min' _ ((hInv x y he _).mp hx))
  have hSame (eq : chosen x = chosen y) :
      E x y ↔ E1 (result x) (result y) := by
    let n := chosen x
    have hy' : y ∈ S (j n) := by
      rw [show n = chosen y from eq]
      exact hy
    have equal₀ (k : ℕ) :
        result x k = result y k ↔ f n ⟨x,hx⟩ k = f n ⟨y,hy'⟩ k := by
      rw [form, form]
      have tagEq (l m : ℕ) (e : l = m) (hl : y ∈ S (j l)) (hm : y ∈ S (j m)) :
          code (l, f l ⟨y,hl⟩ k) = code (m, f m ⟨y,hm⟩ k) := by
        subst m
        rfl
      have right := tagEq (chosen y) n eq.symm (Nat.find_spec (hC y)) hy'
      rw [right]
      constructor
      · intro h
        exact congrArg Prod.snd (hcodeInj h)
      · intro h
        exact congrArg (fun c => code (n,c)) h
    refine (hFr n ⟨x,hx⟩ ⟨y,hy'⟩).trans ?_
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨q,fun k hk => (equal₀ k).mpr (hq k hk)⟩
    · rintro ⟨q,hq⟩
      exact ⟨q,fun k hk => (equal₀ k).mp (hq k hk)⟩
  constructor
  · intro he
    exact (hSame (same he)).mp he
  · rintro ⟨n,hn⟩
    have h := hn n le_rfl
    rw [form, form] at h
    have e := congrArg Prod.fst (hcodeInj h)
    exact (hSame e).mpr ⟨n,hn⟩

theorem hypersmooth_of_observationRankStrata {d : ℕ} {X : Type u} [MeasurableSpace X]
    [AddAction (Quadrant d) X]
    (φ : ℕ → X → Quadrant d → Bool) (hφ : ∀ i, Measurable (φ i))
    (hCov : ∀ i (a : Quadrant d) x, φ i (a +ᵥ x) = forward a (φ i x))
    (h : ∀ N P, Hypersmooth (fun x y : observationRankStratum φ N P => ActionRel (d := d) x.val y.val)) :
    Hypersmooth (ActionRel (d := d) (X := X)) := by
  letI : Countable (AddSubgroup (Fin d → ℤ)) := countable_periodSubgroups d
  letI : Nonempty (AddSubgroup (Fin d → ℤ)) := ⟨⊥⟩
  let S (a : ℕ × AddSubgroup (Fin d → ℤ)) := observationRankStratum φ a.1 a.2
  apply bench_hypersmooth_of_countable_invariant_cover (ActionRel (d := d)) S
  · intro a
    exact measurableSet_observationRankStratum φ hφ a.1 a.2
  · intro x
    obtain ⟨N,P,hx⟩ := exists_mem_observationRankStratum φ x
    exact ⟨(N,P),hx⟩
  · intro x y he a
    exact observationRankStratum_invariant φ hCov a.1 a.2 x y he
  · intro a
    exact h a.1 a.2

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchInvariantCover

-- BEGIN COMPLETE MODULE ComparisonProof.BenchSchneiderAssembly
section
                                              
                                          

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- Positive and negative entries of a unit displacement are given as disjoint zero-one crops. -/
def IsUnitDirection (p q : Quadrant 2) : Prop :=
  p ≠ q ∧ ∀ i, p i ≤ 1 ∧ q i ≤ 1 ∧ (p i = 0 ∨ q i = 0)

def HasPlanarBoundedPalettes {A : Type u} [MeasurableSpace A]
    (S : Set (FreeArray 2 A)) : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∃ color : S → Fin k, Measurable color ∧
    ∀ (x y : S) (a b : Quadrant 2),
      (∀ i, a i ≤ r) → (∀ i, b i ≤ r) → a ≠ b →
      forward a x.val.val = forward b y.val.val → color x ≠ color y

/-- All integer lags are covered once their normalized directions have the unit proofs. -/
theorem assemble_unitDirectionDichotomies (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    [Finite A]
    (hBase : ∀ (B : Type u) [MeasurableSpace B] [StandardBorelSpace B] [Finite B],
      ∀ p q : Quadrant 2, IsUnitDirection p q → UnitDirectionDichotomy B p q) :
    ∃ S : Set (FreeArray 2 A), MeasurableSet S ∧
      (∀ x y, FreeShiftRel 2 A x y → (x ∈ S ↔ y ∈ S)) ∧
      HasPlanarBoundedPalettes S ∧
      (Hypersmooth (fun x y : S => FreeShiftRel 2 A x.val y.val) → Hypersmooth (FreeShiftRel 2 A)) := by
  classical
  let X := FreeArray 2 A
  let Dir := {h : Fin 2 → ℤ // h ≠ 0}
  have dirUnit (v : Dir) : IsUnitDirection (directionPositiveUnit v.val) (directionNegativeUnit v.val) :=
    ⟨directionUnits_ne v.property,directionUnits_bounds v.val⟩
  have base (v : Dir) : UnitDirectionDichotomy (BlockAlphabet (directionBlockSize v.val) A)
      (directionPositiveUnit v.val) (directionNegativeUnit v.val) :=
    hBase _ _ _ (dirUnit v)
  choose W hWm hWi hWh hColor using fun v : Dir => lift_unitDirectionDichotomy A v.val (base v)
  let S : Set X := {x | ∀ v : Dir, x ∉ W v}
  have hSm : MeasurableSet S := by
    change MeasurableSet {x : X | ∀ v : Dir, x ∉ W v}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun v => (hWm v).compl
  have hSi (x y : X) (he : FreeShiftRel 2 A x y) : x ∈ S ↔ y ∈ S :=
    forall_congr' fun v => not_congr (hWi v x y he)
  refine ⟨S,hSm,hSi,?_,?_⟩
  · intro r
    let V := {v : Dir // ∀ i, (v.val i).natAbs ≤ r}
    haveI : Finite V := by
      let enc (v : V) (i : Fin 2) : Fin (2*r+1) :=
        ⟨(v.val.val i + (r : ℤ)).toNat,by have := v.property i; omega⟩
      apply Finite.of_injective enc
      intro v w e
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have hEq := congrArg (fun f => (f i).val) e
      change (v.val.val i + (r : ℤ)).toNat = (w.val.val i + (r : ℤ)).toNat at hEq
      have := v.property i
      have := w.property i
      omega
    choose k c hc hSep using fun v : V => hColor v.val r
    let tag (v : V) (x : S) : ↥((W v.val)ᶜ) := ⟨x.val,x.property v.val⟩
    let name (x : S) (v : V) := c v (tag v x)
    letI : Fintype ((v : V) → Fin (k v)) := Fintype.ofFinite _
    let f := Fintype.equivFin ((v : V) → Fin (k v))
    refine ⟨_,f ∘ name,(measurable_of_countable f).comp (measurable_pi_lambda _ fun v =>
      (hc v).comp measurable_subtype_coe.subtype_mk),?_⟩
    intro x y a b ha hb hne he hEq
    let lag := cropDifference a b
    have bound (i : Fin 2) : (lag i).natAbs ≤ r := by
      change ((a i : ℤ) - (b i : ℤ)).natAbs ≤ r
      have := ha i
      have := hb i
      omega
    let v : V := ⟨⟨lag,cropDifference_ne_zero hne⟩,bound⟩
    exact hSep v (tag v x) (tag v y) a b ha rfl he (congrFun (f.injective hEq) v)
  · intro hS
    let U : Option Dir → Set X
      | none => S
      | some v => W v
    apply bench_hypersmooth_of_countable_invariant_cover (FreeShiftRel 2 A) U
    · intro v
      cases v with
      | none => exact hSm
      | some v => exact hWm v
    · intro x
      by_cases hx : x ∈ S
      · exact ⟨none,hx⟩
      · have h' : ¬ ∀ v : Dir, x ∉ W v := hx
        push Not at h'
        obtain ⟨v,hv⟩ := h'
        exact ⟨some v,hv⟩
    · intro x y he v
      cases v with
      | none => exact hSi x y he
      | some v => exact hWi v x y he
    · intro v
      cases v with
      | none => exact hS
      | some v => exact hWh v

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchSchneiderAssembly

-- BEGIN COMPLETE MODULE ComparisonProof.BenchScaledAlignment
section
                                         
                                             

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- Synchronized scaled crops on a section give actual synchronized ordinary crops on its saturation. -/
theorem synchronized_crops_of_scaled_section {d : ℕ} {X : Type u} [MeasurableSpace X]
    [StandardBorelSpace X] [AddAction (Quadrant d) X] (m : Quadrant d) (hm : ∀ i, 0 < m i)
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (W : Set X) (hWm : MeasurableSet W)
    (hWi : ∀ x y, ScaledActionRel m x y → (x ∈ W ↔ y ∈ W))
    (B : ℕ → W → Quadrant d) (hB : ∀ n, Measurable (B n))
    (hW : ∀ x y : W, ScaledActionRel m x.val y.val →
      ∃ N : ℕ, ∀ n ≥ N, blockScale m (B n x) +ᵥ x.val = blockScale m (B n y) +ᵥ y.val) :
    ∃ C : ℕ → scaledSectionSaturation m W → Quadrant d, (∀ n, Measurable (C n)) ∧
      ∀ x y : scaledSectionSaturation m W, ActionRel (d := d) x.val y.val →
        ∃ N : ℕ, ∀ n ≥ N, C n x +ᵥ x.val = C n y +ᵥ y.val := by
  classical
  let U := scaledSectionSaturation m W
  have hU (a : Quadrant d) (x : U) : a +ᵥ x.val ∈ U :=
    (scaledSectionSaturation_invariant m hm W hWi
      (show ActionRel (d := d) x.val (a +ᵥ x.val) from ⟨a,0,by rw [zero_vadd]⟩)).mp x.property
  letI : AddAction (Quadrant d) U := {
    vadd a x := ⟨a +ᵥ x.val,hU a x⟩
    zero_vadd x := Subtype.ext (zero_vadd _ _)
    add_vadd a b x := Subtype.ext (add_vadd _ _ _) }
  have hUAct (a : Quadrant d) : Measurable (fun x : U => a +ᵥ x) :=
    ((hT a).comp measurable_subtype_coe).subtype_mk
  have actionMatch (x y : U) :
      ActionRel (d := d) x y ↔ ActionRel (d := d) x.val y.val := by
    constructor
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,congrArg Subtype.val e⟩
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,Subtype.ext e⟩
  haveI : Nonempty (BlockOffset m) := ⟨fun i => ⟨0,hm i⟩⟩
  obtain ⟨enumerate,hEnumerate⟩ := exists_surjective_nat (BlockOffset m)
  let offset : ℕ → BlockOffset m
    | 0 => fun i => ⟨0,hm i⟩
    | n+1 => enumerate n
  have hoff : blockOffsetSite (offset 0) = (0 : Quadrant d) := rfl
  let good (n : ℕ) (x : U) := blockOffsetSite (offset n) +ᵥ x.val ∈ W
  have hg (x : U) : ∃ n, good n x := by
    obtain ⟨r,hr⟩ := x.property
    obtain ⟨n,rfl⟩ := hEnumerate r
    exact ⟨n+1,hr⟩
  let pick (x : U) := blockOffsetSite (offset (Nat.find (hg x)))
  let select (x : U) : W := ⟨pick x +ᵥ x.val, Nat.find_spec (hg x)⟩
  have selectMeas : Measurable select := by
    apply Measurable.subtype_mk
    have hM (n : ℕ) : Measurable (fun x : U => blockOffsetSite (offset n) +ᵥ x.val) :=
      (hT _).comp measurable_subtype_coe
    exact Measurable.find (f := fun n x => blockOffsetSite (offset n) +ᵥ x.val) (p := good)
      hM (fun n => hWm.preimage (hM n)) hg
  have select_eq (x : U) (hx : x.val ∈ W) : (select x).val = x.val := by
    have e : Nat.find (hg x) = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hg x)
      (show good 0 x by simpa only [good, hoff, zero_vadd] using hx))
    change blockOffsetSite (offset (Nat.find (hg x))) +ᵥ x.val = x.val
    rw [e, hoff, zero_vadd]
  letI : StandardBorelSpace U := (measurableSet_scaledSectionSaturation m hT hWm).standardBorel
  have pickMeas : Measurable pick :=
    Measurable.find (f := fun n (_ : U) => blockOffsetSite (offset n)) (p := good)
      (fun _ => measurable_const) (fun n => hWm.preimage
        ((hT (blockOffsetSite (offset n))).comp (measurable_subtype_coe (p := (· ∈ U))))) hg
  let A (n : ℕ) (x : U) := blockScale m (B n (select x)) + pick x
  have hA (n : ℕ) : Measurable (A n) :=
    (measurable_of_countable (fun t : Quadrant d × Quadrant d => blockScale m t.1 + t.2)).comp
      (((hB n).comp selectMeas).prodMk pickMeas)
  have state (n : ℕ) (x : U) : (A n x +ᵥ x).val = blockScale m (B n (select x)) +ᵥ (select x).val := by
    change (blockScale m (B n (select x)) + pick x) +ᵥ x.val =
      blockScale m (B n (select x)) +ᵥ (pick x +ᵥ x.val)
    exact add_vadd _ _ _
  have hFinite (x : U) : ∃ S : Finset (Quadrant d), ∀ a : Quadrant d,
      ∃ b ∈ S, EventualEq (fun n => A n (a +ᵥ x) +ᵥ (a +ᵥ x))
        (fun n => A n (b +ᵥ x) +ᵥ (b +ᵥ x)) := by
    let R : Finset (Quadrant d) := Finset.univ.image (blockOffsetSite (m := m))
    refine ⟨R,fun a => ?_⟩
    let w := a +ᵥ x
    let z := pick w + a
    let b := blockOffsetSite (blockMod m hm z)
    let v := b +ᵥ x
    have same : ScaledActionRel m (select w).val v.val := by
      refine ⟨0,blockDiv m z,?_⟩
      rw [blockScale_zero, zero_vadd]
      change pick w +ᵥ (a +ᵥ x.val) = blockScale m (blockDiv m z) +ᵥ (b +ᵥ x.val)
      rw [← add_vadd, ← add_vadd, block_div_mod m hm z]
    have vW : v.val ∈ W := (hWi _ _ same).mp (select w).property
    have same' : ScaledActionRel m (select w).val (select v).val := by
      rw [select_eq v vW]
      exact same
    obtain ⟨N,hN⟩ := hW (select w) (select v) same'
    refine ⟨b, Finset.mem_image_of_mem _ (Finset.mem_univ _), N,fun n hn => Subtype.ext ?_⟩
    change (A n w +ᵥ w).val = (A n v +ᵥ v).val
    rw [state,state]
    exact hN n hn
  obtain ⟨C,hC,hSync⟩ := exists_cofinalCrops_of_finite_orbit_refinement hUAct A hA hFinite
  refine ⟨C,hC,?_⟩
  intro x y he
  obtain ⟨N,hN⟩ := hSync x y ((actionMatch x y).mpr he)
  exact ⟨N,fun n hn => congrArg Subtype.val (hN n hn)⟩

end HypersmoothCounterexamples.Comparisons
end
-- END COMPLETE MODULE ComparisonProof.BenchScaledAlignment

-- BEGIN COMPLETE MODULE ComparisonProof.BenchSchneiderCropDirection
section
                                             
                                           

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

def SynchronizedCropsOn {d : ℕ} {A : Type u} [MeasurableSpace A]
    (S : Set (FreeArray d A)) : Prop :=
  ∃ C : ℕ → S → Quadrant d, (∀ n, Measurable (C n)) ∧
    ∀ x y : S, FreeShiftRel d A x.val y.val →
      ∃ N : ℕ, ∀ n ≥ N, forward (C n x) x.val.val = forward (C n y) y.val.val

def UnitDirectionCropDichotomy (A : Type u) [MeasurableSpace A] (p q : Quadrant 2) : Prop :=
  ∃ W : Set (FreeArray 2 A), MeasurableSet W ∧
    (∀ x y, FreeShiftRel 2 A x y → (x ∈ W ↔ y ∈ W)) ∧
    SynchronizedCropsOn W ∧
    ∃ k : ℕ, ∃ color : ↥(Wᶜ) → Fin k, Measurable color ∧
      ∀ x y : ↥(Wᶜ), forward p x.val.val = forward q y.val.val → color x ≠ color y

/-- A unit direction decomposition lifts to every integer displacement with that sign pattern. -/
theorem lift_unitDirectionCropDichotomy (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (h : Fin 2 → ℤ)
    (hBase : UnitDirectionCropDichotomy (BlockAlphabet (directionBlockSize h) A)
      (directionPositiveUnit h) (directionNegativeUnit h)) :
    ∃ U : Set (FreeArray 2 A), MeasurableSet U ∧
      (∀ x y, FreeShiftRel 2 A x y → (x ∈ U ↔ y ∈ U)) ∧
      SynchronizedCropsOn U ∧
      ∀ r : ℕ, ∃ k : ℕ, ∃ color : ↥(Uᶜ) → Fin k, Measurable color ∧
        ∀ (x y : ↥(Uᶜ)) (a b : Quadrant 2),
          (∀ i, a i ≤ r) → cropDifference a b = h →
          forward a x.val.val = forward b y.val.val → color x ≠ color y := by
  obtain ⟨W,hWm,hWi,hWH,k,c,hc,hcProp⟩ := hBase
  let m := directionBlockSize h
  have hm := directionBlockSize_positive h
  let X := FreeArray 2 A
  letI : StandardBorelSpace X := (measurableSet_hasFreeTranslates (A := A)).standardBorel
  let hForward (a : Quadrant 2) (x : Quadrant 2 → A) (hx : HasFreeTranslates x) :=
    freeTranslates_forward a hx
  letI : AddAction (Quadrant 2) X :=
    bench_subtypeShiftAction HasFreeTranslates hForward (AddMonoidHom.id _)
  have hT (a : Quadrant 2) : Measurable (fun x : X => a +ᵥ x) :=
    bench_subtypeShift_measurable HasFreeTranslates hForward (AddMonoidHom.id _) a
  let code := freeBlockName (A := A) m hm
  have hCode : Measurable code := measurable_freeBlockName m hm
  have scaledMatch (x y : X) :
      ScaledActionRel m x y ↔ FreeShiftRel 2 (BlockAlphabet m A) (code x) (code y) := by
    constructor
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,(blockName_scaled_match m hm a b _ _).mp (congrArg Subtype.val e)⟩
    · rintro ⟨a,b,e⟩
      exact ⟨a,b,Subtype.ext ((blockName_scaled_match m hm a b _ _).mpr e)⟩
  have fullMatch (x y : X) : ActionRel (d := 2) x y ↔ FreeShiftRel 2 A x y :=
    bench_subtypeShift_actionRel HasFreeTranslates hForward x y
  let V : Set X := code ⁻¹' W
  let U := scaledSectionSaturation m V
  have hV : MeasurableSet V := hWm.preimage hCode
  have hVinv (x y : X) (e : ScaledActionRel m x y) : x ∈ V ↔ y ∈ V :=
    hWi _ _ ((scaledMatch x y).mp e)
  let link (x : V) : W := ⟨code x.val,x.property⟩
  have linkMeas : Measurable link := (hCode.comp measurable_subtype_coe).subtype_mk
  obtain ⟨B,hB,hWB⟩ := hWH
  have hVSync (x y : V) (e : ScaledActionRel m x.val y.val) :
      ∃ N : ℕ, ∀ n ≥ N,
        blockScale m (B n (link x)) +ᵥ x.val = blockScale m (B n (link y)) +ᵥ y.val := by
    obtain ⟨N,hN⟩ := hWB (link x) (link y) ((scaledMatch _ _).mp e)
    refine ⟨N,fun n hn => Subtype.ext ?_⟩
    exact (blockName_scaled_match m hm _ _ _ _).mpr (hN n hn)
  have hUinv (x y : X) (e : FreeShiftRel 2 A x y) : x ∈ U ↔ y ∈ U :=
    scaledSectionSaturation_invariant m hm V hVinv ((fullMatch x y).mpr e)
  obtain ⟨C,hC,hSync⟩ := synchronized_crops_of_scaled_section m hm hT V hV hVinv
    (fun n x => B n (link x)) (fun n => (hB n).comp linkMeas) hVSync
  refine ⟨U, measurableSet_scaledSectionSaturation m hT hV, hUinv, ?_, ?_⟩
  · refine ⟨C,hC,?_⟩
    intro x y e
    obtain ⟨N,hN⟩ := hSync x y ((fullMatch _ _).mpr e)
    exact ⟨N,fun n hn => congrArg Subtype.val (hN n hn)⟩
  · intro r
    let a := periodDiagonal 2 r
    have hGood (x : ↥(Uᶜ)) : code (a +ᵥ x.val) ∈ Wᶜ := by
      intro hW
      let zero : BlockOffset m := fun i => ⟨0,hm i⟩
      have h0 : blockOffsetSite zero = (0 : Quadrant 2) := rfl
      have hx' : a +ᵥ x.val ∈ U := by
        refine ⟨zero,?_⟩
        rw [h0,zero_vadd]
        exact hW
      have hTranslate : FreeShiftRel 2 A x.val (a +ᵥ x.val) :=
        (fullMatch _ _).mp ⟨a,0,by rw [zero_vadd]⟩
      exact x.property ((hUinv _ _ hTranslate).mpr hx')
    let g (x : ↥(Uᶜ)) : ↥(Wᶜ) := ⟨code (a +ᵥ x.val), hGood x⟩
    have hg : Measurable g :=
      (hCode.comp ((hT a).comp measurable_subtype_coe)).subtype_mk
    refine ⟨k,c ∘ g,hc.comp hg, ?_⟩
    intro x y s t hs hst e
    apply hcProp
    exact bounded_witness_block_edge hs hst e

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchSchneiderCropDirection

-- BEGIN COMPLETE MODULE ComparisonProof.BenchHorizontalWalk
section
                                      
                                         
                                                  

set_option autoImplicit false
open Set Function

namespace HypersmoothCounterexamples.Comparisons

universe u

def axisChart : (ℕ × ℕ) →+ Quadrant 2 where
  toFun v := axisSite (0 : Fin 2) v.1 + axisSite (1 : Fin 2) v.2
  map_zero' := by funext i; fin_cases i <;> simp [axisSite]
  map_add' p q := by funext i; fin_cases i <;> simp [axisSite]

theorem axisChart_fst (v : ℕ × ℕ) : axisChart v 0 = v.1 := by simp [axisChart, axisSite]

theorem axisChart_snd (v : ℕ × ℕ) : axisChart v 1 = v.2 := by simp [axisChart, axisSite]

theorem axisChart_injective : Injective axisChart := fun x y e =>
  Prod.ext (by simpa only [axisChart_fst] using congrFun e 0)
    (by simpa only [axisChart_snd] using congrFun e 1)

theorem axisChart_surjective : Surjective axisChart := fun a =>
  ⟨(a 0,a 1),by funext i; fin_cases i <;> simp [axisChart_fst, axisChart_snd]⟩

private theorem horizontal_row_unbounded {A : Type u} (x : FreeArray 2 A) :
    RowEndsUnbounded (horizontalRow x.val) := by
  classical
  by_contra h
  unfold RowEndsUnbounded at h
  push Not at h
  obtain ⟨a,b,h⟩ := h
  let t := axisChart (a,b+1)
  let p := axisSite (0 : Fin 2) 1
  have he : forward t x.val = forward (t+p) x.val := by
    funext z
    have hrow := h (z 1+b+1) (by omega) (z 0+a) (Nat.le_add_left _ _)
    have hr₁ : z + t = axisSite 0 (z 0+a) + axisSite 1 (z 1+b+1) := by
      funext i
      fin_cases i <;> simp [t, axisSite, axisChart, Nat.add_assoc]
    have hr₂ : z + (t+p) = axisSite 0 (z 0+a+1) + axisSite 1 (z 1+b+1) := by
      funext i
      fin_cases i <;> simp [t, p, axisSite, axisChart, Nat.add_assoc]
    simpa only [forward, hr₁, hr₂, horizontalRow] using hrow
  have hn := congrFun (x.property he) 0
  simp [p,axisSite] at hn

private def HorizontalWalkDomain {A : Type u} (x : Quadrant 2 → A) : Prop :=
  HasFreeTranslates x ∧ RowsAdmitWalk (horizontalRow x)

private theorem horizontalWalkDomain_measurable {A : Type u} [MeasurableSpace A]
    [StandardBorelSpace A] : MeasurableSet {x : Quadrant 2 → A | HorizontalWalkDomain x} :=
  measurableSet_hasFreeTranslates.inter (measurableSet_rowsAdmitWalk.preimage measurable_horizontalRows)

private theorem horizontalWalkDomain_forward {A : Type u} (a : Quadrant 2)
    (x : Quadrant 2 → A) (h : HorizontalWalkDomain x) : HorizontalWalkDomain (forward a x) := by
  refine ⟨freeTranslates_forward a h.1, ?_, ?_⟩
  · intro j
    obtain ⟨k,hk⟩ := h.2.1 (j+a 1)
    refine ⟨k, ?_⟩
    have e : horizontalRow (forward a x) j = fun i => horizontalRow x (j+a 1) (i+a 0) :=
      funext (horizontalRow_forward x a j)
    rw [e]
    exact (stableRowFrom_shift _ _ _).mpr (stableRowFrom_mono (Nat.le_add_right _ _) hk)
  · exact horizontal_row_unbounded
      ⟨forward a x,freeTranslates_forward a h.1⟩

theorem horizontalUnitCropDichotomy (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    [Finite A] : UnitDirectionCropDichotomy A (axisSite (0 : Fin 2) 1) 0 := by
  classical
  let W : Set (FreeArray 2 A) := {x | ¬ HasHighNonconstantRows x.val}
  have hW : MeasurableSet W :=
    measurableSet_highNonconstantRows.compl.preimage measurable_subtype_coe
  have hInv (x y : FreeArray 2 A) (h : FreeShiftRel 2 A x y) : x ∈ W ↔ y ∈ W :=
    not_congr (highNonconstantRows_shiftRel h)
  refine ⟨W,hW,hInv,?_,?_⟩
  · let X := {x : Quadrant 2 → A // HorizontalWalkDomain x}
    letI : StandardBorelSpace X := horizontalWalkDomain_measurable.standardBorel
    letI : AddAction (Quadrant 2) X :=
      bench_subtypeShiftAction HorizontalWalkDomain horizontalWalkDomain_forward (AddMonoidHom.id _)
    let trace (x : X) : RowWalkInput A := ⟨horizontalRow x.val,x.property.2⟩
    have hTrace : Measurable trace :=
      (measurable_horizontalRows.comp measurable_subtype_coe).subtype_mk
    have hT (a : Quadrant 2) : Measurable (fun x : X => a +ᵥ x) :=
      bench_subtypeShift_measurable HorizontalWalkDomain horizontalWalkDomain_forward (AddMonoidHom.id _) a
    have hF (x : X) : Injective (fun a : Quadrant 2 => a +ᵥ x) :=
      fun a b h => x.property.1 (congrArg Subtype.val h)
    have hC (x : X) (p : ℕ × ℕ) (j i : ℕ) :
        (trace (axisChart p +ᵥ x)).val j i = (trace x).val (j+p.2) (i+p.1) := by
      change horizontalRow (forward (axisChart p) x.val) j i = _
      rw [horizontalRow_forward, axisChart_snd, axisChart_fst]
    have hMeet (x y : X) (h : ActionRel (d := 2) x y) :
        ∃ p q : ℕ × ℕ, axisChart p +ᵥ x = axisChart q +ᵥ y := by
      obtain ⟨a,b,h⟩ := h
      obtain ⟨p,rfl⟩ := axisChart_surjective a
      obtain ⟨q,rfl⟩ := axisChart_surjective b
      exact ⟨p,q,h⟩
    obtain ⟨c,hc,hSync⟩ := synchronizedCrops_of_sheared_row_walk hT hF axisChart axisChart_injective
      trace hTrace hC hMeet
    let ok (x : W) (b : ℕ) := ∀ j : ℕ, ∃ a, StableRowFrom (horizontalRow x.val.val (j+b+1)) a
    have hex (x : W) : ∃ b, ok x b := by
      obtain ⟨b,hb⟩ := exists_eventuallyConstantRows x.property
      refine ⟨b,fun j => ?_⟩
      obtain ⟨a,ha⟩ := hb (j+b+1) (by omega)
      exact ⟨a,stableRowFrom_iff_same.mpr ha⟩
    have hOk (b : ℕ) : MeasurableSet {x : W | ok x b} := by
      dsimp only [ok]
      simp only [setOf_forall, setOf_exists]
      exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun a =>
        (measurableSet_stableRowFrom a).preimage
          ((measurable_pi_apply (j+b+1)).comp (measurable_horizontalRows.comp
            (measurable_subtype_coe.comp measurable_subtype_coe)))
    let depth (x : W) := Nat.find (hex x)
    let start (x : W) := axisChart (0,depth x+1)
    have hStart : Measurable start :=
      (measurable_of_countable (fun b => axisChart (0,b+1))).comp (measurable_find hex hOk)
    have hP (x : W) : HorizontalWalkDomain (forward (start x) x.val.val) := by
      refine ⟨freeTranslates_forward _ x.val.property, ?_, ?_⟩
      · intro j
        obtain ⟨a,ha⟩ := Nat.find_spec (hex x) j
        refine ⟨a,?_⟩
        have e : horizontalRow (forward (start x) x.val.val) j =
            horizontalRow x.val.val (j+depth x+1) := by
          funext i
          simp only [horizontalRow_forward,start,axisChart_snd,axisChart_fst,add_zero,Nat.add_assoc]
        rw [e]
        simpa only [Nat.add_assoc] using ha
      · exact horizontal_row_unbounded ⟨_,freeTranslates_forward _ x.val.property⟩
    let G (x : W) : X := ⟨forward (start x) x.val.val,hP x⟩
    have hG : Measurable G := by
      apply Measurable.subtype_mk
      have hEval : Measurable (fun p : (Quadrant 2 → A) × Quadrant 2 => forward p.2 p.1) :=
        measurable_from_prod_countable_left (fun a : Quadrant 2 => forward_measurable (A := A) a)
      exact hEval.comp ((measurable_subtype_coe.comp measurable_subtype_coe).prodMk hStart)
    have hRel (x y : W) (h : FreeShiftRel 2 A x.val y.val) : ActionRel (d := 2) (G x) (G y) := by
      obtain ⟨a,b,hab⟩ := h
      refine ⟨a+start y,b+start x,Subtype.ext ?_⟩
      change forward (a+start y) (forward (start x) x.val.val) =
        forward (b+start x) (forward (start y) y.val.val)
      simp only [forward_add_eq]
      have hx : a+start y+start x = (start x+start y)+a := by abel
      have hy : b+start x+start y = (start x+start y)+b := by abel
      rw [hx,hy,← forward_add_eq (start x+start y) a, ← forward_add_eq (start x+start y) b,hab]
    refine ⟨fun n x => c n (G x)+start x,fun n => ((hc n).comp hG).add hStart, ?_⟩
    intro x y h
    obtain ⟨N,hN⟩ := hSync (G x) (G y) (hRel x y h)
    refine ⟨N, fun n hn => ?_⟩
    have e := congrArg Subtype.val (hN n hn)
    change forward (c n (G x)) (forward (start x) x.val.val) =
      forward (c n (G y)) (forward (start y) y.val.val) at e
    simpa only [forward_add_eq] using e
  · obtain ⟨c,hc,hProper⟩ := exists_highNonconstantRows_palette A
    let included (x : ↥(Wᶜ)) : HighNonconstantRowArray A := ⟨x.val.val,not_not.mp x.property⟩
    letI : Fintype (A × Fin 2) := Fintype.ofFinite _
    let convert := Fintype.equivFin (A × Fin 2)
    have hInc : Measurable included := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    refine ⟨_,convert ∘ c ∘ included,(measurable_of_countable convert).comp (hc.comp hInc),?_⟩
    intro x y eq hc'
    exact hProper (included x) (included y) (by simpa only [quadrantForward_zero] using eq.symm)
      (convert.injective hc')

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchHorizontalWalk

-- BEGIN COMPLETE MODULE ComparisonProof.BenchAxisPermutation
section
                                                  

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace HypersmoothCounterexamples.Comparisons

universe u

def quadrantPerm {d : ℕ} (e : Fin d ≃ Fin d) : Quadrant d ≃+ Quadrant d where
  toFun a i := a (e.symm i)
  invFun a i := a (e i)
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp
  map_add' _ _ := rfl

theorem quadrantPerm_symm {d : ℕ} (e : Fin d ≃ Fin d) :
    quadrantPerm e.symm = (quadrantPerm e).symm := by
  ext a i
  rfl

def arrayPerm {d : ℕ} (e : Fin d ≃ Fin d) (A : Type u) :
    (Quadrant d → A) ≃ (Quadrant d → A) where
  toFun x u := x ((quadrantPerm e).symm u)
  invFun x u := x (quadrantPerm e u)
  left_inv x := by funext u; simp
  right_inv x := by funext u; simp

theorem arrayPerm_symm {d : ℕ} (e : Fin d ≃ Fin d) (A : Type u) :
    arrayPerm e.symm A = (arrayPerm e A).symm := by
  apply Equiv.ext
  intro x
  funext s
  change x ((quadrantPerm e.symm).symm s) = x (quadrantPerm e s)
  rw [quadrantPerm_symm,AddEquiv.symm_symm]

theorem arrayPerm_forward {d : ℕ} {A : Type u} (e : Fin d ≃ Fin d) (a : Quadrant d) (x : Quadrant d → A) :
    arrayPerm e A (forward a x) = forward (quadrantPerm e a) (arrayPerm e A x) := by
  funext v
  change x ((quadrantPerm e).symm v + a) =
    x ((quadrantPerm e).symm (v + (quadrantPerm e) a))
  rw [map_add, AddEquiv.symm_apply_apply]

theorem measurable_arrayPerm {d : ℕ} (e : Fin d ≃ Fin d)
    (A : Type u) [MeasurableSpace A] : Measurable (arrayPerm e A) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem hasFreeTranslates_arrayPerm {d : ℕ} {A : Type u} (e : Fin d ≃ Fin d)
    {x : Quadrant d → A} (hx : HasFreeTranslates x) : HasFreeTranslates (arrayPerm e A x) := by
  intro a b h
  have hf (c : Quadrant d) :
      arrayPerm e A (forward ((quadrantPerm e).symm c) x) = forward c (arrayPerm e A x) := by
    rw [arrayPerm_forward, AddEquiv.apply_symm_apply]
  change forward a (arrayPerm e A x) = forward b (arrayPerm e A x) at h
  rw [← hf, ← hf] at h
  exact (quadrantPerm e).symm.injective (hx ((arrayPerm e A).injective h))

def freeArrayPerm {d : ℕ} {A : Type u} (e : Fin d ≃ Fin d) (x : FreeArray d A) : FreeArray d A :=
  ⟨arrayPerm e A x.val,hasFreeTranslates_arrayPerm e x.property⟩

theorem measurable_freeArrayPerm {d : ℕ} {A : Type u} [MeasurableSpace A]
    (e : Fin d ≃ Fin d) : Measurable (freeArrayPerm (A := A) e) :=
  ((measurable_arrayPerm e A).comp measurable_subtype_coe).subtype_mk

theorem freeShiftRel_arrayPerm {d : ℕ} {A : Type u} (e : Fin d ≃ Fin d)
    {x y : FreeArray d A} (h : FreeShiftRel d A x y) :
    FreeShiftRel d A (freeArrayPerm e x) (freeArrayPerm e y) := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨quadrantPerm e a,quadrantPerm e b,?_⟩
  change forward (quadrantPerm e a) (arrayPerm e A x.val) =
    forward (quadrantPerm e b) (arrayPerm e A y.val)
  rw [← arrayPerm_forward, ← arrayPerm_forward, hab]

/-- The unit-direction splitting transports through any permutation of the two axes. -/
theorem UnitDirectionCropDichotomy.permute {A : Type u} [MeasurableSpace A]
    {p q : Quadrant 2} (h : UnitDirectionCropDichotomy A p q) (e : Fin 2 ≃ Fin 2) :
    UnitDirectionCropDichotomy A (quadrantPerm e p) (quadrantPerm e q) := by
  obtain ⟨W,hWm,hWi,hWc,k,color,hColor,hEdge⟩ := h
  let X := FreeArray 2 A
  let τ := freeArrayPerm (A := A) e.symm
  let V : Set X := τ ⁻¹' W
  have hτ : Measurable τ := measurable_freeArrayPerm e.symm
  have hRel (x y : X) (hr : FreeShiftRel 2 A x y) : FreeShiftRel 2 A (τ x) (τ y) :=
    freeShiftRel_arrayPerm e.symm hr
  have hBack (x : X) : arrayPerm e A (τ x).val = x.val := by
    change arrayPerm e A (arrayPerm e.symm A x.val) = x.val
    rw [arrayPerm_symm]
    exact Equiv.apply_symm_apply _ _
  refine ⟨V,hWm.preimage hτ,fun x y he => hWi _ _ (hRel x y he),?_,k,?_,?_,?_⟩
  · obtain ⟨C,hC,hSync⟩ := hWc
    let f (x : V) : W := ⟨τ x.val,x.property⟩
    have hf : Measurable f := (hτ.comp measurable_subtype_coe).subtype_mk
    refine ⟨fun n x => quadrantPerm e (C n (f x)), fun n =>
      (measurable_of_countable (quadrantPerm e)).comp ((hC n).comp hf),?_⟩
    intro x y he
    obtain ⟨N,hN⟩ := hSync (f x) (f y) (hRel _ _ he)
    refine ⟨N,fun n hn => ?_⟩
    have h := congrArg (arrayPerm e A) (hN n hn)
    rw [arrayPerm_forward, arrayPerm_forward] at h
    change forward (quadrantPerm e (C n (f x))) (arrayPerm e A (τ x.val).val) =
      forward (quadrantPerm e (C n (f y))) (arrayPerm e A (τ y.val).val) at h
    rwa [hBack,hBack] at h
  · exact fun x => color ⟨τ x.val,x.property⟩
  · exact hColor.comp ((hτ.comp measurable_subtype_coe).subtype_mk)
  · intro x y he
    apply hEdge
    have h := congrArg (arrayPerm e.symm A) he
    rw [arrayPerm_forward, arrayPerm_forward, quadrantPerm_symm, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply] at h
    exact h

theorem axis1_unitDirectionCropDichotomy {A : Type u} [MeasurableSpace A]
    (h : UnitDirectionCropDichotomy A (Pi.single 0 1) 0) :
    UnitDirectionCropDichotomy A (Pi.single 1 1) 0 := by
  let e := Equiv.swap (0 : Fin 2) 1
  have hAxis : quadrantPerm e (Pi.single 0 1) = Pi.single 1 1 := by
    funext i
    change (Pi.single (0 : Fin 2) 1 : Quadrant 2) (e.symm i) = (Pi.single 1 1 : Quadrant 2) i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [show e.symm (0 : Fin 2) = 1 from Equiv.swap_apply_left _ _]
      simp
    · rw [show e.symm (1 : Fin 2) = 0 from Equiv.swap_apply_right _ _]
      simp
  simpa only [hAxis,map_zero] using h.permute e

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchAxisPermutation

-- BEGIN COMPLETE MODULE ComparisonProof.BenchDiagonalRows
section
                                   
                                     
                               

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

abbrev diagonalUnit : Quadrant 2 := fun _ => 1

def diagonalPoint (a b : ℕ) : Quadrant 2 := Fin.cons a (fun _ => b)

@[simp] theorem diagonalPoint_first (a b : ℕ) : diagonalPoint a b 0 = a := rfl

@[simp] theorem diagonalPoint_second (a b : ℕ) : diagonalPoint a b 1 = b := rfl

theorem diagonalPoint_eta (v : Quadrant 2) : diagonalPoint (v 0) (v 1) = v := by
  funext i
  fin_cases i <;> rfl

def diagonalShear (flip : Bool) : (ℕ × ℕ) →+ Quadrant 2 where
  toFun v := if flip then diagonalPoint (v.1+v.2) v.1 else diagonalPoint v.1 (v.1+v.2)
  map_zero' := by
    cases flip <;> funext i <;> fin_cases i <;> rfl
  map_add' := by
    intro u v
    cases flip <;> funext i <;> fin_cases i <;> simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

@[simp] theorem diagonalShear_false_apply (i j : ℕ) :
    diagonalShear false (i,j) = diagonalPoint i (i+j) := rfl

@[simp] theorem diagonalShear_true_apply (i j : ℕ) :
    diagonalShear true (i,j) = diagonalPoint (i+j) i := rfl

@[simp] theorem diagonalShear_horizontal (flip : Bool) :
    diagonalShear flip (1,0) = diagonalUnit := by
  cases flip <;> funext i <;> fin_cases i <;> rfl

def diagonalRows {A : Type u} (flip : Bool) (x : Quadrant 2 → A) : ℕ → ℕ → A :=
  fun j i => x (diagonalShear flip (i,j))

theorem measurable_diagonalRows {A : Type u} [MeasurableSpace A] (flip : Bool) :
    Measurable (diagonalRows (A := A) flip) := by
  exact measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem diagonalRows_crop {A : Type u} (flip : Bool) (x : Quadrant 2 → A) (p : ℕ × ℕ) :
    diagonalRows flip (forward (diagonalShear flip p) x) =
      fun j i => diagonalRows flip x (j+p.2) (i+p.1) := by
  funext j i
  unfold diagonalRows forward
  rw [← map_add]
  rfl

theorem diagonalRows_ray {A : Type u} (flip : Bool) (x : Quadrant 2 → A) (j : ℕ) :
    diagonalRows flip x j = alongRay x diagonalUnit (diagonalShear flip (0,j)) := by
  funext i
  unfold diagonalRows alongRay
  have he : i • diagonalUnit = diagonalShear flip (i,0) := by
    rw [← diagonalShear_horizontal flip,← map_nsmul]
    congr 1
    exact Prod.ext (by simp [nsmul_eq_mul]) (by simp [nsmul_eq_mul])
  rw [he,← map_add]
  change x (diagonalShear flip (i,j)) = x (diagonalShear flip (0+i,j+0))
  simp

theorem diagonalRows_allEventuallyConstant {A : Type u} (flip : Bool) {x : Quadrant 2 → A}
    (h : ¬HasNonconstantRay x diagonalUnit) :
    ∀ j, ∃ a, StableRowFrom (diagonalRows flip x j) a := by
  classical
  intro j
  have hn : ¬NonconstantTail (diagonalRows flip x j) := by
    rw [diagonalRows_ray]
    exact fun h' => h ⟨_,h'⟩
  unfold NonconstantTail at hn
  push Not at hn
  obtain ⟨a,ha⟩ := hn
  exact ⟨a,stableRowFrom_iff_same.mpr ha⟩

theorem exists_diagonalShear_crops (flip : Bool) (a b : Quadrant 2) :
    ∃ t : Quadrant 2, ∃ p q : ℕ × ℕ,
      diagonalShear flip p = a+t ∧ diagonalShear flip q = b+t := by
  cases flip
  · refine ⟨diagonalPoint 0 (a 0+b 0),(a 0,a 1+b 0),(b 0,b 1+a 0),?_,?_⟩
    all_goals
      funext i
      fin_cases i <;> simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  · refine ⟨diagonalPoint (a 1+b 1) 0,(a 1,a 0+b 1),(b 1,b 0+a 1),?_,?_⟩
    all_goals
      funext i
      fin_cases i <;> simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem diagonalRows_unbounded_forward {A : Type u} (flip : Bool) (x : Quadrant 2 → A)
    (a : Quadrant 2) :
    RowEndsUnbounded (diagonalRows flip (forward a x)) ↔ RowEndsUnbounded (diagonalRows flip x) := by
  obtain ⟨t,p,q,hp,hq⟩ := exists_diagonalShear_crops flip a 0
  rw [zero_add] at hq
  calc
    RowEndsUnbounded (diagonalRows flip (forward a x)) ↔
      RowEndsUnbounded (diagonalRows flip (forward (diagonalShear flip q) (forward a x))) := by
        rw [diagonalRows_crop,rowEndsUnbounded_shift]
    _ ↔ RowEndsUnbounded (diagonalRows flip (forward (diagonalShear flip p) x)) := by
      rw [forward_add_eq, hq, hp, add_comm t a]
    _ ↔ RowEndsUnbounded (diagonalRows flip x) := by
      rw [diagonalRows_crop,rowEndsUnbounded_shift]

theorem diagonalRows_unbounded_shiftRel {A : Type u} (flip : Bool) {x y : Quadrant 2 → A}
    (h : ShiftRel 2 A x y) :
    RowEndsUnbounded (diagonalRows flip x) ↔ RowEndsUnbounded (diagonalRows flip y) := by
  obtain ⟨a,b,he⟩ := h
  rw [← diagonalRows_unbounded_forward flip x a,← diagonalRows_unbounded_forward flip y b,he]

theorem rows_uniform_end_of_bounded {A : Type u} (rows : ℕ → ℕ → A)
    (hR : ∀ j, ∃ a, StableRowFrom (rows j) a) (hB : ¬ RowEndsUnbounded rows) :
    ∃ N, ∀ j, StableRowFrom (rows j) N := by
  classical
  unfold RowEndsUnbounded at hB
  push Not at hB
  obtain ⟨a,b,hab⟩ := hB
  choose U hU using hR
  let N := max a ((Finset.range (b+1)).sup U)
  refine ⟨N,fun j => ?_⟩
  by_cases hj : b<j
  · exact stableRowFrom_mono (le_max_left _ _) (hab j hj)
  · have hmem : j ∈ Finset.range (b+1) := Finset.mem_range.mpr (by omega)
    exact stableRowFrom_mono ((Finset.le_sup (f := U) hmem).trans (le_max_right _ _)) (hU j)

theorem diagonalRows_some_unbounded {A : Type u} (x : FreeArray 2 A)
    (hBad : ¬ HasNonconstantRay x.val diagonalUnit) :
    ∃ flip : Bool, RowEndsUnbounded (diagonalRows flip x.val) := by
  classical
  by_contra! hn
  obtain ⟨N0,h0⟩ := rows_uniform_end_of_bounded (diagonalRows false x.val)
    (diagonalRows_allEventuallyConstant false hBad) (hn false)
  obtain ⟨N1,h1⟩ := rows_uniform_end_of_bounded (diagonalRows true x.val)
    (diagonalRows_allEventuallyConstant true hBad) (hn true)
  let N := max N0 N1
  let a : Quadrant 2 := fun _ => N
  have he : forward a x.val = forward (a+diagonalUnit) x.val := by
    funext v
    let w := v+a
    have hww (i : Fin 2) : N≤w i := Nat.le_add_left _ _
    change x.val w = x.val (w+diagonalUnit)
    by_cases h : w 0 ≤ w 1
    · let b := w 1-w 0
      have hw : diagonalShear false (w 0,b)=w := by
        rw [diagonalShear_false_apply,Nat.add_sub_of_le h,diagonalPoint_eta]
      have hStep : diagonalShear false (w 0+1,b)=w+diagonalUnit := by
        rw [← hw,← diagonalShear_horizontal false,← map_add]
        rfl
      have hEq := h0 b (w 0) ((le_max_left _ _).trans (hww 0))
      unfold diagonalRows at hEq
      rwa [hw,hStep] at hEq
    · have h' : w 1≤w 0 := by omega
      let b := w 0-w 1
      have hw : diagonalShear true (w 1,b)=w := by
        rw [diagonalShear_true_apply,Nat.add_sub_of_le h',diagonalPoint_eta]
      have hStep : diagonalShear true (w 1+1,b)=w+diagonalUnit := by
        rw [← hw,← diagonalShear_horizontal true,← map_add]
        rfl
      have hEq := h1 b (w 1) ((le_max_right _ _).trans (hww 1))
      unfold diagonalRows at hEq
      rwa [hw,hStep] at hEq
  have hEq := congrFun (x.property he) (0 : Fin 2)
  change N = N+1 at hEq
  omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchDiagonalRows

-- BEGIN COMPLETE MODULE ComparisonProof.BenchDiagonalDomain
section
                                        
                                   
                                              
                                   

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def DiagonalWalkDomain {A : Type u} (flip : Bool) (x : Quadrant 2 → A) : Prop :=
  HasFreeTranslates x ∧ ¬HasNonconstantRay x diagonalUnit ∧
    RowEndsUnbounded (diagonalRows flip x)

abbrev DiagonalWalkArray (A : Type u) (flip : Bool) :=
  {x : Quadrant 2 → A // DiagonalWalkDomain flip x}

theorem diagonalUnit_positive : ∀ i, 0 < diagonalUnit i :=
  fun _ => Nat.zero_lt_one

theorem measurableSet_diagonalWalkDomain (A : Type u) [MeasurableSpace A] [MeasurableEq A] (flip : Bool) :
    MeasurableSet {x : Quadrant 2 → A | DiagonalWalkDomain flip x} := by
  exact measurableSet_hasFreeTranslates.inter ((measurableSet_hasNonconstantRay diagonalUnit).compl.inter
    (measurableSet_rowEndsUnbounded.preimage (measurable_diagonalRows flip)))

theorem diagonalWalkDomain_forward {A : Type u} (flip : Bool) (a : Quadrant 2) (x : Quadrant 2 → A)
    (hx : DiagonalWalkDomain flip x) : DiagonalWalkDomain flip (forward a x) :=
  ⟨freeTranslates_forward a hx.1,(hasNonconstantRay_crop x diagonalUnit a diagonalUnit_positive).not.mpr hx.2.1,
    (diagonalRows_unbounded_forward flip x a).mpr hx.2.2⟩

def diagonalWalkInput {A : Type u} (flip : Bool) (x : DiagonalWalkArray A flip) : RowWalkInput A :=
  ⟨diagonalRows flip x.val,diagonalRows_allEventuallyConstant flip x.property.2.1,x.property.2.2⟩

theorem measurable_diagonalWalkInput {A : Type u} [MeasurableSpace A] (flip : Bool) :
    Measurable (diagonalWalkInput (A := A) flip) :=
  ((measurable_diagonalRows flip).comp measurable_subtype_coe).subtype_mk

def diagonalBadSet (A : Type u) : Set (FreeArray 2 A) :=
  {x | ¬HasNonconstantRay x.val diagonalUnit}

theorem measurableSet_diagonalBadSet (A : Type u) [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet (diagonalBadSet A) :=
  (measurableSet_hasNonconstantRay diagonalUnit).compl.preimage measurable_subtype_coe

theorem diagonalBadSet_shiftRel {A : Type u} (x y : FreeArray 2 A) (hr : FreeShiftRel 2 A x y) :
    x∈diagonalBadSet A ↔ y∈diagonalBadSet A := by
  obtain ⟨a,b,h⟩ := hr
  change ¬HasNonconstantRay x.val diagonalUnit ↔ ¬HasNonconstantRay y.val diagonalUnit
  rw [← hasNonconstantRay_crop x.val diagonalUnit a diagonalUnit_positive,
    ← hasNonconstantRay_crop y.val diagonalUnit b diagonalUnit_positive,h]

theorem diagonal_unitDirection_of_hypersmooth (A : Type u)
    [MeasurableSpace A] [StandardBorelSpace A] [Finite A]
    (hH : Hypersmooth (fun x y : diagonalBadSet A => FreeShiftRel 2 A x.val y.val)) :
    UnitDirectionDichotomy A diagonalUnit 0 := by
  classical
  obtain ⟨c,hc,hProp⟩ := exists_nonconstantRay_palette A diagonalUnit
  let W := diagonalBadSet A
  let name (x : ↥(Wᶜ)) : NonconstantRayArray A diagonalUnit := ⟨x.val.val,not_not.mp x.property⟩
  have hName : Measurable name := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  letI := Fintype.ofFinite (A × Fin 2)
  let e := Fintype.equivFin (A × Fin 2)
  refine ⟨W,measurableSet_diagonalBadSet A,diagonalBadSet_shiftRel,hH,Fintype.card (A × Fin 2),
    e ∘ c ∘ name,(measurable_of_countable e).comp (hc.comp hName),?_⟩
  intro x y hEq hColor
  apply hProp (name x) (name y) _ (e.injective hColor)
  simpa [name,quadrantForward_zero] using hEq.symm

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchDiagonalDomain

-- BEGIN COMPLETE MODULE ComparisonProof.BenchDiagonalDirection
section
                                          
                                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def DiagonalSideCrops (A : Type u) [MeasurableSpace A] (b : Bool) : Prop :=
  ∃ C : ℕ → DiagonalWalkArray A b → Quadrant 2, (∀ n, Measurable (C n)) ∧
    ∀ x y : DiagonalWalkArray A b, ShiftRel 2 A x.val y.val →
      ∃ N : ℕ, ∀ n ≥ N, forward (C n x) x.val = forward (C n y) y.val

theorem diagonalBad_synchronizedCrops_of_sides (A : Type u) [MeasurableSpace A] [MeasurableEq A]
    (hSide : ∀ b, DiagonalSideCrops A b) : SynchronizedCropsOn (diagonalBadSet A) := by
  classical
  choose D hD hS using hSide
  let W := diagonalBadSet A
  let P : Set W := {x | RowEndsUnbounded (diagonalRows false x.val.val)}
  have hP : MeasurableSet P :=
    measurableSet_rowEndsUnbounded.preimage (((measurable_diagonalRows false).comp
      measurable_subtype_coe).comp measurable_subtype_coe)
  let left (x : P) : DiagonalWalkArray A false :=
    ⟨x.val.val.val,x.val.val.property,x.val.property,x.property⟩
  let right (x : ↥(Pᶜ)) : DiagonalWalkArray A true :=
    ⟨x.val.val.val,x.val.val.property,x.val.property,by
      obtain ⟨b,hb⟩ := diagonalRows_some_unbounded x.val.val x.val.property
      cases b with
      | false => exact (x.property hb).elim
      | true => exact hb⟩
  have hLeft : Measurable left := ((measurable_subtype_coe.comp measurable_subtype_coe).comp
    measurable_subtype_coe).subtype_mk
  have hRight : Measurable right := ((measurable_subtype_coe.comp measurable_subtype_coe).comp
    measurable_subtype_coe).subtype_mk
  let C (n : ℕ) (x : W) : Quadrant 2 :=
    if h : x ∈ P then D false n (left ⟨x,h⟩) else D true n (right ⟨x,h⟩)
  refine ⟨C,fun n => Measurable.dite ((hD false n).comp hLeft) ((hD true n).comp hRight) hP,?_⟩
  intro x y hr
  have hSame : x∈P ↔ y∈P := diagonalRows_unbounded_shiftRel false hr
  by_cases hX : x∈P
  · have hY := hSame.mp hX
    obtain ⟨N,hN⟩ := hS false (left ⟨x,hX⟩) (left ⟨y,hY⟩) hr
    exact ⟨N,fun n hn => by simpa only [C,dif_pos hX,dif_pos hY] using hN n hn⟩
  · have hY := mt hSame.mpr hX
    obtain ⟨N,hN⟩ := hS true (right ⟨x,hX⟩) (right ⟨y,hY⟩) hr
    exact ⟨N,fun n hn => by simpa only [C,dif_neg hX,dif_neg hY] using hN n hn⟩

theorem diagonal_unitDirectionCropDichotomy_of_sides (A : Type u)
    [MeasurableSpace A] [StandardBorelSpace A] [Finite A]
    (hSide : ∀ b, DiagonalSideCrops A b) :
    UnitDirectionCropDichotomy A diagonalUnit 0 := by
  classical
  obtain ⟨c,hc,hProp⟩ := exists_nonconstantRay_palette A diagonalUnit
  let W := diagonalBadSet A
  let name (x : ↥(Wᶜ)) : NonconstantRayArray A diagonalUnit := ⟨x.val.val,not_not.mp x.property⟩
  have hName : Measurable name := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  letI := Fintype.ofFinite (A × Fin 2)
  let e := Fintype.equivFin (A × Fin 2)
  refine ⟨W,measurableSet_diagonalBadSet A,diagonalBadSet_shiftRel,
    diagonalBad_synchronizedCrops_of_sides A hSide,Fintype.card (A × Fin 2),
    e ∘ c ∘ name,(measurable_of_countable e).comp (hc.comp hName),?_⟩
  intro x y hEq hColor
  apply hProp (name x) (name y) _ (e.injective hColor)
  simpa [name,quadrantForward_zero] using hEq.symm

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchDiagonalDirection

-- BEGIN COMPLETE MODULE ComparisonProof.BenchDiagonalEndpoint
section
                                             
                                         

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

theorem diagonalShear_injective (flip : Bool) : Function.Injective (diagonalShear flip) := by
  rintro ⟨a,b⟩ ⟨i,j⟩ he
  have h₀ := congrFun he (0:Fin 2)
  have h₁ := congrFun he (1:Fin 2)
  cases flip with
  | false =>
    simp only [diagonalShear_false_apply,diagonalPoint_first,diagonalPoint_second] at h₀ h₁
    exact Prod.ext h₀ (by omega)
  | true =>
    simp only [diagonalShear_true_apply,diagonalPoint_first,diagonalPoint_second] at h₀ h₁
    exact Prod.ext h₁ (by omega)

theorem diagonalSide_synchronizedCrops (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (flip : Bool) : DiagonalSideCrops A flip := by
  let X := DiagonalWalkArray A flip
  let pred := DiagonalWalkDomain (A := A) flip
  letI : StandardBorelSpace X := (measurableSet_diagonalWalkDomain A flip).standardBorel
  letI : AddAction (Quadrant 2) X :=
    bench_subtypeShiftAction pred (diagonalWalkDomain_forward flip) (AddMonoidHom.id _)
  have hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x) :=
    bench_subtypeShift_measurable pred (diagonalWalkDomain_forward flip) (AddMonoidHom.id _)
  have hFree (x : X) : Function.Injective (fun a : Quadrant 2 => a +ᵥ x) :=
    fun _ _ e => x.property.1 (congrArg Subtype.val e)
  let trace := diagonalWalkInput (A := A) flip
  have hTrace : Measurable trace := measurable_diagonalWalkInput flip
  let e := diagonalShear flip
  have crop (x : X) (p : ℕ × ℕ) (j i : ℕ) :
      (trace (e p +ᵥ x)).val j i = (trace x).val (j+p.2) (i+p.1) :=
    congrFun (congrFun (diagonalRows_crop flip x.val p) j) i
  have meet (x y : X) (h : ActionRel (d := 2) x y) : ∃ p q : ℕ × ℕ, e p +ᵥ x = e q +ᵥ y := by
    obtain ⟨a,b,hab⟩ := h
    have heq : forward a x.val = forward b y.val := congrArg Subtype.val hab
    obtain ⟨t,p,q,hp,hq⟩ := exists_diagonalShear_crops flip a b
    refine ⟨p,q,Subtype.ext ?_⟩
    change forward (diagonalShear flip p) x.val = forward (diagonalShear flip q) y.val
    rw [hp,hq,add_comm a t,add_comm b t,← forward_add_eq,← forward_add_eq,heq]
  obtain ⟨C,hC,hSync⟩ := synchronizedCrops_of_sheared_row_walk hT hFree e (diagonalShear_injective flip)
    trace hTrace crop meet
  refine ⟨C,hC,fun x y hr => ?_⟩
  have hAct := (bench_subtypeShift_actionRel pred (diagonalWalkDomain_forward flip) x y).mpr hr
  obtain ⟨N,hN⟩ := hSync x y hAct
  exact ⟨N,fun n hn => congrArg Subtype.val (hN n hn)⟩

theorem diagonal_unitDirectionCropDichotomy (A : Type u)
    [MeasurableSpace A] [StandardBorelSpace A] [Finite A] :
    UnitDirectionCropDichotomy A diagonalUnit 0 :=
  diagonal_unitDirectionCropDichotomy_of_sides A (diagonalSide_synchronizedCrops A)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchDiagonalEndpoint

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMixedWide
section
                                          
                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set Filter

universe u

abbrev MixedArray (A : Type u) := Quadrant 2 → A

def mixedEast : Quadrant 2 := ![1, 0]
def mixedNorth : Quadrant 2 := ![0, 1]

def mixedDefect {A : Type u} (x : MixedArray A) (p : Quadrant 2) : Prop :=
  x (p + mixedEast) ≠ x (p + mixedNorth)

/-- Beyond any fixed depth, defects eventually lie outside every bounded diagonal band. -/
def MixedWide {A : Type u} (x : MixedArray A) : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ p : Quadrant 2, K ≤ p 0 → K ≤ p 1 →
    p 0 ≤ p 1 + M → p 1 ≤ p 0 + M → ¬ mixedDefect x p

def mixedSide {A : Type u} (i : Fin 2) (x : MixedArray A) (p : Quadrant 2) : Prop :=
  p i ≤ p i.rev ∧ mixedDefect x p

def MixedCofinalSide {A : Type u} (i : Fin 2) (x : MixedArray A) : Prop :=
  ∀ N : ℕ, ∃ p : Quadrant 2, N ≤ p i ∧ mixedSide i x p

theorem measurableSet_mixedDefect {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (p : Quadrant 2) : MeasurableSet {x : MixedArray A | mixedDefect x p} := by
  change MeasurableSet ({x : MixedArray A | x (p+mixedEast) = x (p+mixedNorth)}ᶜ)
  exact (measurableSet_eq_fun
    (measurable_pi_apply (p+mixedEast) : Measurable (fun x : MixedArray A => x (p+mixedEast)))
    (measurable_pi_apply (p+mixedNorth))).compl

theorem measurableSet_mixedWide {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : MixedArray A | MixedWide x} := by
  have h : {x : MixedArray A | MixedWide x} =
      ⋂ M : ℕ, ⋃ K : ℕ, ⋂ (p : Quadrant 2), ⋂ (_ : K ≤ p 0), ⋂ (_ : K ≤ p 1),
      ⋂ (_ : p 0 ≤ p 1 + M), ⋂ (_ : p 1 ≤ p 0 + M), {x | ¬ mixedDefect x p} := by
    ext x
    simp [MixedWide]
  rw [h]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (measurableSet_mixedDefect _).compl

theorem measurableSet_mixedSide {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) (p : Quadrant 2) : MeasurableSet {x : MixedArray A | mixedSide i x p} := by
  by_cases h : p i ≤ p i.rev
  · simpa [mixedSide, h] using measurableSet_mixedDefect (A := A) p
  · simp [mixedSide, h]

theorem measurableSet_mixedCofinalSide {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) : MeasurableSet {x : MixedArray A | MixedCofinalSide i x} := by
  have h : {x : MixedArray A | MixedCofinalSide i x} =
      ⋂ N : ℕ, ⋃ p : Quadrant 2, ⋃ (_ : N ≤ p i), {x | mixedSide i x p} := by
    ext x
    simp [MixedCofinalSide]
  rw [h]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => measurableSet_mixedSide i _

theorem mixedDefect_transport {A : Type u} {x y : MixedArray A} {a b : Quadrant 2}
    (h : forward a x = forward b y) (t : Quadrant 2) :
    mixedDefect x (a+t) ↔ mixedDefect y (b+t) := by
  unfold mixedDefect
  have he := congrFun h (t+mixedEast)
  have hn := congrFun h (t+mixedNorth)
  change x ((t+mixedEast)+a) = y ((t+mixedEast)+b) at he
  change x ((t+mixedNorth)+a) = y ((t+mixedNorth)+b) at hn
  rw [show a+t+mixedEast = t+mixedEast+a by abel,
    show a+t+mixedNorth = t+mixedNorth+a by abel, he, hn,
    show b+t+mixedEast = t+mixedEast+b by abel,
    show b+t+mixedNorth = t+mixedNorth+b by abel]

theorem mixedCoord_cases (i j : Fin 2) : j = i ∨ j = i.rev := by
  fin_cases i <;> fin_cases j <;> decide

theorem mixedSide_min {A : Type u} {x : MixedArray A} {p : Quadrant 2} {i : Fin 2}
    (h : mixedSide i x p) (j : Fin 2) : p i ≤ p j := by
  rcases mixedCoord_cases i j with rfl|rfl
  · rfl
  · exact h.1

theorem mixedCoord_le_sum (p : Quadrant 2) (i : Fin 2) : p i ≤ p 0 + p 1 := by
  rcases mixedCoord_cases 0 i with h|h
  · rw [h]
    omega
  · have hi : i = 1 := h
    rw [hi]
    omega

private theorem quad_le_coord (p q : Quadrant 2) (h₀ : p 0 ≤ q 0) (h₁ : p 1 ≤ q 1) :
    p ≤ q := by
  intro i
  fin_cases i <;> assumption

theorem mixedWide_invariant {A : Type u} {x y : MixedArray A} (h : CommonFuture x y) :
    MixedWide x ↔ MixedWide y := by
  obtain ⟨a,b,hab⟩ := h
  have preserve {x y : MixedArray A} (a b : Quadrant 2) (h : forward a x = forward b y)
      (hx : MixedWide x) : MixedWide y := by
    intro M
    let L := a 0 + a 1 + b 0 + b 1
    obtain ⟨K,hK⟩ := hx (M+L)
    refine ⟨K+L,fun p hp₀ hp₁ hband₀ hband₁ hDy => ?_⟩
    let t := p-b
    have hb : b ≤ p := quad_le_coord b p (by dsimp [L] at hp₀; omega) (by dsimp [L] at hp₁; omega)
    have hpt : b+t = p := by
      funext i
      change b i + (p i - b i) = p i
      exact Nat.add_sub_of_le (hb i)
    have h := (mixedDefect_transport h t).mpr (hpt ▸ hDy)
    apply hK (a+t) _ _ _ _ h
    all_goals
      first | change K ≤ a 0 + (p 0 - b 0) | change K ≤ a 1 + (p 1 - b 1) |
        change a 0 + (p 0 - b 0) ≤ a 1 + (p 1 - b 1) + (M+L) |
        change a 1 + (p 1 - b 1) ≤ a 0 + (p 0 - b 0) + (M+L)
      dsimp [L] at *
      omega
  exact ⟨preserve a b hab, preserve b a hab.symm⟩

theorem mixedSide_transport_eventually {A : Type u} {x y : MixedArray A} {a b : Quadrant 2}
    (h : forward a x = forward b y) (hx : MixedWide x) (i : Fin 2) :
    ∃ K : ℕ, ∀ t : Quadrant 2, (∀ j, K ≤ t j) →
      (mixedSide i x (a+t) ↔ mixedSide i y (b+t)) := by
  let L := a 0 + a 1 + b 0 + b 1
  obtain ⟨K,hK⟩ := hx L
  refine ⟨K,fun t ht => ?_⟩
  have hdef := mixedDefect_transport h t
  have h₀ : K ≤ (a+t) 0 := by have := ht 0; change K ≤ a 0+t 0; omega
  have h₁ : K ≤ (a+t) 1 := by have := ht 1; change K ≤ a 1+t 1; omega
  have hdir : mixedDefect x (a+t) → ((a+t) i ≤ (a+t) i.rev ↔ (b+t) i ≤ (b+t) i.rev) := by
    intro hd
    have hb := not_and_or.mp (fun he : (a+t) 0 ≤ (a+t) 1 + L ∧ (a+t) 1 ≤ (a+t) 0 + L =>
      hK (a+t) h₀ h₁ he.1 he.2 hd)
    change (¬ (a 0+t 0 ≤ a 1+t 1+L)) ∨ (¬ (a 1+t 1 ≤ a 0+t 0+L)) at hb
    dsimp [L] at hb
    fin_cases i
    · change (a 0+t 0 ≤ a 1+t 1 ↔ b 0+t 0 ≤ b 1+t 1)
      omega
    · change (a 1+t 1 ≤ a 0+t 0 ↔ b 1+t 1 ≤ b 0+t 0)
      omega
  exact ⟨fun hp => ⟨(hdir hp.2).mp hp.1, hdef.mp hp.2⟩,
    fun hp => ⟨(hdir (hdef.mpr hp.2)).mpr hp.1, hdef.mpr hp.2⟩⟩

theorem mixedCofinalSide_invariant {A : Type u} {x y : MixedArray A} (h : CommonFuture x y)
    (hx : MixedWide x) (i : Fin 2) :
    MixedCofinalSide i x ↔ MixedCofinalSide i y := by
  obtain ⟨a,b,hab⟩ := h
  have preserve {x y : MixedArray A} (a b : Quadrant 2) (h : forward a x = forward b y)
      (hw : MixedWide x) (hc : MixedCofinalSide i x) : MixedCofinalSide i y := by
    intro N
    obtain ⟨K,hK⟩ := mixedSide_transport_eventually h hw i
    obtain ⟨p,hp,hps⟩ := hc (K+N+a 0+a 1)
    have hbig (j : Fin 2) : K+N+a j ≤ p j := by
      have hj := hp.trans (mixedSide_min hps j)
      have hra := mixedCoord_le_sum a j
      omega
    have ha : a ≤ p := fun j => (Nat.le_add_left _ _).trans (hbig j)
    let t := p-a
    have hpt : a+t = p := by
      funext j
      change a j + (p j - a j) = p j
      exact Nat.add_sub_of_le (ha j)
    have ht (j : Fin 2) : K+N ≤ t j := by
      change K+N ≤ p j-a j
      have := hbig j
      omega
    refine ⟨b+t,?_,(hK t (fun j => (Nat.le_add_right _ _).trans (ht j))).mp (hpt ▸ hps)⟩
    have hi := ht i
    change N ≤ b i+t i
    omega
  exact ⟨preserve a b hab hx, preserve b a hab.symm
    ((mixedWide_invariant ⟨a,b,hab⟩).mp hx)⟩

theorem exists_mixedCofinalSide_of_free {A : Type u} (x : MixedArray A)
    (hx : HasFreeTranslates x) : ∃ i, MixedCofinalSide i x := by
  by_contra he
  push Not at he
  have hx₀ := he 0
  have hx₁ := he 1
  unfold MixedCofinalSide at hx₀ hx₁
  push Not at hx₀ hx₁
  obtain ⟨N,hN⟩ := hx₀
  obtain ⟨M,hM⟩ := hx₁
  let s : Quadrant 2 := fun _ => max N M
  have hs (p : Quadrant 2) : ¬ mixedDefect x (s+p) := by
    intro hd
    by_cases h : (s+p) 0 ≤ (s+p) 1
    · exact hN _ ((le_max_left N M).trans (Nat.le_add_right _ _)) ⟨h,hd⟩
    · exact hM _ ((le_max_right N M).trans (Nat.le_add_right _ _)) ⟨by
        change (s+p) 1 ≤ (s+p) 0
        omega,hd⟩
  have heq : forward (s+mixedEast) x = forward (s+mixedNorth) x := by
    funext p
    change x (p+(s+mixedEast)) = x (p+(s+mixedNorth))
    have hh := not_ne_iff.mp (hs p)
    unfold mixedDefect at hh
    simpa [add_comm, add_left_comm] using hh
  have hcis := congrFun (hx heq) (0 : Fin 2)
  change (max N M)+1 = (max N M)+0 at hcis
  omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMixedWide

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMixedRadius
section
                                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set Function

universe u

def mixedSite (i j : ℕ) : Quadrant 2 := ![i,j]

@[simp] theorem mixedSite_zero_coord (i j : ℕ) : mixedSite i j 0 = i := rfl
@[simp] theorem mixedSite_one_coord (i j : ℕ) : mixedSite i j 1 = j := rfl

theorem mixedSite_add (i j k l : ℕ) : mixedSite i j + mixedSite k l = mixedSite (i+k) (j+l) := by
  funext v
  fin_cases v <;> rfl

theorem mixedSite_reconstruct (p : Quadrant 2) : mixedSite (p 0) (p 1) = p := by
  funext i
  fin_cases i <;> rfl

def mixedCrop {A : Type u} (p : Quadrant 2) (x : FreeArray 2 A) : FreeArray 2 A :=
  ⟨forward p x.val, fun a b h => by
    have hh : forward (a+p) x.val = forward (b+p) x.val :=
      (quadrantForward_add a p x.val).symm.trans (h.trans (quadrantForward_add b p x.val))
    exact add_right_cancel (x.property hh)⟩

theorem measurable_mixedCrop {A : Type u} [MeasurableSpace A] (p : Quadrant 2) :
    Measurable (mixedCrop p : FreeArray 2 A → FreeArray 2 A) :=
  ((measurable_quadrantForward p).comp measurable_subtype_coe).subtype_mk

theorem mixedCrop_add {A : Type u} (a b : Quadrant 2) (x : FreeArray 2 A) :
    mixedCrop a (mixedCrop b x) = mixedCrop (a+b) x :=
  Subtype.ext (quadrantForward_add a b x.val)

@[simp] theorem mixedCrop_zero {A : Type u} (x : FreeArray 2 A) : mixedCrop 0 x = x :=
  Subtype.ext (quadrantForward_zero x.val)

theorem mixedDefect_crop {A : Type u} (x : FreeArray 2 A) (p q : Quadrant 2) :
    mixedDefect (mixedCrop p x).val q ↔ mixedDefect x.val (p+q) := by
  unfold mixedDefect
  change (x.val (q+mixedEast+p) ≠ x.val (q+mixedNorth+p)) ↔
    (x.val (p+q+mixedEast) ≠ x.val (p+q+mixedNorth))
  rw [show q+mixedEast+p = p+q+mixedEast by abel,
    show q+mixedNorth+p = p+q+mixedNorth by abel]

private theorem exists_mixedDefect {A : Type u} (x : FreeArray 2 A) :
    ∃ n : ℕ, ∃ p : Quadrant 2, p 0 + p 1 = n ∧ mixedDefect x.val p := by
  by_contra! h
  have he : forward mixedEast x.val = forward mixedNorth x.val := by
    funext p
    exact not_ne_iff.mp (fun hp => h (p 0+p 1) p rfl hp)
  have ha := congrFun (x.property he) (0 : Fin 2)
  change 1 = 0 at ha
  omega

noncomputable def mixedRadius {A : Type u} (x : FreeArray 2 A) : ℕ := by
  classical
  exact Nat.find (exists_mixedDefect x)

theorem mixedRadius_spec {A : Type u} (x : FreeArray 2 A) :
    ∃ p : Quadrant 2, p 0+p 1 = mixedRadius x ∧ mixedDefect x.val p := by
  classical
  exact Nat.find_spec (exists_mixedDefect x)

theorem mixedRadius_le {A : Type u} {x : FreeArray 2 A} {p : Quadrant 2}
    (h : mixedDefect x.val p) : mixedRadius x ≤ p 0+p 1 := by
  classical
  exact Nat.find_min' (exists_mixedDefect x) ⟨p,rfl,h⟩

theorem measurable_mixedRadius {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedRadius : FreeArray 2 A → ℕ) := by
  classical
  refine Measurable.find (f := fun n (_ : FreeArray 2 A) => n)
    (fun _ => measurable_const) ?_ exists_mixedDefect
  intro n
  rw [show {x : FreeArray 2 A | ∃ p : Quadrant 2, p 0+p 1=n ∧ mixedDefect x.val p} =
    ⋃ (p : Quadrant 2) (_ : p 0+p 1=n), Subtype.val ⁻¹' {x | mixedDefect x p} by
      ext x; simp]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    (measurableSet_mixedDefect p).preimage measurable_subtype_coe

theorem mixedRadius_le_crop {A : Type u} (x : FreeArray 2 A) (p : Quadrant 2) :
    mixedRadius x ≤ mixedRadius (mixedCrop p x) + p 0 + p 1 := by
  obtain ⟨q,hq,hD⟩ := mixedRadius_spec (mixedCrop p x)
  have h := mixedRadius_le ((mixedDefect_crop x p q).mp hD)
  change mixedRadius x ≤ (p 0 + q 0) + (p 1 + q 1) at h
  omega

theorem mixedRadius_diag_escapes {A : Type u} (x : FreeArray 2 A)
    (h : ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M < mixedRadius (mixedCrop (mixedSite k k) x)) :
    MixedWide x.val := by
  intro M
  obtain ⟨K,hK⟩ := h M
  refine ⟨K,fun p hp₀ hp₁ hg₀ hg₁ hDef => ?_⟩
  let k := min (p 0) (p 1)
  let q := mixedSite (p 0-k) (p 1-k)
  have hk : K ≤ k := le_min hp₀ hp₁
  have hP : mixedSite k k + q = p := by
    unfold q
    rw [mixedSite_add,Nat.add_sub_of_le (min_le_left _ _),
      Nat.add_sub_of_le (min_le_right _ _),mixedSite_reconstruct]
  have he := hK k hk
  have hr := mixedRadius_le ((mixedDefect_crop x (mixedSite k k) q).mpr (hP ▸ hDef))
  change mixedRadius (mixedCrop (mixedSite k k) x) ≤ (p 0-k)+(p 1-k) at hr
  dsimp only [k] at he hr
  omega

def MixedLeft {A : Type u} (x : FreeArray 2 A) : Prop :=
  2 ≤ mixedRadius x ∧ ∀ p, p 0+p 1 = mixedRadius x → mixedDefect x.val p → p 0 = 0

theorem measurableSet_mixedLeft {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : FreeArray 2 A | MixedLeft x} := by
  have h : {x : FreeArray 2 A | MixedLeft x} =
    {x | 2 ≤ mixedRadius x} ∩ ⋂ (p : Quadrant 2) (_ : p 0 ≠ 0),
      ({x | p 0+p 1 = mixedRadius x} ∩ Subtype.val ⁻¹' {x | mixedDefect x p})ᶜ := by
    ext x
    simp only [MixedLeft,mem_setOf_eq,mem_inter_iff,mem_iInter,mem_compl_iff,mem_preimage]
    exact and_congr_right fun _ => ⟨fun hx p hp hh => hp (hx p hh.1 hh.2),
      fun hx p hr hd => not_not.mp fun hp => hx p hp ⟨hr,hd⟩⟩
  rw [h]
  refine (measurableSet_le measurable_const measurable_mixedRadius).inter ?_
  exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
    ((measurableSet_eq_fun measurable_const measurable_mixedRadius).inter
      ((measurableSet_mixedDefect p).preimage measurable_subtype_coe)).compl

theorem mixedLeft_boundary {A : Type u} {x : FreeArray 2 A} (h : MixedLeft x) :
    mixedDefect x.val (mixedSite 0 (mixedRadius x)) := by
  obtain ⟨p,hr,hd⟩ := mixedRadius_spec x
  have hp₀ := h.2 p hr hd
  have hp₁ : p 1 = mixedRadius x := by omega
  simpa only [← hp₀,← hp₁,mixedSite_reconstruct] using hd

theorem mixedLeft_crop_north {A : Type u} {x : FreeArray 2 A} (h : MixedLeft x)
    {k : ℕ} (hk : k ≤ mixedRadius x) :
    mixedRadius (mixedCrop (mixedSite 0 k) x) = mixedRadius x-k ∧
    (MixedLeft (mixedCrop (mixedSite 0 k) x) ↔ k+2 ≤ mixedRadius x) := by
  let y := mixedCrop (mixedSite 0 k) x
  let q := mixedSite 0 (mixedRadius x-k)
  have hq : mixedDefect y.val q := (mixedDefect_crop x _ q).mpr (by
    rw [show mixedSite 0 k+q = mixedSite 0 (mixedRadius x) by
      unfold q; rw [mixedSite_add,zero_add,Nat.add_sub_of_le hk]]
    exact mixedLeft_boundary h)
  have hl := mixedRadius_le_crop x (mixedSite 0 k)
  have hu := mixedRadius_le hq
  change mixedRadius x ≤ mixedRadius y+0+k at hl
  change mixedRadius y ≤ 0+(mixedRadius x-k) at hu
  have he : mixedRadius y = mixedRadius x-k := by omega
  change mixedRadius y = mixedRadius x-k ∧ (MixedLeft y ↔ k+2 ≤ mixedRadius x)
  refine ⟨he,⟨fun hY => by have h := hY.1; omega,fun hY => ⟨by omega,?_⟩⟩⟩
  intro p hp hd
  have h := h.2 (mixedSite 0 k+p) (by
    change 0+p 0+(k+p 1) = mixedRadius x
    omega) ((mixedDefect_crop x _ p).mp hd)
  change 0+p 0 = 0 at h
  simpa only [zero_add] using h

theorem mixedLeft_east_radius_ge {A : Type u} {x : FreeArray 2 A} (h : MixedLeft x) :
    mixedRadius x ≤ mixedRadius (mixedCrop mixedEast x) := by
  obtain ⟨q,hq,hD⟩ := mixedRadius_spec (mixedCrop mixedEast x)
  have hd := (mixedDefect_crop x mixedEast q).mp hD
  have hl := mixedRadius_le hd
  change mixedRadius x ≤ 1+q 0+(0+q 1) at hl
  by_contra! hb
  have he : (mixedEast+q) 0+(mixedEast+q) 1 = mixedRadius x := by
    change 1+q 0+(0+q 1) = mixedRadius x
    omega
  have hh := h.2 _ he hd
  change 1+q 0=0 at hh
  omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMixedRadius

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMixedScheduler
section
                                       

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function Set

universe u

def mixedHorizontal {A : Type u} (n : ℕ) (x : FreeArray 2 A) := mixedCrop (mixedSite n 0) x
def mixedVertical {A : Type u} (n : ℕ) (x : FreeArray 2 A) := mixedCrop (mixedSite 0 n) x
def mixedDiagonal {A : Type u} (n : ℕ) (x : FreeArray 2 A) := mixedCrop (mixedSite n n) x

@[simp] theorem mixedHorizontal_zero {A : Type u} (x : FreeArray 2 A) : mixedHorizontal 0 x = x := by
  unfold mixedHorizontal
  rw [show mixedSite 0 0 = 0 by funext i; fin_cases i <;> rfl, mixedCrop_zero]

theorem mixedHorizontal_succ {A : Type u} (n : ℕ) (x : FreeArray 2 A) :
    mixedHorizontal (n+1) x = mixedHorizontal 1 (mixedHorizontal n x) := by
  unfold mixedHorizontal
  rw [mixedCrop_add,mixedSite_add,Nat.add_comm 1 n]

theorem mixedVertical_two {A : Type u} (x : FreeArray 2 A) :
    mixedVertical 1 (mixedVertical 1 x) = mixedVertical 2 x := by
  unfold mixedVertical
  rw [mixedCrop_add,mixedSite_add]

theorem mixedDiagonal_one {A : Type u} (x : FreeArray 2 A) :
    mixedDiagonal 1 x = mixedVertical 1 (mixedHorizontal 1 x) := by
  unfold mixedDiagonal mixedVertical mixedHorizontal
  rw [mixedCrop_add,mixedSite_add]

theorem mixedDiag_vert_comm {A : Type u} (x : FreeArray 2 A) :
    mixedDiagonal 1 (mixedVertical 1 x) = mixedVertical 1 (mixedDiagonal 1 x) := by
  unfold mixedDiagonal mixedVertical
  rw [mixedCrop_add,mixedCrop_add,mixedSite_add,mixedSite_add]

/-- A left-edge defect with a large upward change after a diagonal crop. -/
def MixedBad {A : Type u} (x : FreeArray 2 A) : Prop :=
  MixedLeft x ∧ MixedLeft (mixedDiagonal 1 x) ∧
    mixedRadius x+2 ≤ mixedRadius (mixedDiagonal 1 x)

def MixedBridge {A : Type u} (x : FreeArray 2 A) : Prop :=
  ¬ MixedBad x ∧ MixedBad (mixedVertical 1 x) ∧
    mixedRadius x+2 ≤ mixedRadius (mixedDiagonal 1 x)

def MixedLive {A : Type u} (x : FreeArray 2 A) : Prop := MixedBad x ∨ MixedBridge x

theorem measurableSet_mixedBad {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : FreeArray 2 A | MixedBad x} := by
  have hD : Measurable (mixedDiagonal 1 : FreeArray 2 A → FreeArray 2 A) := measurable_mixedCrop _
  have hm : Measurable (fun x : FreeArray 2 A => mixedRadius x + 2) :=
    (measurable_of_countable (fun n : ℕ => n+2)).comp measurable_mixedRadius
  exact measurableSet_mixedLeft.inter ((measurableSet_mixedLeft.preimage hD).inter
    (measurableSet_le hm (measurable_mixedRadius.comp hD)))

theorem measurableSet_mixedBridge {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : FreeArray 2 A | MixedBridge x} := by
  have hD : Measurable (mixedDiagonal 1 : FreeArray 2 A → FreeArray 2 A) := measurable_mixedCrop _
  have hm : Measurable (fun x : FreeArray 2 A => mixedRadius x + 2) :=
    (measurable_of_countable (fun n : ℕ => n+2)).comp measurable_mixedRadius
  exact measurableSet_mixedBad.compl.inter
    ((measurableSet_mixedBad.preimage (measurable_mixedCrop (mixedSite 0 1))).inter
      (measurableSet_le hm (measurable_mixedRadius.comp hD)))

theorem measurableSet_mixedLive {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : FreeArray 2 A | MixedLive x} :=
  measurableSet_mixedBad.union measurableSet_mixedBridge

noncomputable def mixedSigma {A : Type u} (x : FreeArray 2 A) : FreeArray 2 A := by
  classical
  exact if MixedBad x then mixedHorizontal 1 x else mixedDiagonal 1 x

theorem measurable_mixedSigma {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedSigma : FreeArray 2 A → FreeArray 2 A) := by
  classical
  exact (measurable_mixedCrop (mixedSite 1 0)).ite measurableSet_mixedBad
    (measurable_mixedCrop (mixedSite 1 1))

private noncomputable def bridgeWeight {A : Type u} (x : FreeArray 2 A) : ℕ := by
  classical
  exact if MixedBad x then 0 else 1

private noncomputable def eastWeight {A : Type u} (x : FreeArray 2 A) : ℕ := by
  classical
  exact if MixedBad x then 1 else 0

/-- Doubling the radius lets the weight of a bridge absorb an east step
with no immediate increase of radius. The next diagonal step pays back the weight. -/
private theorem mixedSigma_rank_growth {A : Type u} (x : FreeArray 2 A)
    (h : MixedLive x) :
    2*mixedRadius x+2*eastWeight x+1+3*bridgeWeight x ≤
      2*mixedRadius (mixedSigma x)+3*bridgeWeight (mixedSigma x) := by
  classical
  by_cases hx : MixedBad x
  · have he : mixedSigma x = mixedHorizontal 1 x := by simp [mixedSigma,hx]
    by_cases hy : MixedBad (mixedSigma x)
    · have hLeft : MixedLeft (mixedHorizontal 1 x) := he ▸ hy.1
      have ht := (mixedLeft_crop_north hLeft (k := 1) (by have := hLeft.1; omega)).1
      change mixedRadius (mixedVertical 1 (mixedHorizontal 1 x)) = _ at ht
      rw [← mixedDiagonal_one] at ht
      have hg := hx.2.2
      rw [← he] at ht
      simp only [eastWeight,bridgeWeight,if_pos hx,if_pos hy]
      omega
    · have hg := mixedLeft_east_radius_ge hx.1
      change mixedRadius x ≤ mixedRadius (mixedHorizontal 1 x) at hg
      rw [← he] at hg
      simp only [eastWeight,bridgeWeight,if_pos hx,if_neg hy]
      omega
  · have hb : MixedBridge x := h.resolve_left hx
    have he : mixedSigma x = mixedDiagonal 1 x := by simp [mixedSigma,hx]
    have hg := hb.2.2
    rw [← he] at hg
    by_cases hy : MixedBad (mixedSigma x) <;>
      simp only [bridgeWeight,eastWeight,if_neg hx,hy,if_true,if_false] <;> omega

private noncomputable def mixedEastCount {A : Type u} (x : FreeArray 2 A) : ℕ → ℕ
  | 0 => 0
  | n+1 => mixedEastCount x n + eastWeight (mixedSigma^[n] x)

private theorem mixedEastCount_le {A : Type u} (x : FreeArray 2 A) (n : ℕ) :
    mixedEastCount x n ≤ n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    change mixedEastCount x n + eastWeight (mixedSigma^[n] x) ≤ n+1
    by_cases h : MixedBad (mixedSigma^[n] x) <;> simp only [eastWeight,h,if_true,if_false] <;> omega

private theorem mixedSigma_iterate_crop {A : Type u} (x : FreeArray 2 A) (n : ℕ) :
    mixedSigma^[n] x = mixedCrop (mixedSite n (n-mixedEastCount x n)) x := by
  classical
  induction n with
  | zero => simp [mixedEastCount,show mixedSite 0 0 = 0 by
      funext i; fin_cases i <;> rfl]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : MixedBad (mixedSigma^[n] x)
    · rw [show mixedSigma (mixedSigma^[n] x) = mixedHorizontal 1 (mixedSigma^[n] x) by
        simp [mixedSigma,h], ih]
      unfold mixedHorizontal
      rw [mixedCrop_add,mixedSite_add]
      congr 2
      · omega
      · simp only [zero_add,mixedEastCount,eastWeight,if_pos h]
        omega
    · rw [show mixedSigma (mixedSigma^[n] x) = mixedDiagonal 1 (mixedSigma^[n] x) by
        simp [mixedSigma,h], ih]
      unfold mixedDiagonal
      rw [mixedCrop_add,mixedSite_add]
      have hle := mixedEastCount_le x n
      congr 2
      · omega
      · simp only [mixedEastCount, eastWeight, if_neg h, add_zero]
        omega

/-- An infinite schedule would force the closest defect seen after a diagonal crop
to escape every fixed depth, putting the array in the wide-defect section. -/
theorem mixedSigma_halts {A : Type u} (x : FreeArray 2 A) (hx : ¬ MixedWide x.val) :
    ∃ n, ¬ MixedLive (mixedSigma^[n] x) := by
  by_contra! h
  have grow (n : ℕ) :
      2*mixedEastCount x n+n ≤ 2*mixedRadius (mixedSigma^[n] x)+3*bridgeWeight (mixedSigma^[n] x) := by
    induction n with
    | zero => simp [mixedEastCount]
    | succ n ih =>
      have hr := mixedSigma_rank_growth (mixedSigma^[n] x) (h n)
      rw [← Function.iterate_succ_apply' mixedSigma n x] at hr
      change 2*(mixedEastCount x n+eastWeight (mixedSigma^[n] x))+(n+1) ≤
        2*mixedRadius (mixedSigma^[n+1] x)+3*bridgeWeight (mixedSigma^[n+1] x)
      simp only [Nat.succ_eq_add_one] at hr ⊢
      omega
  apply hx (mixedRadius_diag_escapes x (fun M => ⟨2*M+4,fun n hn => ?_⟩))
  let k := mixedEastCount x n
  have hk : k ≤ n := mixedEastCount_le x n
  have he : mixedVertical k (mixedSigma^[n] x) = mixedDiagonal n x := by
    rw [mixedSigma_iterate_crop]
    unfold mixedVertical mixedDiagonal
    rw [mixedCrop_add,mixedSite_add,zero_add,Nat.add_sub_of_le hk]
  have hr := mixedRadius_le_crop (mixedSigma^[n] x) (mixedSite 0 k)
  change mixedRadius (mixedSigma^[n] x) ≤ mixedRadius (mixedVertical k (mixedSigma^[n] x)) + 0+k at hr
  rw [he] at hr
  have hg := grow n
  have hw (z : FreeArray 2 A) : bridgeWeight z ≤ 1 := by
    classical
    by_cases hz : MixedBad z <;> simp [bridgeWeight,hz]
  have hW := hw (mixedSigma^[n] x)
  change 2*k+n ≤ _ at hg
  change M < mixedRadius (mixedDiagonal n x)
  omega

theorem mixedHorizontal_exits {A : Type u} (x : FreeArray 2 A) (hx : ¬ MixedWide x.val) :
    ∃ n, ¬ MixedBad (mixedHorizontal n x) := by
  classical
  by_contra! h
  have he (n : ℕ) : mixedSigma^[n] x = mixedHorizontal n x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,mixedHorizontal_succ]
      simp [mixedSigma,h n]
  obtain ⟨n,hn⟩ := mixedSigma_halts x hx
  exact hn (Or.inl (he n ▸ h n))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMixedScheduler

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMixedBadColors
section
                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function Set

universe u

def MixedArrow {A : Type u} (x y : FreeArray 2 A) : Prop :=
  mixedHorizontal 1 x = mixedVertical 1 y

theorem mixedArrow_horizontal {A : Type u} {x y : FreeArray 2 A} (h : MixedArrow x y)
    (n : ℕ) : MixedArrow (mixedHorizontal n x) (mixedHorizontal n y) := by
  unfold MixedArrow at h ⊢
  have hh := congrArg (mixedHorizontal n) h
  unfold mixedHorizontal mixedVertical at hh ⊢
  simpa only [mixedCrop_add,mixedSite_add,add_comm] using hh

theorem mixedArrow_bad_succ {A : Type u} {x y : FreeArray 2 A} (h : MixedArrow x y)
    (hx : MixedBad x) (hy : MixedBad y) :
    MixedBad (mixedHorizontal 1 x) := by
  have hd : mixedDiagonal 1 x = mixedVertical 2 y := by
    rw [mixedDiagonal_one,show mixedHorizontal 1 x = mixedVertical 1 y from h,mixedVertical_two]
  have hyL := hy.1
  have hyR := hyL.1
  have atTwo := mixedLeft_crop_north hyL (k := 2) hyR
  change _ ∧ (MixedLeft (mixedVertical 2 y) ↔ 2+2 ≤ mixedRadius y) at atTwo
  have hyBig := atTwo.2.mp (hd ▸ hx.2.1)
  have atOne := mixedLeft_crop_north hyL (k := 1) (by omega)
  change mixedRadius (mixedVertical 1 y) = mixedRadius y-1 ∧
    (MixedLeft (mixedVertical 1 y) ↔ 1+2 ≤ mixedRadius y) at atOne
  have atDiag := mixedLeft_crop_north hy.2.1 (k := 1) (by have := hy.2.1.1; omega)
  change mixedRadius (mixedVertical 1 (mixedDiagonal 1 y)) = mixedRadius (mixedDiagonal 1 y)-1 ∧
    (MixedLeft (mixedVertical 1 (mixedDiagonal 1 y)) ↔ 1+2 ≤ mixedRadius (mixedDiagonal 1 y)) at atDiag
  unfold MixedBad
  rw [show mixedHorizontal 1 x = mixedVertical 1 y from h,mixedDiag_vert_comm]
  have hh := hy.2.2
  refine ⟨atOne.2.mpr (by omega),atDiag.2.mpr (by omega),?_⟩
  rw [atOne.1,atDiag.1]
  omega

theorem mixedBridge_of_crops {A : Type u} (x : FreeArray 2 A) (hx : ¬ MixedBad x)
    (hV : MixedBad (mixedVertical 1 x)) (hD : MixedBad (mixedDiagonal 1 x)) :
    MixedBridge x := by
  refine ⟨hx,hV,?_⟩
  have hV₀ := mixedRadius_le_crop x (mixedSite 0 1)
  change mixedRadius x ≤ mixedRadius (mixedVertical 1 x)+1 at hV₀
  have hV₁ := hV.2.2
  rw [mixedDiag_vert_comm] at hV₁
  have hh := (mixedLeft_crop_north hD.1 (k := 1) (by have := hD.1.1; omega)).1
  change mixedRadius (mixedVertical 1 (mixedDiagonal 1 x)) = mixedRadius (mixedDiagonal 1 x)-1 at hh
  omega

abbrev MixedGood {A : Type u} := {x : FreeArray 2 A // ¬ MixedWide x.val}

noncomputable def mixedHorizontalExit {A : Type u} (x : MixedGood (A := A)) : ℕ := by
  classical
  exact Nat.find (mixedHorizontal_exits x.val x.property)

noncomputable def mixedSigmaExit {A : Type u} (x : MixedGood (A := A)) : ℕ := by
  classical
  exact Nat.find (mixedSigma_halts x.val x.property)

theorem mixedHorizontalExit_spec {A : Type u} (x : MixedGood (A := A)) :
    ¬ MixedBad (mixedHorizontal (mixedHorizontalExit x) x.val) := by
  classical
  exact Nat.find_spec (mixedHorizontal_exits x.val x.property)

theorem mixedHorizontalExit_before {A : Type u} {x : MixedGood (A := A)} {n : ℕ}
    (h : n < mixedHorizontalExit x) : MixedBad (mixedHorizontal n x.val) := by
  classical
  exact not_not.mp (Nat.find_min (mixedHorizontal_exits x.val x.property) h)

theorem mixedHorizontalExit_le {A : Type u} {x : MixedGood (A := A)} {n : ℕ}
    (h : ¬ MixedBad (mixedHorizontal n x.val)) : mixedHorizontalExit x ≤ n := by
  classical
  exact Nat.find_min' (mixedHorizontal_exits x.val x.property) h

theorem measurable_mixedHorizontalExit {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedHorizontalExit : MixedGood (A := A) → ℕ) := by
  classical
  refine Measurable.find (f := fun n (_ : MixedGood (A := A)) => n)
    (fun _ => measurable_const) ?_ (fun x => mixedHorizontal_exits x.val x.property)
  intro n
  exact measurableSet_mixedBad.compl.preimage ((measurable_mixedCrop (mixedSite n 0)).comp measurable_subtype_coe)

theorem measurable_mixedSigmaExit {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedSigmaExit : MixedGood (A := A) → ℕ) := by
  classical
  refine Measurable.find (f := fun n (_ : MixedGood (A := A)) => n)
    (fun _ => measurable_const) ?_ (fun x => mixedSigma_halts x.val x.property)
  intro n
  exact measurableSet_mixedLive.compl.preimage ((measurable_mixedSigma.iterate n).comp measurable_subtype_coe)

private theorem sigma_eq_horizontal_before {A : Type u} (x : MixedGood (A := A))
    {n : ℕ} (hn : n ≤ mixedHorizontalExit x) :
    mixedSigma^[n] x.val = mixedHorizontal n x.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb := mixedHorizontalExit_before (show n < mixedHorizontalExit x by omega)
    rw [Function.iterate_succ_apply',ih (by omega),mixedHorizontal_succ]
    simp [mixedSigma,hb]

private theorem horizontalExit_comparison {A : Type u} {x y : MixedGood (A := A)}
    (hx : MixedBad x.val) (h : MixedArrow x.val y.val) :
    mixedHorizontalExit y < mixedHorizontalExit x := by
  have hl (n : ℕ) (hn : n ≤ mixedHorizontalExit y) : MixedBad (mixedHorizontal n x.val) := by
    induction n with
    | zero => simpa only [mixedHorizontal_zero] using hx
    | succ n ih =>
      rw [mixedHorizontal_succ]
      exact mixedArrow_bad_succ (mixedArrow_horizontal h n) (ih (by omega))
        (mixedHorizontalExit_before (by omega))
  by_contra! hne
  exact mixedHorizontalExit_spec x (hl _ hne)

private theorem horizontalCrops_at_exit {A : Type u} {x y : MixedGood (A := A)}
    (h : MixedArrow x.val y.val) :
    let m := mixedHorizontalExit y
    let z := mixedHorizontal m y.val
    mixedHorizontal (m+1) x.val = mixedVertical 1 z ∧
      mixedHorizontal (m+2) x.val = mixedDiagonal 1 z := by
  intro m z
  have e₁ : mixedHorizontal (m+1) x.val = mixedVertical 1 z := by
    rw [mixedHorizontal_succ]
    exact mixedArrow_horizontal h m
  have e₂ : mixedHorizontal (m+2) x.val = mixedDiagonal 1 z := by
    rw [show m+2 = (m+1)+1 by omega,mixedHorizontal_succ,e₁]
    unfold mixedHorizontal mixedVertical mixedDiagonal
    rw [mixedCrop_add,mixedSite_add]
  exact ⟨e₁,e₂⟩

private theorem horizontalExit_bounded {A : Type u} {x y : MixedGood (A := A)}
    (h : MixedArrow x.val y.val)
    (hy : ¬ MixedBridge (mixedHorizontal (mixedHorizontalExit y) y.val)) :
    mixedHorizontalExit x ≤ mixedHorizontalExit y+2 := by
  by_contra! hlt
  let m := mixedHorizontalExit y
  let z := mixedHorizontal m y.val
  have hc₁ : m+1 < mixedHorizontalExit x := by omega
  have e := horizontalCrops_at_exit h
  change mixedHorizontal (m+1) x.val = mixedVertical 1 z ∧
    mixedHorizontal (m+2) x.val = mixedDiagonal 1 z at e
  exact hy (mixedBridge_of_crops z (mixedHorizontalExit_spec y)
    (e.1 ▸ mixedHorizontalExit_before hc₁) (e.2 ▸ mixedHorizontalExit_before hlt))

private theorem sigmaExit_offset {A : Type u} {x y : MixedGood (A := A)}
    (hx : MixedBad x.val) (h : MixedArrow x.val y.val)
    (hy : MixedBridge (mixedHorizontal (mixedHorizontalExit y) y.val)) :
    mixedSigmaExit x = mixedSigmaExit y+1 := by
  classical
  let m := mixedHorizontalExit y
  let z := mixedHorizontal m y.val
  change MixedBridge z at hy
  have hmx : m < mixedHorizontalExit x := horizontalExit_comparison hx h
  have he := horizontalCrops_at_exit h
  change mixedHorizontal (m+1) x.val = mixedVertical 1 z ∧
    mixedHorizontal (m+2) x.val = mixedDiagonal 1 z at he
  have hyEq : mixedSigma^[m] y.val = z := sigma_eq_horizontal_before y le_rfl
  have hxEq : mixedSigma^[m+1] x.val = mixedVertical 1 z :=
    (sigma_eq_horizontal_before x hmx).trans he.1
  have hJoin : mixedSigma^[m+2] x.val = mixedSigma^[m+1] y.val := by
    rw [show m+2 = (m+1)+1 by omega,Function.iterate_succ_apply',hxEq,
      Function.iterate_succ_apply',hyEq]
    simp only [mixedSigma,if_pos hy.2.1,if_neg hy.1]
    unfold mixedHorizontal mixedVertical mixedDiagonal
    rw [mixedCrop_add,mixedSite_add]
  have hTail (k : ℕ) : mixedSigma^[k+(m+2)] x.val = mixedSigma^[k+(m+1)] y.val := by
    rw [Function.iterate_add_apply mixedSigma k (m+2) x.val,
      Function.iterate_add_apply mixedSigma k (m+1) y.val,hJoin]
  have hspec (v : MixedGood (A := A)) :
      ¬ MixedLive (mixedSigma^[mixedSigmaExit v] v.val) :=
    Nat.find_spec (mixedSigma_halts v.val v.property)
  have hle (v : MixedGood (A := A)) (n : ℕ) (hf : ¬ MixedLive (mixedSigma^[n] v.val)) :
      mixedSigmaExit v ≤ n := Nat.find_min' (mixedSigma_halts v.val v.property) hf
  have hly : m+1 ≤ mixedSigmaExit y := by
    by_contra! hsmall
    have hb : mixedSigmaExit y ≤ m := by omega
    have hs := hspec y
    rw [sigma_eq_horizontal_before y hb] at hs
    rcases lt_or_eq_of_le hb with hlt|heq
    · exact hs (Or.inl (mixedHorizontalExit_before hlt))
    · exact hs (Or.inr (heq.symm ▸ hy))
  have hlx : m+2 ≤ mixedSigmaExit x := by
    by_contra! hsmall
    have hb : mixedSigmaExit x ≤ m+1 := by omega
    have hs := hspec x
    rw [sigma_eq_horizontal_before x (hb.trans hmx)] at hs
    rcases lt_or_eq_of_le hb with hlt|heq
    · exact hs (Or.inl (mixedHorizontalExit_before (hlt.trans_le hmx)))
    · exact hs (Or.inl (heq.symm ▸ he.1.symm ▸ hy.2.1))
  have hX := hTail (mixedSigmaExit x-(m+2))
  have hY := hTail (mixedSigmaExit y-(m+1))
  rw [Nat.sub_add_cancel hlx] at hX
  rw [Nat.sub_add_cancel hly] at hY
  have hxy := hle y _ (hX ▸ hspec x)
  have hyx := hle x _ (hY.symm ▸ hspec y)
  omega

noncomputable def mixedBadColor {A : Type u} (x : MixedGood (A := A)) : Fin 3 ⊕ Fin 2 := by
  classical
  exact if MixedBridge (mixedHorizontal (mixedHorizontalExit x) x.val) then
    Sum.inr ⟨mixedSigmaExit x % 2,Nat.mod_lt _ (by decide)⟩
  else Sum.inl ⟨mixedHorizontalExit x % 3,Nat.mod_lt _ (by decide)⟩

theorem measurable_mixedBadColor {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedBadColor : MixedGood (A := A) → Fin 3 ⊕ Fin 2) := by
  classical
  have hCrop : Measurable (fun p : ℕ × FreeArray 2 A => mixedHorizontal p.1 p.2) :=
    measurable_from_prod_countable_right (fun n => measurable_mixedCrop (mixedSite n 0))
  have hB : MeasurableSet {x : MixedGood (A := A) |
      MixedBridge (mixedHorizontal (mixedHorizontalExit x) x.val)} :=
    measurableSet_mixedBridge.preimage
      (hCrop.comp (measurable_mixedHorizontalExit.prodMk measurable_subtype_coe))
  exact ((measurable_of_countable (fun n : ℕ => Sum.inr
    (α := Fin 3) (⟨n%2,Nat.mod_lt _ (by decide)⟩ : Fin 2))).comp measurable_mixedSigmaExit).ite
    hB ((measurable_of_countable (fun n : ℕ => Sum.inl
    (β := Fin 2) (⟨n%3,Nat.mod_lt _ (by decide)⟩ : Fin 3))).comp measurable_mixedHorizontalExit)

theorem mixedBadColor_proper {A : Type u} {x y : MixedGood (A := A)}
    (hx : MixedBad x.val) (_hy : MixedBad y.val) (h : MixedArrow x.val y.val) :
    mixedBadColor x ≠ mixedBadColor y := by
  classical
  by_cases hX : MixedBridge (mixedHorizontal (mixedHorizontalExit x) x.val) <;>
    by_cases hY : MixedBridge (mixedHorizontal (mixedHorizontalExit y) y.val)
  · have hn := sigmaExit_offset hx h hY
    intro he
    have hc := congrArg Fin.val (Sum.inr.inj (by simpa only [mixedBadColor,if_pos hX,if_pos hY] using he :
      Sum.inr (α := Fin 3) (⟨mixedSigmaExit x%2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
      Sum.inr (⟨mixedSigmaExit y%2, Nat.mod_lt _ (by decide)⟩ : Fin 2)))
    change mixedSigmaExit x%2 = mixedSigmaExit y%2 at hc
    omega
  · simp only [mixedBadColor,if_pos hX,if_neg hY]
    intro e
    cases e
  · simp only [mixedBadColor,if_neg hX,if_pos hY]
    intro e
    cases e
  · have hg := horizontalExit_comparison hx h
    have hl := horizontalExit_bounded h hY
    intro he
    have hc := congrArg Fin.val (Sum.inl.inj (by simpa only [mixedBadColor,if_neg hX,if_neg hY] using he :
      Sum.inl (β := Fin 2) (⟨mixedHorizontalExit x%3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
      Sum.inl (⟨mixedHorizontalExit y%3, Nat.mod_lt _ (by decide)⟩ : Fin 3)))
    change mixedHorizontalExit x%3 = mixedHorizontalExit y%3 at hc
    omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMixedBadColors

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMixedWords
section
                                          

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function Set

universe u

def MixedInterior {A : Type u} (x : FreeArray 2 A) : Prop :=
  ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i+j = mixedRadius x ∧ mixedDefect x.val (mixedSite i j)

theorem measurableSet_mixedInterior {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {x : FreeArray 2 A | MixedInterior x} := by
  have he : {x : FreeArray 2 A | MixedInterior x} =
    ⋃ (i : ℕ), ⋃ (j : ℕ), ⋃ (_ : 0 < i), ⋃ (_ : 0 < j),
      {x | i+j = mixedRadius x} ∩ Subtype.val ⁻¹' {x | mixedDefect x (mixedSite i j)} := by
    ext x
    simp only [MixedInterior,mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
    exact ⟨fun ⟨i,j,hi,hj,hr,hd⟩ => ⟨i,j,hi,hj,hr,hd⟩,
      fun ⟨i,j,hi,hj,hr,hd⟩ => ⟨i,j,hi,hj,hr,hd⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (measurableSet_eq_fun measurable_const measurable_mixedRadius).inter
      ((measurableSet_mixedDefect (mixedSite i j)).preimage measurable_subtype_coe)

theorem mixedArrow_site {A : Type u} {x y : FreeArray 2 A} (h : MixedArrow x y) (i j : ℕ) :
    x.val (mixedSite (i+1) j) = y.val (mixedSite i (j+1)) := by
  have hh := congrFun (congrArg Subtype.val h) (mixedSite i j)
  change x.val (mixedSite i j + mixedSite 1 0) = y.val (mixedSite i j + mixedSite 0 1) at hh
  simpa only [mixedSite_add,add_zero] using hh

theorem mixedArrow_defect {A : Type u} {x y : FreeArray 2 A} (h : MixedArrow x y) (i j : ℕ) :
    mixedDefect x.val (mixedSite (i+1) j) ↔ mixedDefect y.val (mixedSite i (j+1)) := by
  unfold mixedDefect
  change x.val (mixedSite (i+1) j+mixedSite 1 0) ≠ x.val (mixedSite (i+1) j+mixedSite 0 1) ↔
    y.val (mixedSite i (j+1)+mixedSite 1 0) ≠ y.val (mixedSite i (j+1)+mixedSite 0 1)
  simp only [mixedSite_add,add_zero]
  rw [mixedArrow_site h (i+1) j,mixedArrow_site h i (j+1)]

theorem mixedInterior_radius_eq {A : Type u} {x y : FreeArray 2 A}
    (hx : MixedInterior x) (hy : MixedInterior y) (h : MixedArrow x y) :
    mixedRadius x = mixedRadius y := by
  obtain ⟨i,j,hi,hj,hr,hd⟩ := hx
  obtain ⟨p,q,hp,hq,hs,hD⟩ := hy
  obtain ⟨i',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨q',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have h₁ := mixedRadius_le ((mixedArrow_defect h i' j).mp hd)
  have h₂ := mixedRadius_le ((mixedArrow_defect h p q').mpr hD)
  simp only [mixedSite_zero_coord,mixedSite_one_coord] at h₁ h₂
  omega

private theorem exists_firstMixedIndex {A : Type u} (x : FreeArray 2 A) :
    ∃ i : ℕ, i ≤ mixedRadius x ∧ mixedDefect x.val (mixedSite i (mixedRadius x-i)) := by
  obtain ⟨p,hp,hd⟩ := mixedRadius_spec x
  refine ⟨p 0,by omega,?_⟩
  rwa [show mixedRadius x-p 0 = p 1 by omega,mixedSite_reconstruct]

noncomputable def firstMixedIndex {A : Type u} (x : FreeArray 2 A) : ℕ := by
  classical
  exact Nat.find (exists_firstMixedIndex x)

theorem firstMixedIndex_spec {A : Type u} (x : FreeArray 2 A) :
    firstMixedIndex x ≤ mixedRadius x ∧
      mixedDefect x.val (mixedSite (firstMixedIndex x) (mixedRadius x-firstMixedIndex x)) := by
  classical
  exact Nat.find_spec (exists_firstMixedIndex x)

theorem firstMixedIndex_le {A : Type u} {x : FreeArray 2 A} {i : ℕ}
    (hi : i ≤ mixedRadius x) (hd : mixedDefect x.val (mixedSite i (mixedRadius x-i))) :
    firstMixedIndex x ≤ i := by
  classical
  exact Nat.find_min' (exists_firstMixedIndex x) ⟨hi,hd⟩

theorem measurable_firstMixedIndex {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (firstMixedIndex : FreeArray 2 A → ℕ) := by
  classical
  refine Measurable.find (f := fun n (_ : FreeArray 2 A) => n)
    (fun _ => measurable_const) ?_ exists_firstMixedIndex
  intro n
  have he : {x : FreeArray 2 A | n ≤ mixedRadius x ∧
      mixedDefect x.val (mixedSite n (mixedRadius x-n))} =
      ⋃ (k : ℕ) (_ : n ≤ k), {x | mixedRadius x = k} ∩
        Subtype.val ⁻¹' {x | mixedDefect x (mixedSite n (k-n))} := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_preimage]
    constructor
    · exact fun ⟨h,hd⟩ => ⟨_,h,rfl,hd⟩
    · rintro ⟨k,h,rfl,hd⟩
      exact ⟨h,hd⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (measurableSet_eq_fun measurable_mixedRadius measurable_const).inter
      ((measurableSet_mixedDefect _).preimage measurable_subtype_coe)

noncomputable def mixedFirstLetter {A : Type u} (x : FreeArray 2 A) : A :=
  x.val (mixedSite 0 (mixedRadius x+1))

theorem measurable_mixedFirstLetter {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedFirstLetter : FreeArray 2 A → A) := by
  have hf : Measurable (fun p : ℕ × FreeArray 2 A => p.2.val (mixedSite 0 (p.1+1))) :=
    measurable_from_prod_countable_right (fun n =>
      (measurable_pi_apply (mixedSite 0 (n+1)) : Measurable
        (fun x : MixedArray A => x (mixedSite 0 (n+1)))).comp measurable_subtype_coe)
  exact hf.comp (measurable_mixedRadius.prodMk measurable_id)

theorem mixedWordColor_proper {A : Type u} {x y : FreeArray 2 A}
    (hr : mixedRadius x = mixedRadius y) (h : MixedArrow x y) :
    (mixedFirstLetter x, firstMixedIndex x % 2) ≠
      (mixedFirstLetter y, firstMixedIndex y % 2) := by
  let r := mixedRadius x
  let i := firstMixedIndex x
  let j := firstMixedIndex y
  have hi : i ≤ r := (firstMixedIndex_spec x).1
  have hj : j ≤ r := by
    change j ≤ mixedRadius x
    rw [hr]
    exact (firstMixedIndex_spec y).1
  have hxD : mixedDefect x.val (mixedSite i (r-i)) := (firstMixedIndex_spec x).2
  have hyD : mixedDefect y.val (mixedSite j (r-j)) := by
    change mixedDefect y.val (mixedSite j (mixedRadius x-j))
    rw [hr]
    exact (firstMixedIndex_spec y).2
  intro he
  by_cases hzero : i = 0
  · rw [hzero, Nat.sub_zero] at hxD
    unfold mixedDefect at hxD
    change x.val (mixedSite 0 r+mixedSite 1 0) ≠ x.val (mixedSite 0 r+mixedSite 0 1) at hxD
    simp only [mixedSite_add,zero_add,add_zero] at hxD
    have hf := congrArg Prod.fst he
    change x.val (mixedSite 0 (r+1)) = y.val (mixedSite 0 (mixedRadius y+1)) at hf
    rw [← hr, ← mixedArrow_site h 0 r] at hf
    exact hxD hf.symm
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    rw [Nat.succ_eq_add_one] at hk
    have hxD' : mixedDefect x.val (mixedSite (k+1) (r-i)) := by rwa [← hk]
    have hyD' := (mixedArrow_defect h k (r-i)).mp hxD'
    have hyD'' : mixedDefect y.val (mixedSite k (mixedRadius y-k)) := by
      rw [← hr]
      change mixedDefect y.val (mixedSite k (r-k))
      rwa [show r-k = r-i+1 by omega]
    have hmin : j ≤ k := firstMixedIndex_le (by rw [← hr]; change k ≤ r; omega) hyD''
    have hyD₁ : mixedDefect y.val (mixedSite j ((r-j-1)+1)) := by
      rw [show r-j-1+1 = r-j by omega]
      exact hyD
    have hxD₁ := (mixedArrow_defect h j (r-j-1)).mpr hyD₁
    have hxD₂ : mixedDefect x.val (mixedSite (j+1) (mixedRadius x-(j+1))) := by
      change mixedDefect x.val (mixedSite (j+1) (r-(j+1)))
      rwa [show r-(j+1)=r-j-1 by omega]
    have hmax : i ≤ j+1 := firstMixedIndex_le (by change j+1 ≤ r; omega) hxD₂
    have hf := congrArg Prod.snd he
    change i%2 = j%2 at hf
    omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMixedWords

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMixedOrdinary
section
                                      

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function Set

universe u

def mixedSwapSite (p : Quadrant 2) := mixedSite (p 1) (p 0)

@[simp] theorem mixedSwapSite_swap (p : Quadrant 2) : mixedSwapSite (mixedSwapSite p) = p :=
  mixedSite_reconstruct p

theorem mixedSwapSite_add (p q : Quadrant 2) :
    mixedSwapSite (p+q) = mixedSwapSite p+mixedSwapSite q := by
  rw [mixedSwapSite,mixedSwapSite,mixedSwapSite,mixedSite_add]
  rfl

def mixedSwap {A : Type u} (x : FreeArray 2 A) : FreeArray 2 A :=
  ⟨fun p => x.val (mixedSwapSite p),fun a b h => by
    have he : forward (mixedSwapSite a) x.val = forward (mixedSwapSite b) x.val := by
      funext p
      have h₀ := congrFun h (mixedSwapSite p)
      change x.val (mixedSwapSite (mixedSwapSite p+a)) =
        x.val (mixedSwapSite (mixedSwapSite p+b)) at h₀
      simpa only [mixedSwapSite_add,mixedSwapSite_swap] using h₀
    simpa only [mixedSwapSite_swap] using congrArg mixedSwapSite (x.property he)⟩

theorem measurable_mixedSwap {A : Type u} [MeasurableSpace A] :
    Measurable (mixedSwap : FreeArray 2 A → FreeArray 2 A) := by
  have hm : Measurable (fun x : FreeArray 2 A => fun p => x.val (mixedSwapSite p)) :=
    measurable_pi_lambda _ (fun p => (measurable_pi_apply (mixedSwapSite p)).comp measurable_subtype_coe)
  exact hm.subtype_mk

@[simp] theorem mixedSwap_swap {A : Type u} (x : FreeArray 2 A) : mixedSwap (mixedSwap x) = x := by
  apply Subtype.ext
  funext p
  exact congrArg x.val (mixedSwapSite_swap p)

theorem mixedSwap_defect {A : Type u} (x : FreeArray 2 A) (p : Quadrant 2) :
    mixedDefect (mixedSwap x).val p ↔ mixedDefect x.val (mixedSwapSite p) := by
  unfold mixedDefect
  change x.val (mixedSwapSite (p+mixedEast)) ≠ x.val (mixedSwapSite (p+mixedNorth)) ↔ _
  simpa only [mixedSwapSite_add,show mixedSwapSite mixedEast=mixedNorth by rfl,
    show mixedSwapSite mixedNorth=mixedEast by rfl] using
    (ne_comm : x.val (mixedSwapSite p+mixedNorth) ≠ x.val (mixedSwapSite p+mixedEast) ↔ _)

theorem mixedSwap_radius {A : Type u} (x : FreeArray 2 A) : mixedRadius (mixedSwap x) = mixedRadius x := by
  have bound (z : FreeArray 2 A) : mixedRadius z ≤ mixedRadius (mixedSwap z) := by
    obtain ⟨p,he,hd⟩ := mixedRadius_spec (mixedSwap z)
    have h := mixedRadius_le ((mixedSwap_defect z p).mp hd)
    change mixedRadius z ≤ p 1+p 0 at h
    omega
  apply le_antisymm _ (bound x)
  simpa only [mixedSwap_swap] using bound (mixedSwap x)

theorem mixedSwap_wide {A : Type u} (x : FreeArray 2 A) : MixedWide (mixedSwap x).val ↔ MixedWide x.val := by
  have preserve (z : FreeArray 2 A) (h : MixedWide z.val) : MixedWide (mixedSwap z).val := by
    intro M
    obtain ⟨K,hK⟩ := h M
    refine ⟨K,fun p p₀ p₁ g₀ g₁ hD => ?_⟩
    exact hK (mixedSwapSite p) p₁ p₀ g₁ g₀ ((mixedSwap_defect z p).mp hD)
  exact ⟨fun h => (mixedSwap_swap x) ▸ preserve (mixedSwap x) h,preserve x⟩

def mixedGoodSwap {A : Type u} (x : MixedGood (A := A)) : MixedGood (A := A) :=
  ⟨mixedSwap x.val,fun h => x.property ((mixedSwap_wide x.val).mp h)⟩

theorem measurable_mixedGoodSwap {A : Type u} [MeasurableSpace A] :
    Measurable (mixedGoodSwap : MixedGood (A := A) → MixedGood (A := A)) :=
  (measurable_mixedSwap.comp measurable_subtype_coe).subtype_mk

theorem mixedSwap_arrow {A : Type u} {x y : FreeArray 2 A} (h : MixedArrow x y) :
    MixedArrow (mixedSwap y) (mixedSwap x) := by
  apply Subtype.ext
  funext p
  have e := congrFun (congrArg Subtype.val h) (mixedSwapSite p)
  change x.val (mixedSwapSite p+mixedEast) = y.val (mixedSwapSite p+mixedNorth) at e
  change y.val (mixedSwapSite (p+mixedEast)) = x.val (mixedSwapSite (p+mixedNorth))
  simpa only [mixedSwapSite_add,show mixedSwapSite mixedEast=mixedNorth by rfl,
    show mixedSwapSite mixedNorth=mixedEast by rfl] using e.symm

theorem mixedLeft_regular_separates {A : Type u} {x y : FreeArray 2 A}
    (hx : MixedLeft x) (hy : MixedLeft y) (hbad : ¬ MixedBad x) (h : MixedArrow x y) :
    mixedRadius x % 4 ≠ mixedRadius y % 4 := by
  have hbigY := hy.1
  have he : mixedHorizontal 1 x = mixedVertical 1 y := h
  have hen := (mixedLeft_crop_north hy (k := 1) (by omega)).1
  change mixedRadius (mixedVertical 1 y) = mixedRadius y-1 at hen
  have hlow := mixedLeft_east_radius_ge hx
  change mixedRadius x ≤ mixedRadius (mixedHorizontal 1 x) at hlow
  rw [he,hen] at hlow
  have hu : mixedRadius y ≤ mixedRadius x+3 := by
    by_contra! hg
    have hnn := mixedLeft_crop_north hy (k := 2) hy.1
    change mixedRadius (mixedVertical 2 y) = mixedRadius y-2 ∧
      (MixedLeft (mixedVertical 2 y) ↔ 2+2≤mixedRadius y) at hnn
    have hd : mixedDiagonal 1 x = mixedVertical 2 y := by
      rw [mixedDiagonal_one,he,mixedVertical_two]
    exact hbad ⟨hx,hd.symm ▸ hnn.2.mpr (by omega), by rw [hd,hnn.1]; omega⟩
  omega

theorem mixedBoundary_pair_no_arrow {A : Type u} {x y : FreeArray 2 A}
    (hx : 2 ≤ mixedRadius x) (hy : 2 ≤ mixedRadius y)
    (hxL : ¬ MixedLeft x) (hyR : ¬ MixedLeft (mixedSwap y))
    (hxI : ¬ MixedInterior x) (hyI : ¬ MixedInterior y) (h : MixedArrow x y) : False := by
  have cornerR {z : FreeArray 2 A} (hz : 2 ≤ mixedRadius z)
      (hL : ¬ MixedLeft z) (hI : ¬ MixedInterior z) :
      mixedDefect z.val (mixedSite (mixedRadius z) 0) := by
    obtain ⟨p,hp,hD,h₀⟩ : ∃ p : Quadrant 2,
        p 0+p 1=mixedRadius z ∧ mixedDefect z.val p ∧ p 0≠0 := by
      have h := hL
      unfold MixedLeft at h
      push Not at h
      exact h hz
    have h₁ : p 1 = 0 := by
      by_contra hh
      apply hI
      exact ⟨p 0,p 1,by omega,by omega,hp,by simpa only [mixedSite_reconstruct] using hD⟩
    have hpR : p 0 = mixedRadius z := by omega
    simpa only [← hpR,← h₁,mixedSite_reconstruct] using hD
  have cornerL {z : FreeArray 2 A} (hz : 2 ≤ mixedRadius z)
      (hR : ¬ MixedLeft (mixedSwap z)) (hI : ¬ MixedInterior z) :
      mixedDefect z.val (mixedSite 0 (mixedRadius z)) := by
    have hS : ¬ MixedInterior (mixedSwap z) := by
      rintro ⟨i,j,hi,hj,hr,hd⟩
      have hD := (mixedSwap_defect z (mixedSite i j)).mp hd
      rw [mixedSwap_radius] at hr
      exact hI ⟨j,i,hj,hi,by omega,hD⟩
    have hr := cornerR (z := mixedSwap z) (by rw [mixedSwap_radius]; exact hz) hR hS
    have hR₀ := (mixedSwap_defect z (mixedSite (mixedRadius (mixedSwap z)) 0)).mp hr
    rw [mixedSwap_radius] at hR₀
    exact hR₀
  let r := mixedRadius x
  let s := mixedRadius y
  have hdx : mixedDefect x.val (mixedSite (r-1+1) 0) := by
    rw [Nat.sub_add_cancel (show 1≤r by omega)]
    exact cornerR hx hxL hxI
  have hdy : mixedDefect y.val (mixedSite 0 (s-1+1)) := by
    rw [Nat.sub_add_cancel (show 1≤s by omega)]
    exact cornerL hy hyR hyI
  have hdxy := (mixedArrow_defect h (r-1) 0).mp hdx
  have hdyx := (mixedArrow_defect h 0 (s-1)).mpr hdy
  have hxy := mixedRadius_le hdxy
  have hyx := mixedRadius_le hdyx
  change s ≤ (r-1)+1 at hxy
  change r ≤ 1+(s-1) at hyx
  have he : r=s := by omega
  exact hxI ⟨1,s-1,by omega,by omega,by change 1+(s-1)=r; omega,hdyx⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMixedOrdinary

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMixedRecords
section
                                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set Filter

universe u

/-- The first point in a half-quadrant beyond its first coordinate,
minimizing the other coordinate and maximizing the first in a tie. -/
def MixedRecord {A : Type u} (i : Fin 2) (x : MixedArray A) (p : Quadrant 2) : Prop :=
  mixedSide i x p ∧ ∀ q : Quadrant 2, p i ≤ q i → mixedSide i x q →
    p i.rev ≤ q i.rev ∧ (p i.rev = q i.rev → q i ≤ p i)

theorem measurableSet_mixedRecord {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) (p : Quadrant 2) : MeasurableSet {x : MixedArray A | MixedRecord i x p} := by
  have hE : {x : MixedArray A | MixedRecord i x p} =
      {x | mixedSide i x p} ∩ ⋂ (q : Quadrant 2) (_ : p i ≤ q i),
        {x | mixedSide i x q → p i.rev ≤ q i.rev ∧ (p i.rev = q i.rev → q i ≤ p i)} := by
    ext x
    simp [MixedRecord]
  rw [hE]
  apply (measurableSet_mixedSide i p).inter
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
  by_cases h : p i.rev ≤ q i.rev ∧ (p i.rev = q i.rev → q i ≤ p i)
  · convert (MeasurableSet.univ : MeasurableSet (univ : Set (MixedArray A))) using 1
    ext x
    exact iff_true_intro (fun _ => h)
  · convert (measurableSet_mixedSide (A := A) i q).compl using 1
    ext x
    exact ⟨fun ht hs => h (ht hs), fun ht hs => False.elim (ht hs)⟩

theorem mixedRecord_exists {A : Type u} {i : Fin 2} {x : MixedArray A}
    (h : MixedCofinalSide i x) (N : ℕ) : ∃ p, N ≤ p i ∧ MixedRecord i x p := by
  classical
  have hex : ∃ j : ℕ, ∃ p : Quadrant 2, N ≤ p i ∧ p i.rev = j ∧ mixedSide i x p := by
    obtain ⟨p,hp,hs⟩ := h N
    exact ⟨p i.rev,p,hp,rfl,hs⟩
  let J := Nat.find hex
  let candidate (r : ℕ) : Prop := ∃ p : Quadrant 2, r = p i ∧ N ≤ p i ∧
      p i.rev = J ∧ mixedSide i x p
  have hj := Nat.find_spec hex
  obtain ⟨p,hp,hpJ,hs⟩ := hj
  have hbound (r : ℕ) (hr : candidate r) : r ≤ J := by
    obtain ⟨z,rfl,_,hz,hsz⟩ := hr
    rw [← hz]
    exact hsz.1
  let k := Nat.findGreatest candidate J
  have hk : candidate k :=
    Nat.findGreatest_spec (hbound (p i) ⟨p,rfl,hp,hpJ,hs⟩) ⟨p,rfl,hp,hpJ,hs⟩
  obtain ⟨z,hkz,hz,hzJ,hzs⟩ := hk
  refine ⟨z,hz,hzs,fun q hq hqs => ?_⟩
  have hJ : J ≤ q i.rev := Nat.find_min' hex ⟨q,hz.trans hq,rfl,hqs⟩
  refine ⟨by simpa only [hzJ] using hJ,fun he => ?_⟩
  have hc : candidate (q i) := ⟨q,rfl,hz.trans hq,he.symm.trans hzJ,hqs⟩
  have hmax : q i ≤ k := Nat.le_findGreatest (hbound _ hc) hc
  simpa only [hkz] using hmax

theorem mixedRecord_eq_of_eq {A : Type u} {i : Fin 2} {x : MixedArray A}
    {p q : Quadrant 2} (hp : MixedRecord i x p) (hq : MixedRecord i x q) (hi : p i = q i) : p = q := by
  have h₂ := le_antisymm (hp.2 q hi.le hq.1).1 (hq.2 p hi.ge hp.1).1
  funext j
  rcases mixedCoord_cases i j with rfl|rfl
  · exact hi
  · exact h₂

theorem mixedRecord_step_of_lt {A : Type u} {i : Fin 2} {x : MixedArray A}
    {p q : Quadrant 2} (hp : MixedRecord i x p) (hq : MixedRecord i x q) (hi : p i < q i) :
    p i.rev < q i.rev := by
  obtain ⟨hl,he⟩ := hp.2 q hi.le hq.1
  exact lt_of_le_of_ne hl (fun heq => (not_le_of_gt hi) (he heq))

private theorem natSite_add_sub {a p : Quadrant 2} (h : a ≤ p) : a+(p-a) = p := by
  funext j
  change a j + (p j - a j) = p j
  exact Nat.add_sub_of_le (h j)

theorem mixedRecord_transport_eventually {A : Type u} {x y : MixedArray A} {a b : Quadrant 2}
    (h : forward a x = forward b y) (hx : MixedWide x) (i : Fin 2) :
    ∃ L : ℕ, ∀ t : Quadrant 2, L ≤ t i →
      (MixedRecord i x (a+t) ↔ MixedRecord i y (b+t)) := by
  obtain ⟨K,hK⟩ := mixedSide_transport_eventually h hx i
  let L := K+a 0+a 1+b 0+b 1
  have haB (j : Fin 2) : K+a j ≤ L := by
    have hj := mixedCoord_le_sum a j
    dsimp [L]
    omega
  have hbB (j : Fin 2) : K+b j ≤ L := by
    have hj := mixedCoord_le_sum b j
    dsimp [L]
    omega
  have preserve {x y : MixedArray A} {a b : Quadrant 2}
      (haB : ∀ j, K+a j ≤ L) (hbB : ∀ j, K+b j ≤ L)
      (hSide : ∀ t : Quadrant 2, (∀ j, K ≤ t j) →
        (mixedSide i x (a+t) ↔ mixedSide i y (b+t)))
      (t : Quadrant 2) (ht : L ≤ t i) (hr : MixedRecord i x (a+t)) :
      MixedRecord i y (b+t) := by
    have htK (j : Fin 2) : K ≤ t j := by
      have hmin := mixedSide_min hr.1 j
      change a i+t i ≤ a j+t j at hmin
      have := haB j
      omega
    refine ⟨(hSide t htK).mp hr.1,fun q hq hqSide => ?_⟩
    have hcut (j : Fin 2) : K+b j ≤ q j := by
      have hmin := mixedSide_min hqSide j
      have hb := hbB j
      change b i+t i ≤ q i at hq
      omega
    let u := q-b
    have heq : b+u = q := natSite_add_sub (fun j => (Nat.le_add_left _ _).trans (hcut j))
    have huK (j : Fin 2) : K ≤ u j := by
      change K ≤ q j-b j
      have := hcut j
      omega
    have hs := (hSide u huK).mpr (heq ▸ hqSide)
    rw [← heq] at hq ⊢
    have ht' : t i ≤ u i := by
      change b i+t i ≤ b i+u i at hq
      omega
    have hre := hr.2 (a+u) (by change a i+t i ≤ a i+u i; omega) hs
    change (a i.rev+t i.rev ≤ a i.rev+u i.rev) ∧
      (a i.rev+t i.rev = a i.rev+u i.rev → a i+u i ≤ a i+t i) at hre
    change (b i.rev+t i.rev ≤ b i.rev+u i.rev) ∧
      (b i.rev+t i.rev = b i.rev+u i.rev → b i+u i ≤ b i+t i)
    obtain ⟨hre₁,hre₂⟩ := hre
    exact ⟨by omega, fun he => by have := hre₂ (by omega); omega⟩
  refine ⟨L, fun t ht => ⟨?_,?_⟩⟩
  · exact preserve haB hbB hK t ht
  · exact preserve hbB haB (fun r hr => (hK r hr).symm) t ht

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMixedRecords

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMixedEnumeration
section
                                        

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set Function

universe u

abbrev MixedWideSide {A : Type u} (i : Fin 2) :=
  {x : MixedArray A // MixedWide x ∧ MixedCofinalSide i x}

private theorem exists_record_index {A : Type u} {i : Fin 2}
    (x : MixedWideSide (A := A) i) (N : ℕ) :
    ∃ k : ℕ, ∃ p : Quadrant 2, N ≤ p i ∧ p i = k ∧ MixedRecord i x.val p := by
  obtain ⟨p,hp,hr⟩ := mixedRecord_exists x.property.2 N
  exact ⟨p i,p,hp,rfl,hr⟩

noncomputable def firstMixedRecord {A : Type u} (i : Fin 2)
    (x : MixedWideSide (A := A) i) (N : ℕ) : Quadrant 2 := by
  classical
  exact (Nat.find_spec (exists_record_index x N)).choose

theorem firstMixedRecord_spec {A : Type u} (i : Fin 2)
    (x : MixedWideSide (A := A) i) (N : ℕ) :
    let p := firstMixedRecord i x N
    N ≤ p i ∧ MixedRecord i x.val p ∧
      ∀ q, N ≤ q i → MixedRecord i x.val q → p i ≤ q i := by
  classical
  have h := (Nat.find_spec (exists_record_index x N)).choose_spec
  have he : firstMixedRecord i x N i = Nat.find (exists_record_index x N) := h.2.1
  exact ⟨h.1,h.2.2,fun q hq hqr => he.symm ▸
    Nat.find_min' (exists_record_index x N) ⟨q,hq,rfl,hqr⟩⟩

theorem measurable_firstMixedRecord {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) (N : ℕ) : Measurable (fun x : MixedWideSide (A := A) i => firstMixedRecord i x N) := by
  apply measurable_to_countable'
  intro p
  have hF : {x : MixedWideSide (A := A) i | firstMixedRecord i x N = p} =
      {x | N ≤ p i} ∩ Subtype.val ⁻¹' {x | MixedRecord i x p} ∩
        ⋂ (q : Quadrant 2) (_ : N ≤ q i) (_ : q i < p i),
          Subtype.val ⁻¹' {x | ¬ MixedRecord i x q} := by
    ext x
    have h := firstMixedRecord_spec i x N
    dsimp at h
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter]
    constructor
    · rintro he
      refine ⟨⟨he ▸ h.1,he ▸ h.2.1⟩,fun q hq hlt hr => ?_⟩
      exact (not_le_of_gt hlt) (he ▸ h.2.2 q hq hr)
    · rintro ⟨⟨hp,hr⟩,hN⟩
      apply mixedRecord_eq_of_eq h.2.1 hr
      exact le_antisymm (h.2.2 p hp hr) (le_of_not_gt fun hlt => hN _ h.1 hlt h.2.1)
  change MeasurableSet {x : MixedWideSide (A := A) i | firstMixedRecord i x N = p}
  rw [hF]
  refine ((MeasurableSet.const (N ≤ p i)).inter ((measurableSet_mixedRecord i p).preimage
    measurable_subtype_coe)).inter ?_
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (measurableSet_mixedRecord i q).compl.preimage measurable_subtype_coe

noncomputable def mixedRecordAt {A : Type u} (i : Fin 2)
    (x : MixedWideSide (A := A) i) : ℕ → Quadrant 2
  | 0 => firstMixedRecord i x 0
  | n+1 => firstMixedRecord i x (mixedRecordAt i x n i + 1)

theorem mixedRecordAt_record {A : Type u} (i : Fin 2) (x : MixedWideSide (A := A) i) (n : ℕ) :
    MixedRecord i x.val (mixedRecordAt i x n) := by
  cases n with
  | zero => exact (firstMixedRecord_spec i x 0).2.1
  | succ n => exact (firstMixedRecord_spec i x (mixedRecordAt i x n i+1)).2.1

theorem mixedRecordAt_strictMono {A : Type u} (i : Fin 2) (x : MixedWideSide (A := A) i) :
    StrictMono (fun n => mixedRecordAt i x n i) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (firstMixedRecord_spec i x (mixedRecordAt i x n i+1)).1

theorem mixedRecordAt_ge {A : Type u} (i : Fin 2) (x : MixedWideSide (A := A) i) (n : ℕ) :
    n ≤ mixedRecordAt i x n i := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (mixedRecordAt_strictMono i x (Nat.lt_succ_self n)))

theorem mixedRecordAt_surj {A : Type u} (i : Fin 2) (x : MixedWideSide (A := A) i)
    (p : Quadrant 2) (hp : MixedRecord i x.val p) : ∃ n, mixedRecordAt i x n = p := by
  classical
  have hex : ∃ n, p i ≤ mixedRecordAt i x n i := ⟨p i,mixedRecordAt_ge i x _⟩
  let k := Nat.find hex
  have hk : p i ≤ mixedRecordAt i x k i := Nat.find_spec hex
  refine ⟨k,mixedRecord_eq_of_eq (mixedRecordAt_record i x k) hp (le_antisymm ?_ hk)⟩
  dsimp only [k] at hk ⊢
  generalize he : Nat.find hex = k' at hk ⊢
  cases k' with
  | zero => exact (firstMixedRecord_spec i x 0).2.2 p (Nat.zero_le _) hp
  | succ k =>
    have hlt : mixedRecordAt i x k i < p i := lt_of_not_ge (Nat.find_min hex (by rw [he]; omega))
    exact (firstMixedRecord_spec i x _).2.2 p hlt hp

theorem measurable_mixedRecordAt {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) (n : ℕ) : Measurable (fun x : MixedWideSide (A := A) i => mixedRecordAt i x n) := by
  induction n with
  | zero => exact measurable_firstMixedRecord i 0
  | succ n ih =>
    have hf : Measurable (fun xn : ℕ × MixedWideSide (A := A) i => firstMixedRecord i xn.2 xn.1) :=
      measurable_from_prod_countable_right (measurable_firstMixedRecord i)
    exact hf.comp ((((measurable_of_countable (fun p : Quadrant 2 => p i + 1)).comp ih)).prodMk measurable_id)

private theorem natSite_eq_add_sub {a p : Quadrant 2} (h : a ≤ p) : p = a+(p-a) := by
  funext j
  change p j = a j+(p j-a j)
  exact (Nat.add_sub_of_le (h j)).symm

theorem mixedRecordAt_commonFuture {A : Type u} (i : Fin 2)
    (x y : MixedWideSide (A := A) i) {a b : Quadrant 2}
    (h : forward a x.val = forward b y.val) :
    ∃ n m, ∀ k, ∃ t : Quadrant 2,
      mixedRecordAt i x (k+n) = a+t ∧ mixedRecordAt i y (k+m) = b+t := by
  obtain ⟨L,hL⟩ := mixedRecord_transport_eventually h x.property.1 i
  let C := L+a 0+a 1+b 0+b 1
  have haB (j : Fin 2) : L+a j ≤ C := by
    have := mixedCoord_le_sum a j
    dsimp [C]
    omega
  have hbB (j : Fin 2) : L+b j ≤ C := by
    have := mixedCoord_le_sum b j
    dsimp [C]
    omega
  let n := C+a i+b i
  let p := mixedRecordAt i x n
  have hp := mixedRecordAt_record i x n
  have hpB : n ≤ p i := mixedRecordAt_ge i x n
  have ha : a ≤ p := fun j => (Nat.le_add_left _ _).trans <|
    (haB j).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (hpB.trans (mixedSide_min hp.1 j))))
  let s := p-a
  have hps : p = a+s := natSite_eq_add_sub ha
  have ht : L ≤ s i := by
    change L ≤ p i-a i
    have := haB i
    dsimp [n] at hpB
    omega
  let q := b+s
  have hq : MixedRecord i y.val q := (hL s ht).mp (hps ▸ hp)
  obtain ⟨m,hm⟩ := mixedRecordAt_surj i y q hq
  have change_succ (p₀ q₀ : Quadrant 2) (ip iq : ℕ)
      (s₀ : Quadrant 2) (hs₀ : C + a i ≤ (a+s₀) i)
      (h₀x : mixedRecordAt i x ip = a+s₀) (h₀y : mixedRecordAt i y iq = b+s₀)
      (h₁x : firstMixedRecord i x ((a+s₀) i+1) = p₀)
      (h₁y : firstMixedRecord i y ((b+s₀) i+1) = q₀) :
      ∃ u : Quadrant 2, p₀ = a+u ∧ q₀ = b+u := by
    have hsC : C ≤ s₀ i := by change C+a i ≤ a i+s₀ i at hs₀; omega
    have px := firstMixedRecord_spec i x ((a+s₀) i+1)
    have py := firstMixedRecord_spec i y ((b+s₀) i+1)
    dsimp only at px py
    rw [h₁x] at px
    rw [h₁y] at py
    have hpa (j : Fin 2) : a j ≤ p₀ j := by
      have := mixedSide_min px.2.1.1 j
      have hix := px.1
      have hab := haB j
      change a i+s₀ i+1 ≤ p₀ i at hix
      omega
    have hqb (j : Fin 2) : b j ≤ q₀ j := by
      have := mixedSide_min py.2.1.1 j
      have hiy := py.1
      have hbb := hbB j
      change b i+s₀ i+1 ≤ q₀ i at hiy
      omega
    let u := p₀-a
    let v := q₀-b
    have hpu : p₀ = a+u := natSite_eq_add_sub hpa
    have hqv : q₀ = b+v := natSite_eq_add_sub hqb
    have hu : s₀ i + 1 ≤ u i := by
      have hix := px.1
      rw [hpu] at hix
      change a i+s₀ i+1 ≤ a i+u i at hix
      omega
    have hv : s₀ i + 1 ≤ v i := by
      have hiy := py.1
      rw [hqv] at hiy
      change b i+s₀ i+1 ≤ b i+v i at hiy
      omega
    have hminY := py.2.2 (b+u) (by change b i+s₀ i+1 ≤ b i+u i; omega)
      ((hL u (by have := haB i; omega)).mp (hpu ▸ px.2.1))
    have hminX := px.2.2 (a+v) (by change a i+s₀ i+1 ≤ a i+v i; omega)
      ((hL v (by have := hbB i; omega)).mpr (hqv ▸ py.2.1))
    have heq : q₀ = b+u := by
      apply mixedRecord_eq_of_eq py.2.1 ((hL u (by have := haB i; omega)).mp (hpu ▸ px.2.1))
      rw [hpu] at hminX
      rw [hqv] at hminY ⊢
      change a i+u i ≤ a i+v i at hminX
      change b i+v i ≤ b i+u i at hminY
      change b i+v i = b i+u i
      omega
    exact ⟨u,hpu,heq⟩
  refine ⟨n,m,fun k => ?_⟩
  induction k with
  | zero => simpa only [zero_add] using ⟨s,hps,hm⟩
  | succ k ih =>
    obtain ⟨s₀,hsx,hsy⟩ := ih
    have hbig : C+a i ≤ (a+s₀) i := by
      rw [← hsx]
      exact (show C+a i ≤ k+n by dsimp only [n]; omega).trans (mixedRecordAt_ge i x (k+n))
    rw [Nat.succ_add, Nat.succ_add]
    apply change_succ _ _ (k+n) (k+m) s₀ hbig hsx hsy
    · rw [← hsx, mixedRecordAt]
    · rw [← hsy, mixedRecordAt]

theorem mixedWideSide_hypersmooth {A : Type u}
    [MeasurableSpace A] [StandardBorelSpace A] (i : Fin 2) :
    Hypersmooth (fun x y : MixedWideSide (A := A) i => CommonFuture x.val y.val) := by
  let crop (n : ℕ) (x : MixedWideSide (A := A) i) := forward (mixedRecordAt i x n) x.val
  let code (x : MixedWideSide (A := A) i) (n : ℕ) := crop n x
  have hCrop : ∀ n, Measurable (crop n) := by
    intro n
    have hf : Measurable (fun p : Quadrant 2 × MixedArray A => forward p.1 p.2) :=
      measurable_from_prod_countable_right measurable_quadrantForward
    exact hf.comp ((measurable_mixedRecordAt i n).prodMk measurable_subtype_coe)
  let next (z : ℕ → MixedArray A) (n : ℕ) := z (n+1)
  have hNext : Measurable next := measurable_pi_lambda _ (fun n => measurable_pi_apply (n+1))
  have hNth (z : ℕ → MixedArray A) (m n : ℕ) : next^[m] z n = z (n+m) := by
    induction m generalizing n with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',show next (next^[m] z) n = next^[m] z (n+1) from rfl,ih]
      congr 1
      omega
  obtain ⟨r,hr,hred⟩ := bench_iteratedFuture_borelReducible_E1 next hNext
  apply bench_hypersmooth_iff_borelReducible_E1.mpr
  refine ⟨r ∘ code,hr.comp (measurable_pi_lambda _ hCrop),fun x y => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← hred]
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨n,m,hnm⟩ := mixedRecordAt_commonFuture i x y h
    refine ⟨n,m,funext (fun k => ?_)⟩
    rw [hNth,hNth]
    obtain ⟨t,htx,hty⟩ := hnm k
    change forward (mixedRecordAt i x (k+n)) x.val = forward (mixedRecordAt i y (k+m)) y.val
    rw [htx,hty,add_comm a t,add_comm b t,← quadrantForward_add,← quadrantForward_add,h]
  · rintro ⟨n,m,h⟩
    have he := congrFun h 0
    rw [hNth,hNth,zero_add,zero_add] at he
    exact ⟨mixedRecordAt i x n, mixedRecordAt i y m, he⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMixedEnumeration

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMixedCrops
section
                                            
                                     
                                                  

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Set Function

universe u

private def AperiodicSequence {A : Type u} (z : ℕ → A) := ∀ a b : ℕ, a ≠ b → ∃ n, z (n+a) ≠ z (n+b)

private theorem measurableSet_aperiodicSequence {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet {z : ℕ → A | AperiodicSequence z} := by
  have he : {z : ℕ → A | AperiodicSequence z} =
      ⋂ (a : ℕ), ⋂ (b : ℕ), ⋂ (_ : a ≠ b), ⋃ n : ℕ, {z | z (n+a) ≠ z (n+b)} := by
    ext z
    simp [AperiodicSequence]
  rw [he]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun n => (measurableSet_eq_fun
      (measurable_pi_apply (n+a) : Measurable (fun z : ℕ → A => z (n+a)))
      (measurable_pi_apply (n+b))).compl

private def seqNext {A : Type u} (z : {z : ℕ → A // AperiodicSequence z}) :
    {z : ℕ → A // AperiodicSequence z} := ⟨fun n => z.val (n+1),fun a b h => by
  obtain ⟨n,hn⟩ := z.property (a+1) (b+1) (fun e => h (Nat.add_right_cancel e))
  exact ⟨n, by simpa only [add_assoc] using hn⟩⟩

private theorem seqNext_iterate {A : Type u} (z : {z : ℕ → A // AperiodicSequence z}) (m n : ℕ) :
    (seqNext^[m] z).val n = z.val (n+m) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change (seqNext^[m] z).val (n+1) = _
    rw [ih]
    rw [show n+1+m = n+m.succ by omega]

def mixedWideSection {A : Type u} (i : Fin 2) : Set (FreeArray 2 A) :=
  {x | MixedWide x.val ∧ MixedCofinalSide i x.val}

theorem measurableSet_mixedWideSection {A : Type u} [MeasurableSpace A] [MeasurableEq A]
    (i : Fin 2) : MeasurableSet (mixedWideSection (A := A) i) :=
  (measurableSet_mixedWide.inter (measurableSet_mixedCofinalSide i)).preimage measurable_subtype_coe

theorem mixedWideSection_crops {A : Type u} [MeasurableSpace A] [StandardBorelSpace A] (i : Fin 2) :
    SynchronizedCropsOn (mixedWideSection (A := A) i) := by
  let X := mixedWideSection (A := A) i
  let Y := {z : ℕ → MixedArray A // AperiodicSequence z}
  letI : StandardBorelSpace Y := measurableSet_aperiodicSequence.standardBorel
  let lift (x : X) : MixedWideSide i := ⟨x.val.val,x.property⟩
  have hLift : Measurable lift :=
    (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  let pos (n : ℕ) (x : X) := mixedRecordAt i (lift x) n
  have hpos (n : ℕ) : Measurable (pos n) := (measurable_mixedRecordAt i n).comp hLift
  let sample (x : X) (n : ℕ) := forward (pos n x) x.val.val
  have hAp (x : X) : AperiodicSequence (sample x) := by
    intro a b h
    refine ⟨0,fun e => h ?_⟩
    simp only [zero_add] at e
    exact (mixedRecordAt_strictMono i (lift x)).injective
      (congrFun (x.val.property e) i)
  let f (x : X) : Y := ⟨sample x,hAp x⟩
  have hf : Measurable f := by
    refine (measurable_pi_lambda _ fun n => ?_).subtype_mk
    have hShift : Measurable (fun p : Quadrant 2 × MixedArray A => forward p.1 p.2) :=
      measurable_from_prod_countable_right measurable_quadrantForward
    exact hShift.comp ((hpos n).prodMk (measurable_subtype_coe.comp measurable_subtype_coe))
  have hNext : Measurable (@seqNext (MixedArray A)) := by
    have hSeq : Measurable (fun z : Y => fun n : ℕ => z.val (n+1)) :=
      measurable_pi_lambda _ fun n => (measurable_pi_apply (n+1)).comp measurable_subtype_coe
    exact hSeq.subtype_mk
  have hInj (z : Y) : Injective (fun n : ℕ => seqNext^[n] z) := by
    intro a b h
    by_contra he
    obtain ⟨n,hn⟩ := z.property a b he
    exact hn ((seqNext_iterate z a n).symm.trans
      ((congrFun (congrArg Subtype.val h) n).trans (seqNext_iterate z b n)))
  obtain ⟨k,hk,hSync⟩ := exists_aperiodicIterationSynchronization (@seqNext (MixedArray A)) hNext hInj
  refine ⟨fun n x => pos (k n (f x)) x,fun n => ?_,?_⟩
  · have hm : Measurable (fun p : ℕ × X => pos p.1 p.2) := measurable_from_prod_countable_right hpos
    exact hm.comp (((hk n).comp hf).prodMk measurable_id)
  · intro x y h
    obtain ⟨a,b,hab⟩ := h
    obtain ⟨v,w,hvw⟩ := mixedRecordAt_commonFuture i (lift x) (lift y) hab
    have he : seqNext^[v] (f x) = seqNext^[w] (f y) := by
      apply Subtype.ext
      funext n
      rw [seqNext_iterate,seqNext_iterate]
      obtain ⟨t,ht,hu⟩ := hvw n
      change forward (mixedRecordAt i (lift x) (n+v)) x.val.val =
        forward (mixedRecordAt i (lift y) (n+w)) y.val.val
      rw [ht,hu,add_comm a t,add_comm b t,← quadrantForward_add,← quadrantForward_add,hab]
    obtain ⟨N,hN⟩ := hSync (f x) (f y) v w he
    refine ⟨N,fun n hn => ?_⟩
    have hEq := congrFun (congrArg Subtype.val (hN n hn).2) 0
    rw [seqNext_iterate,seqNext_iterate,zero_add,zero_add] at hEq
    exact hEq

def mixedWideFree {A : Type u} : Set (FreeArray 2 A) := {x | MixedWide x.val}

theorem measurableSet_mixedWideFree {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    MeasurableSet (mixedWideFree (A := A)) :=
  measurableSet_mixedWide.preimage measurable_subtype_coe

theorem mixedWideFree_crops {A : Type u} [MeasurableSpace A] [StandardBorelSpace A] :
    SynchronizedCropsOn (mixedWideFree (A := A)) := by
  classical
  let W := mixedWideFree (A := A)
  have chooseSide (x : W) : ∃ i, x.val ∈ mixedWideSection i := by
    obtain ⟨i,hi⟩ := exists_mixedCofinalSide_of_free x.val.val x.val.property
    exact ⟨i,x.property,hi⟩
  have h₁ (x : W) (h : x.val ∉ mixedWideSection 0) : x.val ∈ mixedWideSection 1 := by
    obtain ⟨i,hi⟩ := chooseSide x
    rcases mixedCoord_cases 0 i with e|e
    · exact (h (e ▸ hi)).elim
    · have eh : i = 1 := e
      exact eh ▸ hi
  obtain ⟨c₀,hc₀,hs₀⟩ := mixedWideSection_crops (A := A) 0
  obtain ⟨c₁,hc₁,hs₁⟩ := mixedWideSection_crops (A := A) 1
  let C (n : ℕ) (x : W) :=
    if h : x.val ∈ mixedWideSection 0 then c₀ n ⟨x.val,h⟩ else c₁ n ⟨x.val,h₁ x h⟩
  refine ⟨C,fun n => ?_,?_⟩
  · let T : Set W := Subtype.val ⁻¹' mixedWideSection 0
    have hT : MeasurableSet T := (measurableSet_mixedWideSection 0).preimage measurable_subtype_coe
    have h₀C : Measurable (fun x : T => c₀ n ⟨x.val.val,x.property⟩) :=
      (hc₀ n).comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have h₁C : Measurable (fun x : (Tᶜ : Set W) => c₁ n ⟨x.val.val,h₁ x.val x.property⟩) :=
      (hc₁ n).comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    exact Measurable.dite h₀C h₁C hT
  · intro x y he
    have equiv (i : Fin 2) : x.val ∈ mixedWideSection i ↔ y.val ∈ mixedWideSection i :=
      and_congr (mixedWide_invariant he) (mixedCofinalSide_invariant he x.property i)
    by_cases hx : x.val ∈ mixedWideSection 0
    · have hy := (equiv 0).mp hx
      obtain ⟨N,hN⟩ := hs₀ ⟨x.val,hx⟩ ⟨y.val,hy⟩ he
      exact ⟨N,fun n hn => by simpa only [C,dif_pos hx,dif_pos hy] using hN n hn⟩
    · have hy := mt (equiv 0).mpr hx
      obtain ⟨N,hN⟩ := hs₁ ⟨x.val,h₁ x hx⟩ ⟨y.val,h₁ y hy⟩ he
      exact ⟨N,fun n hn => by simpa only [C,dif_neg hx,dif_neg hy] using hN n hn⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMixedCrops

-- BEGIN COMPLETE MODULE ComparisonProof.BenchMixedEndpoint
section
                                         
                                      

set_option autoImplicit false
open Set Function

namespace HypersmoothCounterexamples.Comparisons

universe u

private noncomputable def mixedFlag {X : Type*} (P : X → Prop) (x : X) : Bool := by
  classical
  exact if P x then true else false

private theorem mixedFlag_measurable {X : Type*} [MeasurableSpace X] {P : X → Prop}
    (hP : MeasurableSet {x | P x}) : Measurable (mixedFlag P) := by
  classical
  exact Measurable.ite hP measurable_const measurable_const

private theorem mixedFlag_eq {X : Type*} {P : X → Prop} {x y : X}
    (h : mixedFlag P x = mixedFlag P y) : P x ↔ P y := by
  classical
  by_cases hx : P x <;> by_cases hy : P y <;> simp_all [mixedFlag]

private def mixedParity (n : ℕ) : Fin 2 := ⟨n%2,Nat.mod_lt _ (by decide)⟩

private def mixedModFour (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩

private abbrev MixedSidePalette := Bool × Fin 4 × (Fin 3 ⊕ Fin 2)

private noncomputable def mixedSidePalette {A : Type u} (x : MixedGood (A := A)) :
    MixedSidePalette :=
  (mixedFlag MixedBad x.val,mixedModFour (mixedRadius x.val),mixedBadColor x)

private theorem mixedSidePalette_measurable {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedSidePalette (A := A)) :=
  ((mixedFlag_measurable measurableSet_mixedBad).comp measurable_subtype_coe).prodMk
    (((measurable_of_countable mixedModFour).comp
      (measurable_mixedRadius.comp measurable_subtype_coe)).prodMk measurable_mixedBadColor)

private theorem mixedSidePalette_proper {A : Type u} {x y : MixedGood (A := A)}
    (hx : MixedLeft x.val) (hy : MixedLeft y.val) (h : MixedArrow x.val y.val) :
    mixedSidePalette x ≠ mixedSidePalette y := by
  intro e
  have flags : MixedBad x.val ↔ MixedBad y.val := mixedFlag_eq (congrArg Prod.fst e)
  by_cases hb : MixedBad x.val
  · exact mixedBadColor_proper hb (flags.mp hb) h (congrArg (fun z => z.2.2) e)
  · exact mixedLeft_regular_separates hx hy hb h (congrArg (fun z => z.2.1.val) e)

private abbrev MixedDefectTags := Bool × Bool × Bool × Bool

private noncomputable def mixedDefectTags {A : Type u} (x : FreeArray 2 A) : MixedDefectTags :=
  (mixedFlag (fun z => mixedRadius z < 2) x, mixedFlag MixedInterior x,
    mixedFlag MixedLeft x, mixedFlag MixedLeft (mixedSwap x))

private theorem mixedDefectTags_measurable {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedDefectTags (A := A)) :=
  (mixedFlag_measurable (measurableSet_lt measurable_mixedRadius measurable_const)).prodMk
    ((mixedFlag_measurable measurableSet_mixedInterior).prodMk
      ((mixedFlag_measurable measurableSet_mixedLeft).prodMk
        ((mixedFlag_measurable measurableSet_mixedLeft).comp measurable_mixedSwap)))

private abbrev MixedWordPalette (A : Type u) := Fin 2 × (A × Fin 2)

private noncomputable def mixedWordPalette {A : Type u} (x : FreeArray 2 A) : MixedWordPalette A :=
  (mixedParity (mixedRadius x), mixedFirstLetter x, mixedParity (firstMixedIndex x))

private theorem mixedWordPalette_measurable {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedWordPalette (A := A)) :=
  ((measurable_of_countable mixedParity).comp measurable_mixedRadius).prodMk
    (measurable_mixedFirstLetter.prodMk ((measurable_of_countable mixedParity).comp
      measurable_firstMixedIndex))

private theorem mixedWordPalette_proper {A : Type u} {x y : FreeArray 2 A}
    (hr : mixedRadius x = mixedRadius y) (h : MixedArrow x y) :
    mixedWordPalette x ≠ mixedWordPalette y := by
  intro e
  exact mixedWordColor_proper hr h (congrArg (fun z => (z.2.1,z.2.2.val)) e)

private abbrev MixedPalette (A : Type u) :=
  MixedDefectTags × MixedWordPalette A × (MixedSidePalette × MixedSidePalette)

private noncomputable def mixedPalette {A : Type u} (x : MixedGood (A := A)) :
    MixedPalette A :=
  (mixedDefectTags x.val,mixedWordPalette x.val,mixedSidePalette x,mixedSidePalette (mixedGoodSwap x))

private theorem mixedPalette_measurable {A : Type u} [MeasurableSpace A] [MeasurableEq A] :
    Measurable (mixedPalette (A := A)) :=
  (mixedDefectTags_measurable.comp measurable_subtype_coe).prodMk
    ((mixedWordPalette_measurable.comp measurable_subtype_coe).prodMk
      (mixedSidePalette_measurable.prodMk (mixedSidePalette_measurable.comp measurable_mixedGoodSwap)))

private theorem mixedPalette_proper {A : Type u} {x y : MixedGood (A := A)}
    (h : MixedArrow x.val y.val) : mixedPalette x ≠ mixedPalette y := by
  intro eq
  have small : mixedRadius x.val < 2 ↔ mixedRadius y.val < 2 :=
    mixedFlag_eq (P := fun z : FreeArray 2 A => mixedRadius z < 2)
      (congrArg (fun z => z.1.1) eq)
  have inner : MixedInterior x.val ↔ MixedInterior y.val :=
    mixedFlag_eq (congrArg (fun z => z.1.2.1) eq)
  have left : MixedLeft x.val ↔ MixedLeft y.val :=
    mixedFlag_eq (congrArg (fun z => z.1.2.2.1) eq)
  have right : MixedLeft (mixedSwap x.val) ↔ MixedLeft (mixedSwap y.val) :=
    mixedFlag_eq (congrArg (fun z => z.1.2.2.2) eq)
  have word := congrArg (fun z => z.2.1) eq
  by_cases hs : mixedRadius x.val < 2
  · have hm : mixedRadius x.val % 2 = mixedRadius y.val % 2 :=
      congrArg (fun z => z.1.val) word
    have hr := small.mp hs
    exact mixedWordPalette_proper (by omega) h word
  by_cases hi : MixedInterior x.val
  · exact mixedWordPalette_proper (mixedInterior_radius_eq hi (inner.mp hi) h) h word
  by_cases hl : MixedLeft x.val
  · exact mixedSidePalette_proper hl (left.mp hl) h (congrArg (fun z => z.2.2.1) eq)
  by_cases hr : MixedLeft (mixedSwap y.val)
  · exact mixedSidePalette_proper hr (right.mpr hr) (mixedSwap_arrow h)
      (congrArg (fun z => z.2.2.2) eq.symm)
  exact mixedBoundary_pair_no_arrow (Nat.le_of_not_gt hs) (Nat.le_of_not_gt (mt small.mpr hs))
    hl hr hi (mt inner.mpr hi) h

theorem mixed_unitDirectionCropDichotomy (A : Type u) [MeasurableSpace A]
    [StandardBorelSpace A] [Finite A] :
    UnitDirectionCropDichotomy A (Pi.single 0 1) (Pi.single 1 1) := by
  classical
  refine ⟨mixedWideFree,measurableSet_mixedWideFree,fun _ _ h => mixedWide_invariant h,
    mixedWideFree_crops,?_⟩
  letI : MeasurableSingletonClass (Fin 3 ⊕ Fin 2) :=
    ⟨fun z => measurableSet_sum_iff.mpr
      ⟨(Set.to_countable (Sum.inl ⁻¹' {z})).measurableSet,
        (Set.to_countable (Sum.inr ⁻¹' {z})).measurableSet⟩⟩
  letI : Fintype (MixedPalette A) := Fintype.ofFinite _
  let label := Fintype.equivFin (MixedPalette A)
  refine ⟨_,label ∘ mixedPalette,(measurable_of_countable label).comp mixedPalette_measurable,?_⟩
  intro x y h eq
  have p : mixedEast = Pi.single 0 1 := by
    funext i
    fin_cases i <;> simp [mixedEast]
  have q : mixedNorth = Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp [mixedNorth]
  have hArrow : MixedArrow x.val y.val := Subtype.ext (by
    change forward mixedEast x.val.val = forward mixedNorth y.val.val
    simpa only [p,q] using h)
  exact mixedPalette_proper hArrow (label.injective eq)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchMixedEndpoint

-- BEGIN COMPLETE MODULE ComparisonProof.BenchGreedyMarkers
section
                                         

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

section Greedy

variable {V : Type*} (active : V → Prop) (Adj : V → V → Prop) (color : V → ℕ)

/-- After stage `n`, the first `n` colors have been considered. -/
def greedyMarker : ℕ → V → Prop
  | 0, _ => False
  | n + 1, u => greedyMarker n u ∨
      (active u ∧ color u = n ∧ ∀ v, Adj u v → ¬ greedyMarker n v)

theorem greedyMarker_mono (u : V) : Monotone (fun n => greedyMarker active Adj color n u) :=
  monotone_nat_of_le_succ fun _ => Or.inl

theorem greedyMarker_active {n : ℕ} {u : V} (h : greedyMarker active Adj color n u) :
    active u := by
  induction n with
  | zero => exact h.elim
  | succ n ih => exact h.elim ih And.left

theorem greedyMarker_separated (hSymm : Symmetric Adj)
    (hProper : ∀ u v, active u → active v → Adj u v → color u ≠ color v)
    {n : ℕ} {u v : V} (hu : greedyMarker active Adj color n u)
    (hv : greedyMarker active Adj color n v) : ¬ Adj u v := by
  intro huv
  induction n with
  | zero => exact hu
  | succ n ih =>
    rcases hu with hu | ⟨hau, hcu, hnu⟩ <;> rcases hv with hv | ⟨hav, hcv, hnv⟩
    · exact ih hu hv
    · exact hnv u (hSymm huv) hu
    · exact hnu v huv hv
    · exact hProper u v hau hav huv (hcu.trans hcv.symm)

theorem greedyMarker_dominate {m : ℕ} {u : V} (hu : active u) (hcu : color u < m) :
    greedyMarker active Adj color m u ∨
      ∃ v, Adj u v ∧ greedyMarker active Adj color m v := by
  classical
  by_cases he : ∃ v, Adj u v ∧ greedyMarker active Adj color (color u) v
  · obtain ⟨v, hv, hmv⟩ := he
    exact Or.inr ⟨v, hv, greedyMarker_mono active Adj color v hcu.le hmv⟩
  · apply Or.inl
    apply greedyMarker_mono active Adj color u (Nat.succ_le_of_lt hcu)
    exact Or.inr ⟨hu, rfl, fun v hv hm => he ⟨v,hv,hm⟩⟩

theorem greedyMarker_measurable {X : Type*} [MeasurableSpace X] [Countable V]
    (colors : X → V → ℕ) (hColors : ∀ u, Measurable (fun x => colors x u))
    (n : ℕ) (u : V) : MeasurableSet {x | greedyMarker active Adj (colors x) n u} := by
  classical
  induction n generalizing u with
  | zero => exact MeasurableSet.empty
  | succ n ih =>
    have heq : {x | greedyMarker active Adj (colors x) (n+1) u} =
        {x | greedyMarker active Adj (colors x) n u} ∪
          ({x | active u} ∩ ({x | colors x u = n} ∩
            ⋂ v : V, ⋂ _ : Adj u v, {x | ¬ greedyMarker active Adj (colors x) n v})) := by
      ext x
      simp only [greedyMarker, mem_setOf_eq, mem_union, mem_inter_iff, mem_iInter]
    rw [heq]
    exact (ih u).union ((MeasurableSet.const _).inter
      ((measurableSet_eq_fun (hColors u) measurable_const).inter
        (MeasurableSet.iInter (fun v => MeasurableSet.iInter (fun _ => (ih v).compl)))))

end Greedy

/-- Relabeling vertices commutes with the greedy stages. -/
theorem greedyMarker_transport {V W : Type*} (e : V ≃ W)
    {A : V → Prop} {B : W → Prop}
    {R : V → V → Prop} {S : W → W → Prop} {c : V → ℕ} {d : W → ℕ}
    (hA : ∀ v, A v ↔ B (e v)) (hR : ∀ u v, R u v ↔ S (e u) (e v))
    (hc : ∀ v, c v = d (e v)) (n : ℕ) (u : V) :
    greedyMarker A R c n u ↔ greedyMarker B S d n (e u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    apply or_congr (ih u)
    apply and_congr (hA u)
    apply and_congr (by rw [hc u])
    constructor
    · intro h v hv
      obtain ⟨w,rfl⟩ := e.surjective v
      exact fun hw => h w ((hR u w).mpr hv) ((ih w).mpr hw)
    · intro h v hv
      exact fun hw => h (e v) ((hR u v).mp hv) ((ih v).mp hw)

section Local

variable {V : Type*} (d : V → V → ℕ)
variable (hSelf : ∀ v, d v v = 0) (hTri : ∀ x y z, d x z ≤ d x y + d y z)
variable (r : ℕ)

include hSelf hTri

/-- Changes to sites outside the ball of radius `n * r` leave the
stage-`n` decision at its center unchanged. -/
theorem greedyMarker_local {A B : V → Prop} {c e : V → ℕ} (n : ℕ) (u : V)
    (hAgree : ∀ v, d u v ≤ n * r → (A v ↔ B v) ∧ c v = e v) :
    greedyMarker A (fun x y => x ≠ y ∧ d x y ≤ r) c n u ↔
      greedyMarker B (fun x y => x ≠ y ∧ d x y ≤ r) e n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have hc := hAgree u (by rw [hSelf]; exact Nat.zero_le _)
    have h0 (v : V) (hv : d u v ≤ n*r) := hAgree v
      (hv.trans (Nat.mul_le_mul_right r (Nat.le_succ n)))
    have h1 (v : V) (hv : d u v ≤ r) (w : V) (hw : d v w ≤ n*r) :
        (A w ↔ B w) ∧ c w = e w :=
      hAgree w ((hTri u v w).trans (by
        rw [Nat.succ_mul]
        omega))
    change (greedyMarker A _ c n u ∨
      (A u ∧ c u = n ∧ ∀ v, _ → ¬ greedyMarker A _ c n v)) ↔
      (greedyMarker B _ e n u ∨
      (B u ∧ e u = n ∧ ∀ v, _ → ¬ greedyMarker B _ e n v))
    exact or_congr (ih u h0) (and_congr hc.1 (and_congr (by rw [hc.2])
      (forall_congr' (fun v => forall_congr' (fun hv => (ih v (h1 v hv.2)).not)))))

end Local

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchGreedyMarkers

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPlanarMarkers
section
                                         
                                   

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

abbrev PlaneLattice := Fin 2 → ℤ

def rectDist (u v : PlaneLattice) : ℕ :=
  max (Int.natAbs (u 0 - v 0)) (Int.natAbs (u 1 - v 1))

theorem rectDist_le {u v : PlaneLattice} {r : ℕ} :
    rectDist u v ≤ r ↔ ∀ i, |u i - v i| ≤ (r : ℤ) := by
  have he (x : ℤ) : x.natAbs ≤ r ↔ |x| ≤ (r : ℤ) := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  constructor
  · intro h i
    have h₀ : Int.natAbs (u 0 - v 0) ≤ r := (le_max_left _ _).trans h
    have h₁ : Int.natAbs (u 1 - v 1) ≤ r := (le_max_right _ _).trans h
    fin_cases i
    · exact (he _).mp h₀
    · exact (he _).mp h₁
  · intro h
    exact max_le ((he _).mpr (h 0)) ((he _).mpr (h 1))

@[simp] theorem rectDist_self (u : PlaneLattice) : rectDist u u = 0 := by simp [rectDist]

theorem rectDist_symm (u v : PlaneLattice) : rectDist u v = rectDist v u := by
  apply Nat.le_antisymm
  · exact rectDist_le.mpr (fun i => by rw [abs_sub_comm]; exact rectDist_le.mp le_rfl i)
  · exact rectDist_le.mpr (fun i => by rw [abs_sub_comm]; exact rectDist_le.mp le_rfl i)

theorem rectDist_triangle (u v w : PlaneLattice) :
    rectDist u w ≤ rectDist u v + rectDist v w := by
  apply rectDist_le.mpr
  intro i
  rw [show u i - w i = (u i - v i) + (v i - w i) by abel, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (rectDist_le.mp le_rfl i) (rectDist_le.mp le_rfl i))

theorem rectDist_add_right (u v t : PlaneLattice) : rectDist (u+t) (v+t) = rectDist u v := by
  simp [rectDist, Pi.add_apply]

def planarSite (u : PlaneLattice) : Quadrant 2 := fun i => (u i).toNat

theorem integralSite_planarSite {u : PlaneLattice} (hu : ∀ i, 0 ≤ u i) :
    integralSite (planarSite u) = u :=
  funext fun i => Int.toNat_of_nonneg (hu i)

@[simp] theorem planarSite_integralSite (u : Quadrant 2) : planarSite (integralSite u) = u :=
  funext fun _ => Int.toNat_natCast _

def PlanarActive (Λ : AddSubgroup PlaneLattice) (p u : PlaneLattice) : Prop :=
  (∀ i, 0 ≤ u i) ∧ u - p ∈ Λ

section Marker

variable {X : Type*} [AddAction (Quadrant 2) X]
variable (Λ : AddSubgroup PlaneLattice)
variable (color : X → ℕ) (r m : ℕ)

def HasPlanarMarker (x : X) (p u : PlaneLattice) : Prop :=
  greedyMarker (PlanarActive Λ p) (fun v w => v ≠ w ∧ rectDist v w ≤ r)
    (fun v => color (planarSite v +ᵥ x)) m u

theorem planarMarker_active {x : X} {p u : PlaneLattice}
    (h : HasPlanarMarker Λ color r m x p u) : PlanarActive Λ p u :=
  greedyMarker_active _ _ _ h

theorem planarMarker_measurable [MeasurableSpace X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x)) (hC : Measurable color)
    (p u : PlaneLattice) : MeasurableSet {x | HasPlanarMarker Λ color r m x p u} :=
  greedyMarker_measurable _ _ _ (fun i => hC.comp (hT (planarSite i))) m u

theorem planarMarker_nearby (hC : ∀ x, color x < m) (x : X) (p : Quadrant 2) :
    ∃ u : PlaneLattice, rectDist (integralSite p) u ≤ r ∧
      HasPlanarMarker Λ color r m x (integralSite p) u := by
  have hp : PlanarActive Λ (integralSite p) (integralSite p) :=
    ⟨fun _ => Int.natCast_nonneg _, by rw [sub_self]; exact Λ.zero_mem⟩
  obtain h | ⟨u,hu,hum⟩ := greedyMarker_dominate _ (fun v w => v ≠ w ∧ rectDist v w ≤ r)
    (fun v => color (planarSite v +ᵥ x)) hp (hC (planarSite (integralSite p) +ᵥ x))
  · exact ⟨integralSite p, by simp, h⟩
  · exact ⟨u,hu.2,hum⟩

theorem planarMarker_separation
    (hProper : ∀ x y : X, ∀ a b : Quadrant 2,
      (∀ i, a i ≤ r) → (∀ i, b i ≤ r) →
      a +ᵥ x = b +ᵥ y → cropDifference a b ∈ Λ → a ≠ b → color x ≠ color y)
    {x : X} {p u v : PlaneLattice} (hu : HasPlanarMarker Λ color r m x p u)
    (hv : HasPlanarMarker Λ color r m x p v) (hn : u ≠ v) : r < rectDist u v := by
  have hProper' (u v : PlaneLattice) (hu : PlanarActive Λ p u) (hv : PlanarActive Λ p v)
      (had : u ≠ v ∧ rectDist u v ≤ r) : color (planarSite u +ᵥ x) ≠ color (planarSite v +ᵥ x) := by
    let a : Quadrant 2 := fun i => max (planarSite u i) (planarSite v i) - planarSite u i
    let b : Quadrant 2 := fun i => max (planarSite u i) (planarSite v i) - planarSite v i
    have ha (i : Fin 2) : a i + planarSite u i = max (planarSite u i) (planarSite v i) :=
      Nat.sub_add_cancel (le_max_left _ _)
    have hb (i : Fin 2) : b i + planarSite v i = max (planarSite u i) (planarSite v i) :=
      Nat.sub_add_cancel (le_max_right _ _)
    have hui (i : Fin 2) : (planarSite u i : ℤ) = u i := Int.toNat_of_nonneg (hu.1 i)
    have hvi (i : Fin 2) : (planarSite v i : ℤ) = v i := Int.toNat_of_nonneg (hv.1 i)
    have hD (i : Fin 2) := abs_le.mp (rectDist_le.mp had.2 i)
    have hMax : a + planarSite u = b + planarSite v :=
      funext fun i => (ha i).trans (hb i).symm
    refine hProper _ _ a b (fun i => ?_) (fun i => ?_)
      (by rw [← add_vadd, ← add_vadd, hMax]) ?_ ?_
    · have hi := hD i
      have uI := hui i
      have vI := hvi i
      change max (planarSite u i) (planarSite v i) - planarSite u i ≤ r
      omega
    · have hi := hD i
      have uI := hui i
      have vI := hvi i
      change max (planarSite u i) (planarSite v i) - planarSite v i ≤ r
      omega
    · have heq : cropDifference a b = (v-p) - (u-p) := by
        funext i
        have h := congrFun hMax i
        change a i + planarSite u i = b i + planarSite v i at h
        have uI := hui i
        have vI := hvi i
        change (a i : ℤ) - b i = (v i-p i) - (u i-p i)
        omega
      rw [heq]
      exact Λ.sub_mem hv.2 hu.2
    · intro heq
      apply had.1
      rw [heq] at hMax
      have hN := add_left_cancel hMax
      exact (integralSite_planarSite hu.1).symm.trans
        ((congrArg integralSite hN).trans (integralSite_planarSite hv.1))
  apply lt_of_not_ge
  intro h
  exact greedyMarker_separated _ _ _ (fun v w hvw => ⟨hvw.1.symm,
    rectDist_symm v w ▸ hvw.2⟩) hProper' hu hv ⟨hn,h⟩

theorem planarMarker_local {x y : X} {p q t u : PlaneLattice}
    (hLocal : ∀ v, rectDist p v ≤ (m+1)*r →
      (PlanarActive Λ p v ↔ PlanarActive Λ q (v+t)) ∧
      color (planarSite v +ᵥ x) = color (planarSite (v+t) +ᵥ y))
    (hu : rectDist p u ≤ r) :
    (HasPlanarMarker Λ color r m x p u ↔ HasPlanarMarker Λ color r m y q (u+t)) := by
  have hLocal' (v : PlaneLattice) (hv : rectDist u v ≤ m*r) :=
    hLocal v ((rectDist_triangle p u v).trans (by rw [Nat.succ_mul]; omega))
  apply (greedyMarker_local rectDist rectDist_self rectDist_triangle r m u hLocal').trans
  apply greedyMarker_transport (Equiv.addRight t)
  · exact fun _ => Iff.rfl
  · intro a b
    change (a ≠ b ∧ rectDist a b ≤ r) ↔ (a+t ≠ b+t ∧ rectDist (a+t) (b+t) ≤ r)
    rw [rectDist_add_right]
    exact and_congr (not_congr
      (show a = b ↔ a+t = b+t from ⟨fun h => by rw [h], add_right_cancel⟩)) Iff.rfl
  · exact fun _ => rfl

end Marker

section Select

variable {X : Type*} [AddAction (Quadrant 2) X]
variable (Λ : AddSubgroup PlaneLattice) (color : X → ℕ) (r m : ℕ)

private noncomputable def planeEnum : ℕ → PlaneLattice :=
  Classical.choose (exists_surjective_nat PlaneLattice)

private theorem planeEnum_surj : Surjective planeEnum :=
  Classical.choose_spec (exists_surjective_nat PlaneLattice)

private def MarkerCandidate (x : X) (p : Quadrant 2) (k : ℕ) : Prop :=
  rectDist (integralSite p) (integralSite p + planeEnum k) ≤ r ∧
    HasPlanarMarker Λ color r m x (integralSite p) (integralSite p + planeEnum k)

private theorem markerCandidate_exists (hC : ∀ x, color x < m) (x : X) (p : Quadrant 2) :
    ∃ k, MarkerCandidate Λ color r m x p k := by
  obtain ⟨u,hu,hm⟩ := planarMarker_nearby Λ color r m hC x p
  obtain ⟨k,hk⟩ := planeEnum_surj (u - integralSite p)
  have heq : integralSite p + planeEnum k = u := by rw [hk]; abel
  exact ⟨k,⟨heq.symm ▸ hu,heq.symm ▸ hm⟩⟩

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Choose the first offset in a fixed enumeration whose nearby site is a marker. -/
def selectedPlanarSite (hC : ∀ x, color x < m) (x : X) (p : Quadrant 2) : PlaneLattice :=
  integralSite p + planeEnum (Nat.find (markerCandidate_exists Λ color r m hC x p))

theorem selectedPlanarSite_spec (hC : ∀ x, color x < m) (x : X) (p : Quadrant 2) :
    rectDist (integralSite p) (selectedPlanarSite Λ color r m hC x p) ≤ r ∧
      HasPlanarMarker Λ color r m x (integralSite p) (selectedPlanarSite Λ color r m hC x p) :=
  Nat.find_spec (markerCandidate_exists Λ color r m hC x p)

theorem selectedPlanarSite_measurable [MeasurableSpace X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x)) (hColor : Measurable color)
    (hC : ∀ x, color x < m) :
    Measurable (fun p : X × Quadrant 2 => selectedPlanarSite Λ color r m hC p.1 p.2) := by
  apply measurable_from_prod_countable_left
  intro p
  have hK : Measurable (fun x => Nat.find (markerCandidate_exists Λ color r m hC x p)) :=
    measurable_find (fun x => markerCandidate_exists Λ color r m hC x p) (fun k =>
      (MeasurableSet.const _).inter
        (planarMarker_measurable Λ color r m hT hColor _ _))
  exact (measurable_of_countable (fun k : ℕ => integralSite p + planeEnum k)).comp hK

theorem selectedPlanarSite_translate (hC : ∀ x, color x < m) {x y : X}
    {p q : Quadrant 2} {t : PlaneLattice} (hpq : integralSite p + t = integralSite q)
    (hLocal : ∀ v, rectDist (integralSite p) v ≤ (m+1)*r →
      (PlanarActive Λ (integralSite p) v ↔ PlanarActive Λ (integralSite q) (v+t)) ∧
      color (planarSite v +ᵥ x) = color (planarSite (v+t) +ᵥ y)) :
    selectedPlanarSite Λ color r m hC x p + t = selectedPlanarSite Λ color r m hC y q := by
  have hTest (k : ℕ) : MarkerCandidate Λ color r m x p k ↔ MarkerCandidate Λ color r m y q k := by
    have heq : (integralSite p + planeEnum k) + t = integralSite q + planeEnum k := by
      rw [← hpq]
      abel
    have hd : rectDist (integralSite p) (integralSite p + planeEnum k) =
        rectDist (integralSite q) (integralSite q + planeEnum k) := by
      rw [← heq, ← hpq, rectDist_add_right]
    simp only [MarkerCandidate]
    constructor
    · rintro ⟨hr,hm⟩
      exact ⟨hd ▸ hr, heq ▸ (planarMarker_local Λ color r m hLocal hr).mp hm⟩
    · rintro ⟨hr,hm⟩
      have h := hd.symm ▸ hr
      exact ⟨h,(planarMarker_local Λ color r m hLocal h).mpr (heq.symm ▸ hm)⟩
  let i := Nat.find (markerCandidate_exists Λ color r m hC x p)
  let j := Nat.find (markerCandidate_exists Λ color r m hC y q)
  have hij : i = j := le_antisymm
    (Nat.find_min' _ ((hTest j).mpr (Nat.find_spec _)))
    (Nat.find_min' _ ((hTest i).mp (Nat.find_spec _)))
  change integralSite p + planeEnum i + t = integralSite q + planeEnum j
  rw [hij, ← hpq]
  abel

end

end Select

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPlanarMarkers

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPlanarTrajectory
section
                                         

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

theorem rectDist_sub_origin (u v : PlaneLattice) :
    rectDist 0 (v-u) = rectDist u v := by
  have h := rectDist_add_right (0 : PlaneLattice) (v-u) u
  simpa using h.symm

theorem rectDist_add_bound (u v : PlaneLattice) :
    rectDist 0 (u+v) ≤ rectDist 0 u + rectDist 0 v := by
  have h := rectDist_triangle 0 u (v+u)
  have he := rectDist_add_right 0 v u
  rw [zero_add] at he
  rw [he, add_comm v u] at h
  exact h

section

variable {X : Type*} [AddAction (Quadrant 2) X]

structure PlanarTrajectory (X : Type*) [AddAction (Quadrant 2) X] where
  subgroup : AddSubgroup PlaneLattice
  radius : ℕ → ℕ
  size : ℕ → ℕ
  palette : ℕ → X → ℕ
  limit : ℕ → ℕ
  inPalette : ∀ n x, palette n x < limit n
  chart : ℕ → X → Quadrant 2
  chart_mono : ∀ n x, chart n x ≤ chart (n+1) x

namespace PlanarTrajectory

variable (D : PlanarTrajectory X)

def cropStep (n : ℕ) (x : X) : Quadrant 2 := D.chart (n+1) x - D.chart n x

theorem cropStep_add (n : ℕ) (x : X) : D.cropStep n x + D.chart n x = D.chart (n+1) x :=
  funext fun i => Nat.sub_add_cancel (D.chart_mono n x i)

noncomputable def pos : ℕ → X → Quadrant 2
  | 0, _ => 0
  | n + 1, x =>
    let y := pos n x +ᵥ x
    let p := D.cropStep n x
    let u := selectedPlanarSite D.subgroup (D.palette n) (D.radius n) (D.limit n)
      (D.inPalette n) y p
    pos n x + planarSite u

noncomputable def state (n : ℕ) (x : X) : X := D.pos n x +ᵥ x

noncomputable def offset (n : ℕ) (x : X) : PlaneLattice :=
  integralSite (D.pos n x) - integralSite (D.chart n x)

noncomputable def marked (n : ℕ) (x : X) : PlaneLattice :=
  selectedPlanarSite D.subgroup (D.palette n) (D.radius n) (D.limit n) (D.inPalette n)
    (D.state n x) (D.cropStep n x)

theorem marked_spec (n : ℕ) (x : X) :
    rectDist (integralSite (D.cropStep n x)) (D.marked n x) ≤ D.radius n ∧
      HasPlanarMarker D.subgroup (D.palette n) (D.radius n) (D.limit n)
        (D.state n x) (integralSite (D.cropStep n x)) (D.marked n x) :=
  selectedPlanarSite_spec _ _ _ _ _ _ _

theorem marked_active (n : ℕ) (x : X) :
    PlanarActive D.subgroup (integralSite (D.cropStep n x)) (D.marked n x) :=
  planarMarker_active _ _ _ _ (D.marked_spec n x).2

theorem state_succ (n : ℕ) (x : X) :
    D.state (n+1) x = planarSite (D.marked n x) +ᵥ D.state n x := by
  change (D.pos n x + planarSite (D.marked n x)) +ᵥ x = _
  rw [add_comm, add_vadd]
  rfl

theorem pos_succ_integral (n : ℕ) (x : X) :
    integralSite (D.pos (n+1) x) = integralSite (D.pos n x) + D.marked n x := by
  change integralSite (D.pos n x + planarSite (D.marked n x)) = _
  rw [integralSite_add, integralSite_planarSite (D.marked_active n x).1]

theorem offset_succ (n : ℕ) (x : X) :
    D.offset (n+1) x = D.offset n x + (D.marked n x - integralSite (D.cropStep n x)) := by
  simp only [offset, pos_succ_integral]
  rw [← D.cropStep_add n x, integralSite_add]
  abel

theorem offset_mem (hA₀ : ∀ x, D.chart 0 x = 0) (n : ℕ) (x : X) :
    D.offset n x ∈ D.subgroup := by
  induction n with
  | zero => simp [offset, pos, hA₀]
  | succ n ih =>
    rw [offset_succ]
    exact D.subgroup.add_mem ih (D.marked_active n x).2

theorem offset_bound (hA₀ : ∀ x, D.chart 0 x = 0) (hS₀ : D.size 0 = 0)
    (hS : ∀ n, D.size (n+1) = D.size n + D.radius n) (n : ℕ) (x : X) :
    rectDist 0 (D.offset n x) ≤ D.size n := by
  induction n with
  | zero => simp [offset, pos, hA₀, hS₀]
  | succ n ih =>
    rw [offset_succ,hS]
    have hb := rectDist_add_bound (D.offset n x) (D.marked n x - integralSite (D.cropStep n x))
    exact hb.trans (add_le_add ih (by rw [rectDist_sub_origin]; exact (D.marked_spec n x).1))

section Measurable

variable [MeasurableSpace X]

theorem state_measurable
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (hC : ∀ n, Measurable (D.palette n)) (hA : ∀ n, Measurable (D.chart n))
    (n : ℕ) : Measurable (D.state n) := by
  have ht : Measurable (fun q : Quadrant 2 × X => q.1 +ᵥ q.2) :=
    measurable_from_prod_countable_right hT
  induction n with
  | zero =>
    have hState : D.state 0 = (id : X → X) := by
      ext x
      change D.pos 0 x +ᵥ x = x
      simp [pos]
    rw [hState]
    exact measurable_id
  | succ n ih =>
    have hp : Measurable (D.cropStep n) := (measurable_of_countable
      (fun q : Quadrant 2 × Quadrant 2 => q.1 - q.2)).comp ((hA (n+1)).prodMk (hA n))
    have hm : Measurable (D.marked n) :=
      (selectedPlanarSite_measurable _ _ _ _ hT (hC n) _).comp (ih.prodMk hp)
    rw [show D.state (n+1) = fun x => planarSite (D.marked n x) +ᵥ D.state n x from
      funext (D.state_succ n)]
    exact ht.comp (((measurable_of_countable planarSite).comp hm).prodMk ih)

end Measurable

end PlanarTrajectory

end

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPlanarTrajectory

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPlanarChartTransfer
section
                                            

set_option autoImplicit false

open Function

namespace HypersmoothCounterexamples.Comparisons.PlanarTrajectory

variable {X : Type*} [AddAction (Quadrant 2) X] (D : PlanarTrajectory X)

noncomputable def translatedCenter (n : ℕ) (y : X) (Δ : PlaneLattice) : PlaneLattice :=
  integralSite (D.cropStep n y) + (integralSite (D.pos n y) + Δ)

noncomputable def translatedMarker (n : ℕ) (y : X) (Δ : PlaneLattice) : PlaneLattice :=
  integralSite (D.pos (n+1) y) + Δ

theorem translatedCenter_eq (n : ℕ) (y : X) (Δ : PlaneLattice) :
    D.translatedCenter n y Δ = integralSite (D.chart (n+1) y) + D.offset n y + Δ := by
  unfold translatedCenter offset
  rw [← D.cropStep_add n y, integralSite_add]
  abel

theorem translatedMarker_eq (n : ℕ) (y : X) (Δ : PlaneLattice) :
    D.translatedMarker n y Δ = D.marked n y + (integralSite (D.pos n y) + Δ) := by
  rw [translatedMarker, D.pos_succ_integral n y]
  abel

theorem translatedMarker_near (n : ℕ) (y : X) (Δ : PlaneLattice) :
    rectDist (D.translatedCenter n y Δ) (D.translatedMarker n y Δ) ≤ D.radius n := by
  rw [translatedCenter, translatedMarker_eq, rectDist_add_right]
  exact (D.marked_spec n y).1

/-- A large step puts the whole determining window in the common future
of the two charts. Its marker can then be computed in the other chart. -/
theorem transfer_chart (n : ℕ) {x y : X} {a b : Quadrant 2}
    (hab : a +ᵥ x = b +ᵥ y)
    (hDeep : ∀ i, b i + (D.limit n + 1)*D.radius n ≤ D.cropStep n y i) :
    let Δ := cropDifference a b
    HasPlanarMarker D.subgroup (D.palette n) (D.radius n) (D.limit n)
      x (D.translatedCenter n y Δ) (D.translatedMarker n y Δ) ∧
      D.state (n+1) y = planarSite (D.translatedMarker n y Δ) +ᵥ x := by
  let Δ := cropDifference a b
  let p := D.cropStep n y
  let t := integralSite (D.pos n y) + Δ
  let q := planarSite (integralSite p + t)
  let R := (D.limit n+1)*D.radius n
  have hWindow (u : PlaneLattice) (hu : rectDist (integralSite p) u ≤ R) :
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ (u+t) i) ∧
        planarSite u +ᵥ D.state n y = planarSite (u+t) +ᵥ x := by
    have hPos (i : Fin 2) : (b i : ℤ) ≤ u i := by
      have h := abs_le.mp (rectDist_le.mp hu i)
      have hi := hDeep i
      change (b i + R : ℕ) ≤ p i at hi
      change - (R : ℤ) ≤ (p i : ℤ) - u i ∧ (p i : ℤ) - u i ≤ R at h
      omega
    have hU (i : Fin 2) : 0 ≤ u i := (Int.natCast_nonneg _).trans (hPos i)
    let v : Quadrant 2 := planarSite u + D.pos n y - b
    have hB : v+b = planarSite u + D.pos n y := by
      funext i
      have hb := hPos i
      have hUi : (planarSite u i : ℤ) = u i := Int.toNat_of_nonneg (hU i)
      change (planarSite u i + D.pos n y i - b i) + b i = planarSite u i + D.pos n y i
      omega
    have hA : integralSite (v+a) = u+t := by
      have hv := congrArg integralSite hB
      rw [integralSite_add, integralSite_add, integralSite_planarSite hU] at hv
      change integralSite (v+a) = u + (integralSite (D.pos n y) +
        (integralSite a - integralSite b))
      rw [integralSite_add]
      calc
        _ = (integralSite v + integralSite b) + integralSite a - integralSite b := by abel
        _ = _ := by rw [hv]; abel
    have hUT (i : Fin 2) : 0 ≤ (u+t) i := by rw [← hA]; exact Int.natCast_nonneg _
    refine ⟨hU,hUT,?_⟩
    have heq : planarSite (u+t) = v+a := by rw [← hA, planarSite_integralSite]
    rw [state, ← add_vadd, ← hB, add_vadd, heq, add_vadd, hab]
  have hpq : integralSite p+t = integralSite q :=
    (integralSite_planarSite (hWindow (integralSite p) (by simp)).2.1).symm
  have hLocal (u : PlaneLattice) (hu : rectDist (integralSite p) u ≤ R) :
      (PlanarActive D.subgroup (integralSite p) u ↔ PlanarActive D.subgroup (integralSite q) (u+t)) ∧
      D.palette n (planarSite u +ᵥ D.state n y) = D.palette n (planarSite (u+t) +ᵥ x) := by
    obtain ⟨hU,hUT,hState⟩ := hWindow u hu
    have heq : (u+t)-integralSite q = u-integralSite p := by rw [← hpq]; abel
    exact ⟨⟨fun hu => ⟨hUT, heq ▸ hu.2⟩, fun hu => ⟨hU, heq.symm ▸ hu.2⟩⟩,
      congrArg (D.palette n) hState⟩
  have hChoice := selectedPlanarSite_translate D.subgroup (D.palette n) (D.radius n) (D.limit n)
    (D.inPalette n) hpq hLocal
  have heq : D.translatedMarker n y Δ =
      selectedPlanarSite D.subgroup (D.palette n) (D.radius n) (D.limit n) (D.inPalette n) x q := by
    rw [D.translatedMarker_eq]
    exact hChoice
  refine ⟨?_,?_⟩
  · have hQ : D.translatedCenter n y Δ = integralSite q := hpq
    rw [hQ, heq]
    exact (selectedPlanarSite_spec _ _ _ _ _ _ _).2
  · rw [D.state_succ n y, D.translatedMarker_eq]
    exact (hWindow (D.marked n y) ((D.marked_spec n y).1.trans
      (by dsimp [R]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))).2.2

/-- Marker decisions depend on the coset and its labels, so changing the
center within the same coset preserves marker membership. -/
theorem marker_change_center {n : ℕ} {x : X} {p q u : PlaneLattice}
    (h : q-p ∈ D.subgroup) :
    HasPlanarMarker D.subgroup (D.palette n) (D.radius n) (D.limit n) x p u ↔
      HasPlanarMarker D.subgroup (D.palette n) (D.radius n) (D.limit n) x q u := by
  have he : PlanarActive D.subgroup p = PlanarActive D.subgroup q := by
    funext a
    apply propext
    refine and_congr Iff.rfl ⟨fun hp => ?_,fun hq => ?_⟩
    · have heq : a-q = (a-p)-(q-p) := by abel
      rw [heq]
      exact D.subgroup.sub_mem hp h
    · have heq : a-p = (a-q)+(q-p) := by abel
      rw [heq]
      exact D.subgroup.add_mem hq h
  unfold HasPlanarMarker
  rw [he]

end HypersmoothCounterexamples.Comparisons.PlanarTrajectory

end
-- END COMPLETE MODULE ComparisonProof.BenchPlanarChartTransfer

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPlanarMarkerPacking
section
                                         

set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

private def packingCoord (r : ℕ) (a u : ℤ) : ℕ :=
  (u - a + (2*r : ℕ)).toNat / (r+1)

private theorem packingCode_lt (r : ℕ) {a u : ℤ}
    (h : |a-u| ≤ ((2*r : ℕ) : ℤ)) : packingCoord r a u < 5 := by
  have hh := abs_le.mp h
  have hBounds : (u - a + (2*r : ℕ)).toNat ≤ 4*r := by
    push_cast
    omega
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
  omega

private theorem packingCoord_eq {r : ℕ} {a u v : ℤ}
    (hu : |a-u| ≤ ((2*r : ℕ) : ℤ)) (hv : |a-v| ≤ ((2*r : ℕ) : ℤ))
    (hEq : packingCoord r a u = packingCoord r a v) : |u-v| ≤ (r : ℤ) := by
  let i := (u - a + (2*r : ℕ)).toNat
  let j := (v - a + (2*r : ℕ)).toNat
  change i / (r + 1) = j / (r + 1) at hEq
  have hi : i % (r+1) + (r+1) * (i / (r+1)) = i := Nat.mod_add_div _ _
  have hj : j % (r+1) + (r+1) * (i / (r+1)) = j := by rw [hEq]; exact Nat.mod_add_div _ _
  have hi' : i % (r+1) ≤ r := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have hj' : j % (r+1) ≤ r := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  have hI : (i : ℤ) = u - a + (2*r : ℕ) :=
    Int.toNat_of_nonneg (by obtain ⟨lo,hi⟩ := abs_le.mp hu; push_cast; omega)
  have hJ : (j : ℤ) = v - a + (2*r : ℕ) :=
    Int.toNat_of_nonneg (by obtain ⟨lo,hi⟩ := abs_le.mp hv; push_cast; omega)
  rw [abs_le]
  constructor <;> omega

/-- Among 26 square-lattice points within distance `2r` of one center,
two are at distance at most `r`. -/
theorem bench_pack_rect (r : ℕ) (p : PlaneLattice) (u : Fin 26 → PlaneLattice)
    (hNear : ∀ j, rectDist p (u j) ≤ 2*r) :
    ∃ i j, i ≠ j ∧ rectDist (u i) (u j) ≤ r := by
  classical
  let code (j : Fin 26) (i : Fin 2) : Fin 5 :=
    ⟨packingCoord r (p i) (u j i), packingCode_lt r (rectDist_le.mp (hNear j) i)⟩
  have hNonInj : ¬ Injective code := by
    intro h
    have hcard := Fintype.card_le_of_injective code h
    norm_num [Fintype.card_fun] at hcard
  unfold Injective at hNonInj
  push Not at hNonInj
  obtain ⟨i,j,heq,hne⟩ := hNonInj
  refine ⟨i,j,hne,rectDist_le.mpr (fun k => ?_)⟩
  exact packingCoord_eq (rectDist_le.mp (hNear i) k) (rectDist_le.mp (hNear j) k)
    (congrArg Fin.val (congrFun heq k))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPlanarMarkerPacking

-- BEGIN COMPLETE MODULE ComparisonProof.BenchAlignedSchedule
section
                                  
                                             

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

def integerSiteRadius {d : ℕ} (v : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i => (v i).natAbs

theorem abs_le_integerSiteRadius {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    (v i).natAbs ≤ integerSiteRadius v :=
  Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ i)

def clippedIncrementBudget (u : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (u j - n)

theorem clippedIncrementBudget_step (u : ℕ → ℕ) (n : ℕ) :
    clippedIncrementBudget u n + u n ≤ clippedIncrementBudget u (n+1) + (2*n+1) := by
  have base : clippedIncrementBudget u n ≤ (∑ j ∈ Finset.range n, (u j - (n+1))) + n := by
    unfold clippedIncrementBudget
    calc
      _ ≤ ∑ j ∈ Finset.range n, ((u j - (n+1)) + 1) :=
        Finset.sum_le_sum fun j _ => by omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have new : clippedIncrementBudget u (n+1) =
      (∑ j ∈ Finset.range n, (u j - (n+1))) + (u n - (n+1)) := by
    unfold clippedIncrementBudget
    rw [Finset.sum_range_succ]
  omega

theorem clippedIncrementBudget_eventually_matches (u v : ℕ → ℕ) 
    (h : ∃ N, ∀ j ≥ N, u j = v j) :
    ∃ N, ∀ n ≥ N, clippedIncrementBudget u n = clippedIncrementBudget v n := by
  obtain ⟨N,hN⟩ := h
  let M := (Finset.range N).sup fun j => max (u j) (v j)
  refine ⟨M, fun n hn => ?_⟩
  unfold clippedIncrementBudget
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : N ≤ j
  · rw [hN j h]
  · have hi : max (u j) (v j) ≤ M := Finset.le_sup (f := fun j => max (u j) (v j))
      (Finset.mem_range.mpr (by omega))
    have hu := (le_max_left (u j) (v j)).trans (hi.trans hn)
    have hv := (le_max_right (u j) (v j)).trans (hi.trans hn)
    rw [Nat.sub_eq_zero_of_le hu, Nat.sub_eq_zero_of_le hv]

/-- Increase the integral potentials monotonically without changing their eventual relative alignment. -/
theorem exists_alignedSchedule {d : ℕ} {X : Type u} [MeasurableSpace X]
    (p : ℕ → X → Fin d → ℤ) (hp : ∀ n, Measurable (p n)) (L : ℕ → ℕ) :
    ∃ A : ℕ → X → Quadrant d,
      (∀ x, A 0 x = 0) ∧ (∀ n, Measurable (A n)) ∧
      (∀ n x i, A n x i + L n ≤ A (n+1) x i) ∧
      ∀ x y w, (∃ N, ∀ n ≥ N, p n x - p n y = w) →
        ∃ N, ∀ n ≥ N, cropDifference (A n x) (A n y) = w := by
  let p' (n : ℕ) (x : X) := if n = 0 then 0 else p n x
  have hp' (n : ℕ) : Measurable (p' n) := by
    by_cases h : n = 0
    · simpa [p', h] using (measurable_const : Measurable (fun _ : X => (0 : Fin d → ℤ)))
    · simpa [p', h] using hp n
  let u (x : X) (n : ℕ) := integerSiteRadius (p' (n+1) x - p' n x)
  have hu (n : ℕ) : Measurable (fun x => u x n) :=
    (measurable_of_countable (fun t : (Fin d → ℤ) × (Fin d → ℤ) =>
      integerSiteRadius (t.1 - t.2))).comp ((hp' (n+1)).prodMk (hp' n))
  let k (n : ℕ) (x : X) := clippedIncrementBudget (u x) n
  have hk (n : ℕ) : Measurable (k n) := by
    change Measurable (fun x => ∑ j ∈ Finset.range n, (u x j - n))
    exact (Finset.range n).measurable_fun_sum fun j _ =>
      (measurable_of_countable (fun m : ℕ => m - n)).comp (hu j)
  let B : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun n a => a + L n + (2*n+1))
  let a (n : ℕ) (x : X) (i : Fin d) : ℤ := p' n x i + ((B n + k n x : ℕ) : ℤ)
  have ha (n : ℕ) (i : Fin d) : Measurable (fun x => a n x i) := by
    exact (measurable_of_countable (fun t : ℤ × ℕ => t.1 + ((B n + t.2 : ℕ) : ℤ))).comp
      (((measurable_pi_apply i).comp (hp' n)).prodMk (hk n))
  have ha₀ (x : X) (i : Fin d) : a 0 x i = 0 := by
    simp [a,B,k,clippedIncrementBudget,p']
  have haStep (n : ℕ) (x : X) (i : Fin d) :
      a n x i + (L n : ℤ) ≤ a (n+1) x i := by
    have hclip := clippedIncrementBudget_step (u x) n
    have hU := abs_le_integerSiteRadius (p' (n+1) x - p' n x) i
    change (p' (n+1) x i - p' n x i).natAbs ≤ u x n at hU
    change k n x + u x n ≤ k (n+1) x + (2*n+1) at hclip
    have hB : B (n+1) = B n + L n + (2*n+1) := rfl
    unfold a
    rw [hB]
    omega
  have haPos (n : ℕ) (x : X) (i : Fin d) : 0 ≤ a n x i := by
    induction n with
    | zero => rw [ha₀]
    | succ n ih =>
      exact ih.trans ((le_add_of_nonneg_right (Int.natCast_nonneg (L n)) : a n x i ≤ _).trans
        (haStep n x i))
  let A (n : ℕ) (x : X) (i : Fin d) := (a n x i).toNat
  have hA (n : ℕ) (x : X) (i : Fin d) : ((A n x i : ℕ) : ℤ) = a n x i :=
    Int.toNat_of_nonneg (haPos n x i)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro x
    funext i
    simp [A, ha₀]
  · intro n
    apply measurable_pi_lambda
    intro i
    exact (measurable_of_countable Int.toNat).comp (ha n i)
  · intro n x i
    have h := haStep n x i
    rw [← hA n x i, ← hA (n+1) x i] at h
    exact_mod_cast h
  · intro x y w h
    obtain ⟨N,hN⟩ := h
    let N' := max 1 N
    have align (n : ℕ) (hn : N' ≤ n) : p' n x - p' n y = w := by
      have hpos : n ≠ 0 := by have := (le_max_left 1 N).trans hn; omega
      simpa only [p', if_neg hpos] using hN n ((le_max_right 1 N).trans hn)
    have sameIncrement (n : ℕ) (hn : N' ≤ n) : u x n = u y n := by
      apply congrArg integerSiteRadius
      have h1 := align n hn
      have h2 := align (n+1) (hn.trans (Nat.le_succ _))
      calc
        p' (n+1) x - p' n x = (p' (n+1) x - p' (n+1) y) -
            (p' n x - p' n y) + (p' (n+1) y - p' n y) := by abel
        _ = p' (n+1) y - p' n y := by rw [h1,h2,sub_self,zero_add]
    obtain ⟨M,hM⟩ := clippedIncrementBudget_eventually_matches (u x) (u y) ⟨N',sameIncrement⟩
    refine ⟨max N' M, fun n hn => ?_⟩
    have hkEq : k n x = k n y := hM n ((le_max_right N' M).trans hn)
    have halign := align n ((le_max_left N' M).trans hn)
    funext i
    change ((A n x i : ℕ) : ℤ) - ((A n y i : ℕ) : ℤ) = w i
    rw [hA, hA]
    unfold a
    rw [hkEq, add_sub_add_right_eq_sub]
    exact congrFun halign i

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchAlignedSchedule

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPlanarMarkerFusion
section
                                               
                                               
                                           

set_option autoImplicit false

open Set Filter Function

namespace HypersmoothCounterexamples.Comparisons

namespace PlanarTrajectory

variable {X : Type*} [AddAction (Quadrant 2) X] (D : PlanarTrajectory X)

private theorem centre_diff {v : PlaneLattice} {x y : X} {a b : Quadrant 2} (n : ℕ)
    (h : cropDifference (D.chart (n+1) x) (D.chart (n+1) y) = v) :
    D.translatedCenter n y (cropDifference a b) - D.translatedCenter n x 0 =
      (D.offset n y - D.offset n x) + (cropDifference a b-v) := by
  simp only [D.translatedCenter_eq, add_zero]
  change integralSite (D.chart (n+1) x) - integralSite (D.chart (n+1) y) = v at h
  rw [← h]
  abel

private theorem cropStep_eq_of_aligned {w : PlaneLattice} {x y : X} (n : ℕ)
    (h₀ : cropDifference (D.chart n x) (D.chart n y) = w)
    (h₁ : cropDifference (D.chart (n+1) x) (D.chart (n+1) y) = w) :
    D.cropStep n x = D.cropStep n y := by
  funext i
  have ha := congrFun h₀ i
  have hb := congrFun h₁ i
  have hc := congrFun (D.cropStep_add n x) i
  have hd := congrFun (D.cropStep_add n y) i
  change (D.chart n x i : ℤ) - D.chart n y i = w i at ha
  change (D.chart (n+1) x i : ℤ) - D.chart (n+1) y i = w i at hb
  change D.cropStep n x i + D.chart n x i = D.chart (n+1) x i at hc
  change D.cropStep n y i + D.chart n y i = D.chart (n+1) y i at hd
  omega

theorem related_states_coalesce
    (hA₀ : ∀ x, D.chart 0 x = 0)
    (hSize₀ : D.size 0 = 0)
    (hSize : ∀ n, D.size (n+1) = D.size n + D.radius n)
    (hRadius : ∀ n, n + 2 * D.size n ≤ D.radius n)
    (hGrow : ∀ n x i, n + (D.limit n+1)*D.radius n ≤ D.cropStep n x i)
    (hProper : ∀ n x y a b,
      (∀ i, a i ≤ D.radius n) → (∀ i, b i ≤ D.radius n) →
      a +ᵥ x = b +ᵥ y → cropDifference a b ∈ D.subgroup → a ≠ b →
      D.palette n x ≠ D.palette n y)
    (proj : PlaneLattice →+ PlaneLattice) (hProj : ∀ v, v-proj v ∈ D.subgroup)
    (hAlign : ∀ x y a b, a +ᵥ x = b +ᵥ y →
      ∀ᶠ n in atTop, cropDifference (D.chart n x) (D.chart n y) = proj (cropDifference a b))
    (x : X) (y : Fin 26 → X) (hy : ∀ j, ActionRel (d := 2) x (y j)) :
    ∃ i j, i ≠ j ∧ EventualEq (fun n => D.state n (y i)) (fun n => D.state n (y j)) := by
  classical
  choose a b hab using hy
  have hAl (j : Fin 26) := eventually_atTop.mp (hAlign x (y j) (a j) (b j) (hab j))
  choose L hL using hAl
  let bound (j : Fin 26) :=
    max (L j) (max (Finset.univ.sup (b j))
      (rectDist 0 (cropDifference (a j) (b j) - proj (cropDifference (a j) (b j)))))
  let N := Finset.univ.sup bound
  have hN (j : Fin 26) : max (L j) (max (Finset.univ.sup (b j))
      (rectDist 0 (cropDifference (a j) (b j) - proj (cropDifference (a j) (b j))))) ≤ N :=
    Finset.le_sup (f := bound) (Finset.mem_univ j)
  have hLN (j : Fin 26) : L j ≤ N := (le_max_left _ _).trans (hN j)
  have hBN (j : Fin 26) (i : Fin 2) : b j i ≤ N :=
    (Finset.le_sup (f := b j) (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (hN j)))
  have hDN (j : Fin 26) :
      rectDist 0 (cropDifference (a j) (b j) - proj (cropDifference (a j) (b j))) ≤ N :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hN j))
  let C := D.translatedCenter N x 0
  let Cj (j : Fin 26) := D.translatedCenter N (y j) (cropDifference (a j) (b j))
  let W (j : Fin 26) := D.translatedMarker N (y j) (cropDifference (a j) (b j))
  have hDiff (j : Fin 26) : Cj j - C =
      (D.offset N (y j) - D.offset N x) +
        (cropDifference (a j) (b j) - proj (cropDifference (a j) (b j))) :=
    D.centre_diff N (hL j _ ((hLN j).trans (Nat.le_succ N)))
  have hNear (j : Fin 26) : rectDist C (Cj j) ≤ D.radius N := by
    rw [← rectDist_sub_origin, hDiff]
    refine (rectDist_add_bound _ _).trans ?_
    rw [rectDist_sub_origin]
    have hx := D.offset_bound hA₀ hSize₀ hSize N x
    have hy' := D.offset_bound hA₀ hSize₀ hSize N (y j)
    have hd : rectDist (D.offset N x) (D.offset N (y j)) ≤ D.size N + D.size N := by
      exact (rectDist_triangle _ 0 _).trans
        (add_le_add (rectDist_symm 0 _ ▸ hx) hy')
    have hR := hRadius N
    have hD := hDN j
    omega
  have hMarked (j : Fin 26) :
      HasPlanarMarker D.subgroup (D.palette N) (D.radius N) (D.limit N) x C (W j) ∧
      D.state (N+1) (y j) = planarSite (W j) +ᵥ x := by
    have hDeep (i : Fin 2) : b j i + (D.limit N+1)*D.radius N ≤ D.cropStep N (y j) i :=
      (Nat.add_le_add_right (hBN j i) _).trans (hGrow N (y j) i)
    have hpair := D.transfer_chart N (hab j) hDeep
    have hMem : Cj j-C ∈ D.subgroup := by
      rw [hDiff]
      exact D.subgroup.add_mem
        (D.subgroup.sub_mem (D.offset_mem hA₀ _ _) (D.offset_mem hA₀ _ _)) (hProj _)
    exact ⟨(D.marker_change_center hMem).mpr hpair.1,hpair.2⟩
  have hWNear (j : Fin 26) : rectDist C (W j) ≤ 2 * D.radius N := by
    have h := (rectDist_triangle C (Cj j) (W j)).trans
      (add_le_add (hNear j) (D.translatedMarker_near N (y j) (cropDifference (a j) (b j))))
    omega
  obtain ⟨i,j,hij,hW⟩ := bench_pack_rect (D.radius N) C W hWNear
  have hSame : W i = W j := by
    by_contra hne
    have hfar := planarMarker_separation _ _ _ _ (hProper N) (hMarked i).1 (hMarked j).1 hne
    exact (not_lt_of_ge hW) hfar
  have hFirst : D.state (N+1) (y i) = D.state (N+1) (y j) :=
    (hMarked i).2.trans (hSame.symm ▸ (hMarked j).2.symm)
  have hSucc (n : ℕ) (hn : N ≤ n) : D.cropStep n (y i) = D.cropStep n (y j) := by
    have hi := D.cropStep_eq_of_aligned n (hL i _ ((hLN i).trans hn))
      (hL i _ ((hLN i).trans (hn.trans (Nat.le_succ _))))
    have hj := D.cropStep_eq_of_aligned n (hL j _ ((hLN j).trans hn))
      (hL j _ ((hLN j).trans (hn.trans (Nat.le_succ _))))
    exact hi.symm.trans hj
  refine ⟨i,j,hij,N+1,fun n hn => ?_⟩
  induction n,hn using Nat.le_induction with
  | base => exact hFirst
  | succ n hn ih =>
    change D.state n (y i) = D.state n (y j) at ih
    change D.state (n+1) (y i) = D.state (n+1) (y j)
    rw [D.state_succ n (y i), D.state_succ n (y j)]
    simp only [marked, ih, hSucc n (by omega)]

end PlanarTrajectory

private theorem finite_range_of_collision {A B : Type*} (f : A → B)
    (h : ∀ a : Fin 26 → A, ∃ i j, i ≠ j ∧ f (a i) = f (a j)) : (range f).Finite := by
  classical
  by_contra hf
  letI : Infinite (range f) := Set.infinite_coe_iff.mpr hf
  let e : Fin 26 ↪ range f := Fin.valEmbedding.trans (Infinite.natEmbedding (range f))
  choose a ha using fun j : Fin 26 => (e j).property
  obtain ⟨i,j,hne,heq⟩ := h a
  exact hne (e.injective (Subtype.ext ((ha i).symm.trans (heq.trans (ha j)))))

private def radiusSize : ℕ → ℕ
  | 0 => 0
  | n+1 => radiusSize n + (n + 4 * radiusSize n + 1)

private def markerRadius (n : ℕ) : ℕ := n + 4 * radiusSize n + 1

/-- Finite colors on the saturated subgroup and eventual alignment in
the complementary quotient give hypersmoothness on one planar stratum. -/
theorem bench_hypersmooth_of_planar_alignment {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant 2) X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (Λ : AddSubgroup PlaneLattice)
    (proj : PlaneLattice →+ PlaneLattice) (hProj : ∀ v, v-proj v ∈ Λ)
    (hPalette : ∀ r : ℕ, ∃ m : ℕ, ∃ c : X → Fin m, Measurable c ∧
      ∀ x y a b, (∀ i, a i ≤ r) → (∀ i, b i ≤ r) →
        a +ᵥ x = b +ᵥ y → cropDifference a b ∈ Λ → a ≠ b → c x ≠ c y)
    (p : ℕ → X → PlaneLattice) (hp : ∀ n, Measurable (p n))
    (hAlign : ∀ x y a b, a +ᵥ x = b +ᵥ y →
      ∀ᶠ n in atTop, p n x-p n y = proj (cropDifference a b)) :
    Hypersmooth (ActionRel (d := 2) (X := X)) := by
  classical
  choose m c hCm hCp using fun n => hPalette (markerRadius n)
  let L (n : ℕ) := n + (m n+1)*markerRadius n
  obtain ⟨A,hA₀,hAm,hGrow,hAl⟩ := exists_alignedSchedule p hp L
  let D : PlanarTrajectory X := ⟨Λ,markerRadius,radiusSize,
    fun n x => (c n x).val,m,fun n x => (c n x).isLt,A,fun n x i => by
      change A n x i ≤ A (n+1) x i
      exact (Nat.le_add_right _ _).trans (hGrow n x i)⟩
  have hADeep (n : ℕ) (x : X) (i : Fin 2) :
      n + (D.limit n+1)*D.radius n ≤ D.cropStep n x i := by
    have h := hGrow n x i
    change L n ≤ A (n+1) x i - A n x i
    omega
  have hCd (n : ℕ) : Measurable (D.palette n) := (measurable_of_countable Fin.val).comp (hCm n)
  have hProper (n : ℕ) (x y : X) (a b : Quadrant 2)
      (ha : ∀ i, a i ≤ D.radius n) (hb : ∀ i, b i ≤ D.radius n)
      (h : a +ᵥ x = b +ᵥ y) (hd : cropDifference a b ∈ D.subgroup) (hne : a ≠ b) :
      D.palette n x ≠ D.palette n y := fun he => hCp n x y a b ha hb h hd hne (Fin.ext he)
  have hP := D.related_states_coalesce hA₀ rfl (fun _ => rfl) (fun n => by
    change n + 2 * radiusSize n ≤ n + 4 * radiusSize n + 1
    omega) hADeep hProper proj hProj
    (fun x y a b h => eventually_atTop.mpr (hAl x y _ (eventually_atTop.mp (hAlign x y a b h))))
  obtain ⟨code,hcode,hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let g (x : X) (n : ℕ) := code (D.state n x)
  have hg : Measurable g :=
    measurable_pi_lambda _ fun n => hcode.comp (D.state_measurable hT hCd hAm n)
  have hRefine (x y : X) (h : E1 (g x) (g y)) : ActionRel (d := 2) x y := by
    obtain ⟨n,hn⟩ := h
    exact ⟨D.pos n x,D.pos n y,hinj (hn n le_rfl)⟩
  apply bench_commonFuture_of_finite_orbit_refinement hT g hg hRefine
  intro x
  let F : Setoid X := ⟨fun a b => E1 (g a) (g b), bench_eventualEq_equivalence.comap g⟩
  let name (a : Quadrant 2) : Quotient F := Quotient.mk F (a +ᵥ x)
  have hFin := finite_range_of_collision name (fun s => by
    obtain ⟨i,j,hij,n,hn⟩ := hP x (fun j => s j +ᵥ x)
      (fun j => bench_actionRel_translate (s j) x)
    exact ⟨i,j,hij,Quotient.sound ⟨n,fun k hk => congrArg code (hn k hk)⟩⟩)
  let q (r : range name) : Quadrant 2 := r.property.choose
  letI : Fintype (range name) := hFin.fintype
  let S := Finset.univ.image q
  refine ⟨S,fun a => ?_⟩
  let r : range name := ⟨name a,mem_range_self a⟩
  have hb : q r ∈ S := Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
  exact ⟨q r,hb,Quotient.exact (r.property.choose_spec.symm)⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPlanarMarkerFusion

-- BEGIN COMPLETE MODULE ComparisonProof.BenchSchneiderCropAssembly
section
                                                  

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u v

theorem synchronizedCropsOn_of_invariant_cover {d : ℕ} {A : Type u} [MeasurableSpace A]
    {J : Type v} [Countable J] [Nonempty J] (S : J → Set (FreeArray d A))
    (hS : ∀ j, MeasurableSet (S j)) (hCover : ∀ x, ∃ j, x ∈ S j)
    (hInv : ∀ x y, FreeShiftRel d A x y → ∀ j, x ∈ S j ↔ y ∈ S j)
    (hCrop : ∀ j, SynchronizedCropsOn (S j)) :
    SynchronizedCropsOn (Set.univ : Set (FreeArray d A)) := by
  classical
  let X := FreeArray d A
  let T := (Set.univ : Set X)
  obtain ⟨j,hj⟩ := exists_surjective_nat J
  have occurs (x : T) : ∃ n, x.val ∈ S (j n) := by
    obtain ⟨i,hi⟩ := hCover x.val
    obtain ⟨n,rfl⟩ := hj i
    exact ⟨n,hi⟩
  let idx (x : T) := Nat.find (occurs x)
  choose C measC hC using fun n => hCrop (j n)
  let selected (n k : ℕ) (x : T) : Quadrant d :=
    if h : x.val ∈ S (j n) then C n k ⟨x.val,h⟩ else 0
  have selectedM (n k : ℕ) : Measurable (selected n k) := by
    let W : Set T := Subtype.val ⁻¹' (S (j n))
    let f (x : W) := C n k ⟨x.val.val,x.property⟩
    have hf : Measurable f :=
      (measC n k).comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hm : MeasurableSet W := (hS (j n)).preimage measurable_subtype_coe
    exact Measurable.dite hf measurable_const hm
  let crop (k : ℕ) (x : T) := selected (idx x) k x
  refine ⟨crop,fun k => Measurable.find (f := fun n => selected n k) (selectedM · k)
    (fun n => (hS (j n)).preimage measurable_subtype_coe) occurs,?_⟩
  intro x y he
  have hx : x.val ∈ S (j (idx x)) := Nat.find_spec (occurs x)
  have hy : y.val ∈ S (j (idx y)) := Nat.find_spec (occurs y)
  have same : idx x = idx y := le_antisymm
    (Nat.find_min' _ ((hInv _ _ he _).mpr hy))
    (Nat.find_min' _ ((hInv _ _ he _).mp hx))
  let n := idx x
  have hy' : y.val ∈ S (j n) := by rw [show n = idx y from same]; exact hy
  obtain ⟨N,hN⟩ := hC n ⟨x.val,hx⟩ ⟨y.val,hy'⟩ he
  refine ⟨N,fun k hk => ?_⟩
  change forward (selected (idx x) k x) x.val.val = forward (selected (idx y) k y) y.val.val
  rw [← same]
  change forward (selected n k x) x.val.val = forward (selected n k y) y.val.val
  rw [show selected n k x = C n k ⟨x.val,hx⟩ from dif_pos hx,
    show selected n k y = C n k ⟨y.val,hy'⟩ from dif_pos hy']
  exact hN k hk

theorem UnitDirectionCropDichotomy.symm {A : Type u} [MeasurableSpace A]
    {p q : Quadrant 2} (h : UnitDirectionCropDichotomy A p q) :
    UnitDirectionCropDichotomy A q p := by
  obtain ⟨W,hW,hInv,hC,k,c,hc,hProp⟩ := h
  exact ⟨W,hW,hInv,hC,k,c,hc,fun x y he => (hProp y x he.symm).symm⟩

private theorem two_coords_ext {a b : Quadrant 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- The four oriented base cases account for every disjoint zero-one crop pair. -/
theorem unitDirectionCropDichotomy_of_four_cases (A : Type u) [MeasurableSpace A]
    (h0 : UnitDirectionCropDichotomy A (Pi.single 0 1) 0)
    (h1 : UnitDirectionCropDichotomy A (Pi.single 1 1) 0)
    (hD : UnitDirectionCropDichotomy A (periodDiagonal 2 1) 0)
    (hM : UnitDirectionCropDichotomy A (Pi.single 0 1) (Pi.single 1 1))
    (p q : Quadrant 2) (h : IsUnitDirection p q) : UnitDirectionCropDichotomy A p q := by
  have alternatives (i : Fin 2) :
      (p i = 0 ∧ q i = 0) ∨ (p i = 1 ∧ q i = 0) ∨ (p i = 0 ∧ q i = 1) := by
    have hh := h.2 i
    rcases hh.2.2 with hp | hq
    · by_cases hz : q i = 0
      · exact Or.inl ⟨hp,hz⟩
      · exact Or.inr (Or.inr ⟨hp,by omega⟩)
    · by_cases hz : p i = 0
      · exact Or.inl ⟨hz,hq⟩
      · exact Or.inr (Or.inl ⟨by omega,hq⟩)
  rcases alternatives 0 with ⟨p0,q0⟩ | ⟨p0,q0⟩ | ⟨p0,q0⟩ <;>
    rcases alternatives 1 with ⟨p1,q1⟩ | ⟨p1,q1⟩ | ⟨p1,q1⟩
  · exact (h.1 (two_coords_ext (p0.trans q0.symm) (p1.trans q1.symm))).elim
  · have eP : p = Pi.single 1 1 := two_coords_ext (by simpa) (by simpa)
    have eQ : q = 0 := two_coords_ext q0 q1
    simpa [eP,eQ] using h1
  · have eP : p = 0 := two_coords_ext p0 p1
    have eQ : q = Pi.single 1 1 := two_coords_ext (by simpa) (by simpa)
    simpa [eP,eQ] using h1.symm
  · have eP : p = Pi.single 0 1 := two_coords_ext (by simpa) (by simpa)
    have eQ : q = 0 := two_coords_ext q0 q1
    simpa [eP,eQ] using h0
  · have eP : p = periodDiagonal 2 1 := two_coords_ext p0 p1
    have eQ : q = 0 := two_coords_ext q0 q1
    simpa [eP,eQ] using hD
  · have eP : p = Pi.single 0 1 := two_coords_ext (by simpa) (by simpa)
    have eQ : q = Pi.single 1 1 := two_coords_ext (by simpa) (by simpa)
    simpa [eP,eQ] using hM
  · have eP : p = 0 := two_coords_ext p0 p1
    have eQ : q = Pi.single 0 1 := two_coords_ext (by simpa) (by simpa)
    simpa [eP,eQ] using h0.symm
  · have eP : p = Pi.single 1 1 := two_coords_ext (by simpa) (by simpa)
    have eQ : q = Pi.single 0 1 := two_coords_ext (by simpa) (by simpa)
    simpa [eP,eQ] using hM.symm
  · have eP : p = 0 := two_coords_ext p0 p1
    have eQ : q = periodDiagonal 2 1 := two_coords_ext q0 q1
    simpa [eP,eQ] using hD.symm

/-- All integer lags are covered once their normalized directions have the unit proofs. -/
theorem assemble_unitDirectionCropDichotomies (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    [Finite A]
    (hBase : ∀ (B : Type u) [MeasurableSpace B] [StandardBorelSpace B] [Finite B],
      ∀ p q : Quadrant 2, IsUnitDirection p q → UnitDirectionCropDichotomy B p q) :
    ∃ S : Set (FreeArray 2 A), MeasurableSet S ∧
      (∀ x y, FreeShiftRel 2 A x y → (x ∈ S ↔ y ∈ S)) ∧
      HasPlanarBoundedPalettes S ∧
      (SynchronizedCropsOn S → SynchronizedCropsOn (Set.univ : Set (FreeArray 2 A))) := by
  classical
  let X := FreeArray 2 A
  let Dir := {h : Fin 2 → ℤ // h ≠ 0}
  have dirUnit (v : Dir) : IsUnitDirection (directionPositiveUnit v.val) (directionNegativeUnit v.val) :=
    ⟨directionUnits_ne v.property,directionUnits_bounds v.val⟩
  have base (v : Dir) : UnitDirectionCropDichotomy (BlockAlphabet (directionBlockSize v.val) A)
      (directionPositiveUnit v.val) (directionNegativeUnit v.val) :=
    hBase _ _ _ (dirUnit v)
  choose W hWm hWi hWh hColor using fun v : Dir => lift_unitDirectionCropDichotomy A v.val (base v)
  let S : Set X := {x | ∀ v : Dir, x ∉ W v}
  have hSm : MeasurableSet S := by
    change MeasurableSet {x : X | ∀ v : Dir, x ∉ W v}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun v => (hWm v).compl
  have hSi (x y : X) (he : FreeShiftRel 2 A x y) : x ∈ S ↔ y ∈ S :=
    forall_congr' fun v => not_congr (hWi v x y he)
  refine ⟨S,hSm,hSi,?_,?_⟩
  · intro r
    let V := {v : Dir // ∀ i, (v.val i).natAbs ≤ r}
    haveI : Finite V := by
      let enc (v : V) (i : Fin 2) : Fin (2*r+1) :=
        ⟨(v.val.val i + (r : ℤ)).toNat,by have := v.property i; omega⟩
      apply Finite.of_injective enc
      intro v w e
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have hEq := congrArg (fun f => (f i).val) e
      change (v.val.val i + (r : ℤ)).toNat = (w.val.val i + (r : ℤ)).toNat at hEq
      have := v.property i
      have := w.property i
      omega
    choose k c hc hSep using fun v : V => hColor v.val r
    let tag (v : V) (x : S) : ↥((W v.val)ᶜ) := ⟨x.val,x.property v.val⟩
    let name (x : S) (v : V) := c v (tag v x)
    letI : Fintype ((v : V) → Fin (k v)) := Fintype.ofFinite _
    let f := Fintype.equivFin ((v : V) → Fin (k v))
    refine ⟨_,f ∘ name,(measurable_of_countable f).comp (measurable_pi_lambda _ fun v =>
      (hc v).comp measurable_subtype_coe.subtype_mk),?_⟩
    intro x y a b ha hb hne he hEq
    let lag := cropDifference a b
    have bound (i : Fin 2) : (lag i).natAbs ≤ r := by
      change ((a i : ℤ) - (b i : ℤ)).natAbs ≤ r
      have := ha i
      have := hb i
      omega
    let v : V := ⟨⟨lag,cropDifference_ne_zero hne⟩,bound⟩
    exact hSep v (tag v x) (tag v y) a b ha rfl he (congrFun (f.injective hEq) v)
  · intro hS
    let U : Option Dir → Set X
      | none => S
      | some v => W v
    apply synchronizedCropsOn_of_invariant_cover U
    · intro v
      cases v with
      | none => exact hSm
      | some v => exact hWm v
    · intro x
      by_cases hx : x ∈ S
      · exact ⟨none,hx⟩
      · have h' : ¬ ∀ v : Dir, x ∉ W v := hx
        push Not at h'
        obtain ⟨v,hv⟩ := h'
        exact ⟨some v,hv⟩
    · intro x y he v
      cases v with
      | none => exact hSi x y he
      | some v => exact hWi v x y he
    · intro v
      cases v with
      | none => exact hS
      | some v => exact hWh v

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchSchneiderCropAssembly

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPlanarMarkerSync
section
                                              
                                                 

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set Filter Function

namespace HypersmoothCounterexamples.Comparisons

universe u

theorem PlanarTrajectory.pos_measurable {X : Type*}
    [MeasurableSpace X] [AddAction (Quadrant 2) X]
    (D : PlanarTrajectory X)
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (hC : ∀ n, Measurable (D.palette n)) (hA : ∀ n, Measurable (D.chart n))
    (n : ℕ) : Measurable (D.pos n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hp : Measurable (D.cropStep n) := (measurable_of_countable
      (fun q : Quadrant 2 × Quadrant 2 => q.1 - q.2)).comp ((hA (n+1)).prodMk (hA n))
    have hm : Measurable (D.marked n) :=
      (selectedPlanarSite_measurable _ _ _ _ hT (hC n) _).comp
        ((D.state_measurable hT hC hA n).prodMk hp)
    exact (measurable_of_countable (fun q : Quadrant 2 × Quadrant 2 => q.1 + q.2)).comp
      (ih.prodMk ((measurable_of_countable planarSite).comp hm))

private theorem finite_range_of_synchronized_collision {A B : Type*} (f : A → B)
    (h : ∀ a : Fin 26 → A, ∃ i j, i ≠ j ∧ f (a i) = f (a j)) : (range f).Finite := by
  classical
  by_contra hf
  letI : Infinite (range f) := Set.infinite_coe_iff.mpr hf
  let e : Fin 26 ↪ range f := Fin.valEmbedding.trans (Infinite.natEmbedding (range f))
  choose a ha using fun j : Fin 26 => (e j).property
  obtain ⟨i,j,hne,heq⟩ := h a
  exact hne (e.injective (Subtype.ext ((ha i).symm.trans (heq.trans (ha j)))))

private def synchronizedRadiusSize : ℕ → ℕ
  | 0 => 0
  | n+1 => synchronizedRadiusSize n + (n + 4 * synchronizedRadiusSize n + 1)

private def synchronizedMarkerRadius (n : ℕ) : ℕ := n + 4 * synchronizedRadiusSize n + 1

/-- Finite colors on the saturated subgroup and eventual alignment in
the complementary quotient give hypersmoothness on one planar stratum. -/
theorem bench_synchronizedCrops_of_planar_alignment {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant 2) X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (Λ : AddSubgroup PlaneLattice)
    (proj : PlaneLattice →+ PlaneLattice) (hProj : ∀ v, v-proj v ∈ Λ)
    (hPalette : ∀ r : ℕ, ∃ m : ℕ, ∃ c : X → Fin m, Measurable c ∧
      ∀ x y a b, (∀ i, a i ≤ r) → (∀ i, b i ≤ r) →
        a +ᵥ x = b +ᵥ y → cropDifference a b ∈ Λ → a ≠ b → c x ≠ c y)
    (p : ℕ → X → PlaneLattice) (hp : ∀ n, Measurable (p n))
    (hAlign : ∀ x y a b, a +ᵥ x = b +ᵥ y →
      ∀ᶠ n in atTop, p n x-p n y = proj (cropDifference a b)) :
    ∃ C : ℕ → X → Quadrant 2, (∀ n, Measurable (C n)) ∧
      ∀ x y : X, ActionRel (d := 2) x y →
        ∃ N : ℕ, ∀ n ≥ N, C n x +ᵥ x = C n y +ᵥ y := by
  classical
  choose m c hCm hCp using fun n => hPalette (synchronizedMarkerRadius n)
  let L (n : ℕ) := n + (m n+1)*synchronizedMarkerRadius n
  obtain ⟨A,hA₀,hAm,hGrow,hAl⟩ := exists_alignedSchedule p hp L
  let D : PlanarTrajectory X := ⟨Λ,synchronizedMarkerRadius,synchronizedRadiusSize,
    fun n x => (c n x).val,m,fun n x => (c n x).isLt,A,fun n x i => by
      change A n x i ≤ A (n+1) x i
      exact (Nat.le_add_right _ _).trans (hGrow n x i)⟩
  have hADeep (n : ℕ) (x : X) (i : Fin 2) :
      n + (D.limit n+1)*D.radius n ≤ D.cropStep n x i := by
    have h := hGrow n x i
    change L n ≤ A (n+1) x i - A n x i
    omega
  have hCd (n : ℕ) : Measurable (D.palette n) := (measurable_of_countable Fin.val).comp (hCm n)
  have hProper (n : ℕ) (x y : X) (a b : Quadrant 2)
      (ha : ∀ i, a i ≤ D.radius n) (hb : ∀ i, b i ≤ D.radius n)
      (h : a +ᵥ x = b +ᵥ y) (hd : cropDifference a b ∈ D.subgroup) (hne : a ≠ b) :
      D.palette n x ≠ D.palette n y := fun he => hCp n x y a b ha hb h hd hne (Fin.ext he)
  have hP := D.related_states_coalesce hA₀ rfl (fun _ => rfl) (fun n => by
    change n + 2 * synchronizedRadiusSize n ≤ n + 4 * synchronizedRadiusSize n + 1
    omega) hADeep hProper proj hProj
    (fun x y a b h => eventually_atTop.mpr (hAl x y _ (eventually_atTop.mp (hAlign x y a b h))))
  obtain ⟨code,hcode,hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let g (x : X) (n : ℕ) := code (D.state n x)
  have hg : Measurable g :=
    measurable_pi_lambda _ fun n => hcode.comp (D.state_measurable hT hCd hAm n)
  apply exists_cofinalCrops_of_finite_orbit_refinement hT D.pos (D.pos_measurable hT hCd hAm)
  intro x
  let F : Setoid X := ⟨fun a b => E1 (g a) (g b), bench_eventualEq_equivalence.comap g⟩
  let name (a : Quadrant 2) : Quotient F := Quotient.mk F (a +ᵥ x)
  have hFin := finite_range_of_synchronized_collision name (fun s => by
    obtain ⟨i,j,hij,n,hn⟩ := hP x (fun j => s j +ᵥ x)
      (fun j => bench_actionRel_translate (s j) x)
    exact ⟨i,j,hij,Quotient.sound ⟨n,fun k hk => congrArg code (hn k hk)⟩⟩)
  let q (r : range name) : Quadrant 2 := r.property.choose
  letI : Fintype (range name) := hFin.fintype
  let S := Finset.univ.image q
  refine ⟨S,fun a => ?_⟩
  let r : range name := ⟨name a,mem_range_self a⟩
  have hb : q r ∈ S := Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
  have h : E1 (g (a +ᵥ x)) (g (q r +ᵥ x)) := Quotient.exact (r.property.choose_spec.symm)
  obtain ⟨n,hn⟩ := h
  exact ⟨q r,hb,n,fun l hl => hinj (hn l hl)⟩

theorem synchronizedCropsOn_of_planarBoundedPalettes {A : Type u}
    [MeasurableSpace A] [StandardBorelSpace A]
    (S : Set (FreeArray 2 A)) (hS : MeasurableSet S)
    (hInv : ∀ x y, FreeShiftRel 2 A x y → (x ∈ S ↔ y ∈ S))
    (hPalette : HasPlanarBoundedPalettes S) :
    SynchronizedCropsOn S := by
  let X := FreeArray 2 A
  let hForward (a : Quadrant 2) (x : Quadrant 2 → A) (hx : HasFreeTranslates x) :=
    freeTranslates_forward a hx
  letI : AddAction (Quadrant 2) X :=
    bench_subtypeShiftAction HasFreeTranslates hForward (AddMonoidHom.id _)
  have hT (a : Quadrant 2) : Measurable (fun x : X => a +ᵥ x) :=
    bench_subtypeShift_measurable HasFreeTranslates hForward (AddMonoidHom.id _) a
  letI : StandardBorelSpace X := (measurableSet_hasFreeTranslates (A := A)).standardBorel
  letI : StandardBorelSpace S := hS.standardBorel
  have hClosed (a : Quadrant 2) (x : S) : a +ᵥ x.val ∈ S :=
    (hInv x.val (a +ᵥ x.val) (quadrantFuture_shift x.val.val a)).mp x.property
  letI : AddAction (Quadrant 2) S := {
    vadd a x := ⟨a +ᵥ x.val,hClosed a x⟩
    zero_vadd x := Subtype.ext (zero_vadd _ _)
    add_vadd a b x := Subtype.ext (add_vadd _ _ _) }
  have hTS (a : Quadrant 2) : Measurable (fun x : S => a +ᵥ x) :=
    ((hT a).comp measurable_subtype_coe).subtype_mk
  have palette (r : ℕ) : ∃ k : ℕ, ∃ c : S → Fin k, Measurable c ∧
      ∀ x y a b, (∀ i, a i ≤ r) → (∀ i, b i ≤ r) → a +ᵥ x = b +ᵥ y →
        cropDifference a b ∈ (⊤ : AddSubgroup PlaneLattice) → a ≠ b → c x ≠ c y := by
    obtain ⟨k,c,hc,h⟩ := hPalette r
    refine ⟨k,c,hc,fun x y a b ha hb e _ hne => h x y a b ha hb hne ?_⟩
    exact congrArg (fun z : S => z.val.val) e
  obtain ⟨C,hC,hSync⟩ := bench_synchronizedCrops_of_planar_alignment hTS ⊤ 0
    (fun _ => AddSubgroup.mem_top _) palette (fun _ _ => 0) (fun _ => measurable_const)
    (fun _ _ _ _ _ => Filter.Eventually.of_forall fun _ => by simp)
  refine ⟨C,hC,?_⟩
  intro x y e
  obtain ⟨a,b,he⟩ := e
  obtain ⟨N,hN⟩ := hSync x y ⟨a,b,Subtype.ext (Subtype.ext he)⟩
  exact ⟨N,fun n hn => congrArg (fun z : S => z.val.val) (hN n hn)⟩

theorem synchronizedCropsOn_univ_of_unitDirectionCropDichotomies
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] [Finite A]
    (hBase : ∀ (B : Type u) [MeasurableSpace B] [StandardBorelSpace B] [Finite B],
      ∀ p q : Quadrant 2, IsUnitDirection p q → UnitDirectionCropDichotomy B p q) :
    SynchronizedCropsOn (Set.univ : Set (FreeArray 2 A)) := by
  obtain ⟨S,hS,hInv,hPalette,hFinish⟩ := assemble_unitDirectionCropDichotomies A hBase
  exact hFinish (synchronizedCropsOn_of_planarBoundedPalettes S hS hInv hPalette)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPlanarMarkerSync

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsLatticeBasis
section
                                      
                                  
                                                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

noncomputable def latticeAxisSign {r : ℕ} (i : Fin r) :
    (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun x j := if j = i then -x j else x j
  invFun y j := if j = i then -y j else y j
  left_inv x := by
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv y := by
    funext j
    by_cases h : j = i <;> simp [h]
  map_add' x y := by
    funext j
    by_cases h : j = i <;> simp [h, add_comm]

theorem latticeAxisSign_single {r : ℕ} (i : Fin r) :
    latticeAxisSign i (Pi.single i (1 : ℤ)) = -Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [latticeAxisSign, h, Pi.single_apply]

/-- A nonzero lattice vector is a positive multiple of one vector in an integral basis. -/
theorem exists_lattice_basis_axis {r : ℕ} (w : Fin r → ℤ) (hw : w ≠ 0) :
    ∃ (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (i : Fin r) (k : ℕ),
      0 < k ∧ w = k • e (Pi.single i 1) := by
  classical
  let N := Submodule.span ℤ ({w} : Set (Fin r → ℤ))
  have hrank : Module.finrank ℤ N = 1 := by
    let s := LinearMap.toSpanSingleton ℤ (Fin r → ℤ) w
    have hs : Function.Injective s := by
      intro a b hab
      have he : (a - b) • w = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hw)
    let e := LinearEquiv.ofInjective s hs
    have h := e.finrank_eq
    rw [Module.finrank_self] at h
    rw [← LinearMap.span_singleton_eq_range] at h
    exact h.symm
  obtain ⟨n, snf⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin r))
  have hn : n = 1 := by
    have h := Module.finrank_eq_card_basis snf.bN
    simpa only [hrank, Fintype.card_fin, eq_comm] using h
  subst n
  let wn : N := ⟨w, Submodule.subset_span (Set.mem_singleton w)⟩
  let i : Fin r := snf.f 0
  let c : ℤ := snf.bN.repr wn 0 * snf.a 0
  have hrep : w = c • snf.bM i := by
    have v : snf.bN.repr wn 0 • snf.bN 0 = wn := by
      simpa using snf.bN.sum_repr wn
    have h := congrArg (fun x : N => x.val) v
    change snf.bN.repr wn 0 • (snf.bN 0 : Fin r → ℤ) = w at h
    rw [snf.snf, smul_smul] at h
    exact h.symm
  have hc : c ≠ 0 := fun h => hw (by simpa [h] using hrep)
  let e : (Fin r → ℤ) ≃+ (Fin r → ℤ) := snf.bM.equivFun.symm.toAddEquiv
  have he : e (Pi.single i 1) = snf.bM i := by
    change snf.bM.equivFun.symm (Pi.single i 1) = snf.bM i
    apply snf.bM.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [snf.bM.equivFun_self i]
    by_cases h : i = j <;> simp [Pi.single_apply, h, eq_comm]
  by_cases hpos : 0 < c
  · refine ⟨e, i, c.toNat, by omega, ?_⟩
    rw [he, ← natCast_zsmul, Int.toNat_of_nonneg hpos.le]
    exact hrep
  · have hneg : c < 0 := by omega
    refine ⟨(latticeAxisSign i).trans e, i, (-c).toNat, by omega, ?_⟩
    rw [AddEquiv.trans_apply, latticeAxisSign_single, map_neg, he, ← natCast_zsmul,
      Int.toNat_of_nonneg (by omega : 0 ≤ -c), smul_neg, neg_smul, neg_neg]
    exact hrep

noncomputable def latticeAxisSum {r : ℕ} (i : Fin r) (x : Fin r → ℤ) : ℤ :=
  ∑ j ∈ Finset.univ.erase i, x j

theorem latticeAxisSum_add {r : ℕ} (i : Fin r) (x y : Fin r → ℤ) :
    latticeAxisSum i (x + y) = latticeAxisSum i x + latticeAxisSum i y := by
  simp [latticeAxisSum, Finset.sum_add_distrib]

noncomputable def latticeShear {r : ℕ} (i : Fin r) (c : ℤ) (x : Fin r → ℤ) :
    Fin r → ℤ :=
  fun j => if j = i then x j + c * latticeAxisSum i x else x j

theorem latticeAxisSum_shear {r : ℕ} (i : Fin r) (c : ℤ) (x : Fin r → ℤ) :
    latticeAxisSum i (latticeShear i c x) = latticeAxisSum i x := by
  apply Finset.sum_congr rfl
  intro j hj
  simp [latticeShear, (Finset.mem_erase.mp hj).1]

/-- Add a multiple of the other coordinates to one coordinate. -/
noncomputable def latticeShearEquiv {r : ℕ} (i : Fin r) (c : ℤ) :
    (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun := latticeShear i c
  invFun := latticeShear i (-c)
  left_inv x := by
    funext j
    by_cases h : j = i
    · simp only [latticeShear, h, if_true, latticeAxisSum_shear]
      ring
    · simp [latticeShear, h]
  right_inv x := by
    funext j
    by_cases h : j = i
    · simp only [latticeShear, h, if_true, latticeAxisSum_shear]
      ring
    · simp [latticeShear, h]
  map_add' x y := by
    funext j
    by_cases h : j = i
    · simp only [latticeShear, h, if_true, latticeAxisSum_add, Pi.add_apply]
      ring
    · simp [latticeShear, h]

theorem latticeShearEquiv_single_same {r : ℕ} (i : Fin r) (c : ℤ) :
    latticeShearEquiv i c (Pi.single i 1) = Pi.single i 1 := by
  have hz : latticeAxisSum i (Pi.single i 1) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [Pi.single_apply, (Finset.mem_erase.mp hj).1]
  funext j
  change latticeShear i c (Pi.single i 1) j = _
  simp [latticeShear, hz]

theorem latticeShearEquiv_single_other {r : ℕ} (i j : Fin r) (c : ℤ) (h : j ≠ i) :
    latticeShearEquiv i c (Pi.single j 1) = Pi.single j 1 + c • Pi.single i 1 := by
  have hz : latticeAxisSum i (Pi.single j 1) = 1 := by
    unfold latticeAxisSum
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_apply, hk]
    · intro hn
      exact (hn (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)).elim
  funext k
  change latticeShear i c (Pi.single j 1) k = _
  by_cases hk : k = i
  · simp [latticeShear, hk, hz, Pi.single_apply, Ne.symm h, zsmul_eq_mul]
  · simp [latticeShear, hk, Pi.single_apply]

theorem integralSite_nsmul {d : ℕ} (n : ℕ) (a : Quadrant d) :
    integralSite (n • a) = n • integralSite a := by
  funext i
  change ((n • a i : ℕ) : ℤ) = n • (a i : ℤ)
  simp [nsmul_eq_mul]

theorem integralSite_positivePart_of_nonneg {d : ℕ} {z : Fin d → ℤ} (hz : ∀ i, 0 ≤ z i) :
    integralSite (periodPositivePart z) = z := by
  funext i
  exact Int.toNat_of_nonneg (hz i)

theorem integralSite_positivePart_sub_negativePart {d : ℕ} (z : Fin d → ℤ) :
    integralSite (periodPositivePart z) - integralSite (periodNegativePart z) = z :=
  (signedCrop_eq_sub _ _).symm.trans (signedCrop_positive_negative z)

theorem exists_positive_site_nonzero {D r : ℕ} (hr : 0 < r)
    (f : (Fin D → ℤ) →+ (Fin r → ℤ)) (hf : Function.Surjective f) :
    ∃ p : Quadrant D, (∀ i, 0 < p i) ∧ f (integralSite p) ≠ 0 := by
  let one := periodDiagonal D 1
  by_cases h : f (integralSite one) = 0
  · obtain ⟨z, hz⟩ := hf (Pi.single ⟨0, hr⟩ 1)
    have hn : f z ≠ 0 := by
      rw [hz]
      intro e
      have e0 := congrFun e (⟨0, hr⟩ : Fin r)
      simp at e0
    have e : f (integralSite (periodPositivePart z)) -
        f (integralSite (periodNegativePart z)) = f z := by
      rw [← map_sub, integralSite_positivePart_sub_negativePart]
    by_cases hp : f (integralSite (periodPositivePart z)) = 0
    · refine ⟨one + periodNegativePart z, fun i => ?_, ?_⟩
      · change 0 < 1 + _
        omega
      rw [integralSite_add, map_add, h, zero_add]
      intro hn'
      rw [hp, hn', sub_self] at e
      exact hn e.symm
    · refine ⟨one + periodPositivePart z, fun i => ?_, ?_⟩
      · change 0 < 1 + _
        omega
      rw [integralSite_add, map_add, h, zero_add]
      exact hp
  · exact ⟨one, fun _ => Nat.zero_lt_one, h⟩

/-- A lattice basis whose columns are positive images after a common dilation.
One column has a representative that is strictly positive at every physical coordinate. -/
theorem exists_positive_lattice_basis {D r : ℕ} (hr : 0 < r)
    (f : (Fin D → ℤ) →+ (Fin r → ℤ)) (hf : Function.Surjective f) :
    ∃ (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (i : Fin r) (k : ℕ) (p : Quadrant D),
      0 < k ∧ (∀ j, 0 < p j) ∧ f (integralSite p) = k • e (Pi.single i 1) ∧
      ∀ j : Fin r, ∃ q : Quadrant D, f (integralSite q) = k • e (Pi.single j 1) := by
  classical
  obtain ⟨p, hp, hpn⟩ := exists_positive_site_nonzero hr f hf
  obtain ⟨e, i, k, hk, haxis⟩ := exists_lattice_basis_axis _ hpn
  have preimage (j : Fin r) : ∃ z, f z = k • e (Pi.single j 1) := hf _
  choose z hz using preimage
  let C := Finset.univ.sup (fun q : Fin r × Fin D => (z q.1 q.2).natAbs)
  let E := (latticeShearEquiv i C).trans e
  refine ⟨E, i, k, p, hk, hp, ?_, ?_⟩
  · simpa only [E, AddEquiv.trans_apply, latticeShearEquiv_single_same] using haxis
  intro j
  by_cases hj : j = i
  · subst j
    exact ⟨p, by simpa only [E, AddEquiv.trans_apply, latticeShearEquiv_single_same] using haxis⟩
  let y := z j + C • integralSite p
  have hy : ∀ a : Fin D, 0 ≤ y a := by
    intro a
    have hC : (z j a).natAbs ≤ C :=
      Finset.le_sup (f := fun q : Fin r × Fin D => (z q.1 q.2).natAbs) (Finset.mem_univ (j, a))
    have hCa : (C : ℤ) ≤ (C • integralSite p) a := by
      change (C : ℤ) ≤ (C : ℤ) * (p a : ℤ)
      exact_mod_cast Nat.le_mul_of_pos_right C (hp a)
    change 0 ≤ z j a + (C • integralSite p) a
    omega
  refine ⟨periodPositivePart y, ?_⟩
  rw [integralSite_positivePart_of_nonneg hy]
  change f (z j + C • integralSite p) =
    k • e (latticeShearEquiv i C (Pi.single j 1))
  rw [map_add, map_nsmul, hz, haxis, latticeShearEquiv_single_other i j C hj,
    map_add, map_zsmul, nsmul_add, natCast_zsmul]
  congr 1
  exact smul_comm C k _

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsLatticeBasis

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsExpansion
section
                                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def integralSiteHom (d : ℕ) : Quadrant d →+ (Fin d → ℤ) where
  toFun := integralSite
  map_zero' := integralSite_zero
  map_add' := integralSite_add

def PeriodLatticeModel.site {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Quadrant D →+ (Fin r → ℤ) × L.Torsion :=
  L.map.comp (integralSiteHom D)

def PeriodLatticeModel.proj {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Quadrant D →+ (Fin r → ℤ) :=
  (AddMonoidHom.fst _ _).comp L.site

theorem periodSite_eq_iff {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (a b : Quadrant D) :
    L.site a = L.site b ↔ cropDifference a b ∈ P := by
  rw [← sub_eq_zero, signedCrop_eq_sub, ← L.mem_ker, map_sub]
  rfl

theorem periodSite_difference_surj {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (v : (Fin r → ℤ) × L.Torsion) :
    ∃ a b : Quadrant D, L.site a - L.site b = v := by
  obtain ⟨x, hx⟩ := L.surjective v
  refine ⟨periodPositivePart x, periodNegativePart x, ?_⟩
  change L.map (integralSite (periodPositivePart x)) -
    L.map (integralSite (periodNegativePart x)) = v
  rw [← map_sub, integralSite_positivePart_sub_negativePart, hx]

def periodBasisMap {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) : Quadrant r →+ (Fin r → ℤ) :=
  e.toAddMonoidHom.comp (integralSiteHom r)

theorem periodBasisMap_injective {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) :
    Function.Injective (periodBasisMap e) :=
  e.injective.comp (integralSite_injective r)

theorem integralSite_single {r : ℕ} (i : Fin r) :
    integralSite (Pi.single i (1 : ℕ)) = Pi.single i (1 : ℤ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [integralSite]
  · simp [integralSite, hj]

theorem periodBasisMap_sum {r : ℕ} (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (q : Quadrant r) :
    periodBasisMap e q = ∑ j, q j • e (Pi.single j 1) := by
  classical
  have he : q = ∑ j : Fin r, q j • Pi.single j (1 : ℕ) := by
    conv_lhs => rw [← Finset.univ_sum_single q]
    congr 1
    funext j v
    by_cases hv : v = j
    · subst v
      simp
    · simp [hv]
  calc
    periodBasisMap e q = periodBasisMap e (∑ j : Fin r, q j • Pi.single j (1 : ℕ)) := congrArg _ he
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_nsmul]
      change q j • e (integralSite (Pi.single j 1)) = _
      rw [integralSite_single]

/-- Enlarge the image monoid by the nonnegative basis vectors. -/
def periodExpansionMonoid {D r : ℕ} (f : Quadrant D →+ (Fin r → ℤ))
    (b : Quadrant r →+ (Fin r → ℤ)) : AddSubmonoid (Fin r → ℤ) where
  carrier := {v | ∃ a q, v = f a + b q}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, p, rfl⟩ ⟨b', q, rfl⟩
    refine ⟨a + b', p + q, ?_⟩
    rw [map_add, map_add]
    abel

/-- Finite residues provide one conductor for all enlarged sites and torsion values. -/
theorem periodExpansion_conductor {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) (e : (Fin r → ℤ) ≃+ (Fin r → ℤ))
    (k : ℕ) (hk : 0 < k) (column : Fin r → Quadrant D)
    (hcol : ∀ j, L.proj (column j) = k • e (Pi.single j 1)) :
    ∃ c : Quadrant D,
      ∀ w ∈ periodExpansionMonoid L.proj (periodBasisMap e), ∀ f : L.Torsion,
        ∃ v : Quadrant D, L.site v = L.site c + (w, f) := by
  classical
  letI : Fintype L.Torsion := Fintype.ofFinite _
  let R := (Fin r → Fin k) × L.Torsion
  let vec (z : R) : (Fin r → ℤ) × L.Torsion :=
    (periodBasisMap e (fun j => (z.1 j).val), z.2)
  choose pos neg hdecomp using fun z : R => periodSite_difference_surj L (vec z)
  let c : Quadrant D := ∑ z : R, neg z
  have coversRem (z : R) : ∃ v : Quadrant D, L.site v = L.site c + vec z := by
    have cle : neg z ≤ c := by
      intro i
      change neg z i ≤ (∑ y : R, neg y) i
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (fun y (_ : y ∈ Finset.univ) => Nat.zero_le (neg y i))
        (Finset.mem_univ z)
    have hc : neg z + (c - neg z) = c := quadrant_add_sub_of_le cle
    refine ⟨(c - neg z) + pos z, ?_⟩
    rw [map_add, ← hdecomp]
    have ht : L.site (neg z) + L.site (c - neg z) = L.site c := by
      rw [← map_add, hc]
    rw [← ht]
    abel
  refine ⟨c, ?_⟩
  intro w hw f
  change ∃ a q : _, w = L.proj a + periodBasisMap e q at hw
  obtain ⟨a, q, rfl⟩ := hw
  let p : Quadrant D := ∑ j, (q j / k) • column j
  let whole : Quadrant r := fun j => k * (q j / k)
  let rem : Fin r → Fin k := fun j => ⟨q j % k, Nat.mod_lt _ hk⟩
  have hq : q = whole + fun j => (rem j).val := by
    funext j
    change q j = k * (q j / k) + q j % k
    exact (Nat.div_add_mod (q j) k).symm
  have hp : L.proj p = periodBasisMap e whole := by
    change L.proj (∑ j, (q j / k) • column j) = periodBasisMap e whole
    rw [map_sum, periodBasisMap_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_nsmul, hcol, smul_smul]
    change ((q j / k) * k) • e (Pi.single j 1) = (k * (q j / k)) • e (Pi.single j 1)
    rw [mul_comm]
  let z : R := (rem, f - (L.site (a + p)).2)
  have hsum : L.site (a + p) + vec z =
      (L.proj a + periodBasisMap e q, f) := by
    apply Prod.ext
    · change L.proj (a + p) + periodBasisMap e (fun j => (rem j).val) =
        L.proj a + periodBasisMap e q
      rw [map_add, hp, hq, map_add, add_assoc]
    · change (L.site (a + p)).2 + (f - (L.site (a + p)).2) = f
      abel
  obtain ⟨v, hv⟩ := coversRem z
  refine ⟨(a + p) + v, ?_⟩
  rw [map_add, hv, ← hsum]
  abel

/-- The enlarged monoid with its conductor and enough padding to align two given sites. -/
structure PeriodExpansion {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) where
  e : (Fin r → ℤ) ≃+ (Fin r → ℤ)
  conductor : Quadrant D
  cover : ∀ w ∈ periodExpansionMonoid L.proj (periodBasisMap e), ∀ f : L.Torsion,
    ∃ v : Quadrant D, L.site v = L.site conductor + (w, f)
  align : ∀ s t : Quadrant D, ∃ a b : Quadrant r,
    periodBasisMap e a - periodBasisMap e b = L.proj s - L.proj t ∧
    periodBasisMap e b - L.proj t ∈ periodExpansionMonoid L.proj (periodBasisMap e)

theorem exists_periodExpansion {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P) : Nonempty (PeriodExpansion L) := by
  classical
  by_cases hr : 0 < r
  · let f : (Fin D → ℤ) →+ (Fin r → ℤ) := (AddMonoidHom.fst _ _).comp L.map
    have hf : Function.Surjective f := by
      intro z
      obtain ⟨y, hy⟩ := L.surjective (z, 0)
      exact ⟨y, congrArg Prod.fst hy⟩
    obtain ⟨e, i, k, p, hk, hp, hpi, hcols⟩ := exists_positive_lattice_basis hr f hf
    choose column hcol using hcols
    obtain ⟨c, hc⟩ := periodExpansion_conductor L e k hk column hcol
    refine ⟨⟨e, c, hc, ?_⟩⟩
    intro s t
    let prep := e.symm (L.proj s - L.proj t)
    let a₀ := periodPositivePart prep
    let b₀ := periodNegativePart prep
    have h₀ : periodBasisMap e a₀ - periodBasisMap e b₀ = L.proj s - L.proj t := by
      change e (integralSite a₀) - e (integralSite b₀) = _
      rw [← map_sub, integralSite_positivePart_sub_negativePart]
      exact e.apply_symm_apply _
    obtain ⟨n, hn⟩ := exists_diagonal_bound t
    have ht : t ≤ n • p := fun j => by
      change t j ≤ n * p j
      exact (hn j).trans (Nat.le_mul_of_pos_right n (hp j))
    let q : Quadrant r := n • (k • Pi.single i 1)
    have hpad : periodBasisMap e q = L.proj (n • p) := by
      change periodBasisMap e (n • (k • Pi.single i 1)) = L.proj (n • p)
      simp only [map_nsmul]
      change n • k • e (integralSite (Pi.single i 1)) = n • f (integralSite p)
      rw [integralSite_single, hpi]
    refine ⟨a₀ + q, b₀ + q, ?_, ?_⟩
    · rw [map_add, map_add, add_sub_add_right_eq_sub, h₀]
    · refine ⟨n • p - t, b₀, ?_⟩
      rw [map_add, hpad]
      have hw : L.proj t + L.proj (n • p - t) = L.proj (n • p) := by
        rw [← map_add, quadrant_add_sub_of_le ht]
      rw [← hw]
      abel
  · replace hr : r = 0 := by omega
    subst r
    let e := AddEquiv.refl (Fin 0 → ℤ)
    obtain ⟨c, hc⟩ := periodExpansion_conductor L e 1 (by decide)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    refine ⟨⟨e, c, hc, fun _ _ => ⟨0, 0, Subsingleton.elim _ _, ?_⟩⟩⟩
    rw [show periodBasisMap e 0 - L.proj _ = 0 by exact Subsingleton.elim _ _]
    exact (periodExpansionMonoid L.proj (periodBasisMap e)).zero_mem

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsExpansion

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsNames
section
                                       
                                                               
                                                           

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u v

open MeasureTheory

/-- Code a nonempty finite range by the least value of a Borel real embedding. -/
theorem exists_finiteRange_code (J : Type u) (Y : Type v) [Finite J] [Nonempty J]
    [MeasurableSpace Y] [StandardBorelSpace Y] :
    ∃ c : (J → Y) → Cantor, Measurable c ∧
      (∀ a b, Set.range a = Set.range b → c a = c b) ∧
      ∀ a b, c a = c b → ∃ i j, a i = b j := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  let emb := embeddingReal Y
  have he := measurableEmbedding_embeddingReal Y
  let p (i : ℕ) (z : J → Y) : Prop := ∀ j : ℕ, emb (z (g i)) ≤ emb (z (g j))
  have hex (z : J → Y) : ∃ i, p i z := by
    obtain ⟨w, hw, hmin⟩ := Set.exists_min_image (Set.range z) emb (Set.finite_range _) (Set.range_nonempty _)
    obtain ⟨t, rfl⟩ := hw
    obtain ⟨i, rfl⟩ := hg t
    exact ⟨i, fun j => hmin _ (Set.mem_range_self _)⟩
  let q (z : J → Y) := emb (z (g (Nat.find (hex z))))
  have hq : Measurable q := by
    refine Measurable.find (f := fun i z => emb (z (g i))) (p := p) ?_ ?_ hex
    · intro i
      exact he.measurable.comp (measurable_pi_apply _)
    · intro i
      change MeasurableSet {z : J → Y | ∀ j : ℕ, emb (z (g i)) ≤ emb (z (g j))}
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        (he.measurable.comp (measurable_pi_apply (g i)))
        (he.measurable.comp (measurable_pi_apply (g j)))
  have hmin (z : J → Y) (w : Y) (hw : w ∈ Set.range z) : q z ≤ emb w := by
    obtain ⟨t, rfl⟩ := hw
    obtain ⟨j, rfl⟩ := hg t
    exact Nat.find_spec (hex z) j
  obtain ⟨code, hm, hinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℝ
  refine ⟨code ∘ q, hm.comp hq, ?_, ?_⟩
  · intro a b hab
    apply congrArg code
    apply le_antisymm
    · exact hmin a _ (hab.symm ▸ Set.mem_range_self _)
    · exact hmin b _ (hab ▸ Set.mem_range_self _)
  · intro a b h
    exact ⟨g (Nat.find (hex a)), g (Nat.find (hex b)), he.injective (hinj h)⟩

namespace PeriodExpansion

variable {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
variable {L : PeriodLatticeModel D r P} (E : PeriodExpansion L)

abbrev Mono (E : PeriodExpansion L) := periodExpansionMonoid L.proj (periodBasisMap E.e)

abbrev Site (E : PeriodExpansion L) := E.Mono × L.Torsion

def val : E.Site →+ (Fin r → ℤ) × L.Torsion where
  toFun s := (s.1.val, s.2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem val_injective : Function.Injective E.val := by
  intro a b h
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact congrArg (fun v : (Fin r → ℤ) × L.Torsion => v.1) h
  · exact congrArg (fun v : (Fin r → ℤ) × L.Torsion => v.2) h

def fromQuadrant (a : Quadrant D) : E.Site :=
  (⟨L.proj a, ⟨a, 0, by simp⟩⟩, (L.site a).2)

@[simp] theorem val_fromQuadrant (a : Quadrant D) : E.val (E.fromQuadrant a) = L.site a := rfl

def atBasis (q : Quadrant r) (f : L.Torsion) : E.Site :=
  (⟨periodBasisMap E.e q, ⟨0, q, by simp⟩⟩, f)

@[simp] theorem val_atBasis (q : Quadrant r) (f : L.Torsion) :
    E.val (E.atBasis q f) = (periodBasisMap E.e q, f) := rfl

theorem atBasis_add (a b : Quadrant r) (s t : L.Torsion) :
    E.atBasis (a + b) (s + t) = E.atBasis a s + E.atBasis b t := by
  apply E.val_injective
  rw [map_add, val_atBasis, val_atBasis, val_atBasis, map_add]
  rfl

noncomputable def rep (s : E.Site) : Quadrant D :=
  (E.cover s.1.val s.1.property s.2).choose

theorem rep_spec (s : E.Site) : L.site (E.rep s) = L.site E.conductor + E.val s :=
  (E.cover s.1.val s.1.property s.2).choose_spec

noncomputable def label {A : Type u} (x : PeriodStratum D A P) (s : E.Site) : A :=
  x.val (E.rep s + periodDiagonal D (canonicalPeriodDepth x))

theorem label_spec {A : Type u} (x : PeriodStratum D A P) (s : E.Site) (a : Quadrant D)
    (h : L.site a = L.site E.conductor + E.val s) :
    E.label x s = x.val (a + periodDiagonal D (canonicalPeriodDepth x)) := by
  have hr : L.site (E.rep s) = L.site a := (E.rep_spec s).trans h.symm
  simpa only [label, forward, zero_add] using
    congrFun (canonicalPeriodDepth_spec x (E.rep s) a ((periodSite_eq_iff L _ _).mp hr)) 0

theorem measurable_label {A : Type u} [MeasurableSpace A] [MeasurableEq A] (s : E.Site) :
    Measurable (fun x : PeriodStratum D A P => E.label x s) := by
  classical
  exact Measurable.find (p := fun n (x : PeriodStratum D A P) => PeriodCropWorks x.val P n)
    (f := fun n (x : PeriodStratum D A P) => x.val (E.rep s + periodDiagonal D n))
    (fun n => (measurable_pi_apply (E.rep s + periodDiagonal D n)).comp measurable_subtype_coe)
    (fun n => (measurableSet_periodCropWorks (A := A) P n).preimage measurable_subtype_coe)
    (periodStratum_exists_periodCropWorks P)

def EqualTails {A : Type u} (x y : PeriodStratum D A P) (s t : E.Site) : Prop :=
  ∀ w : E.Site, E.label x (s + w) = E.label y (t + w)

theorem EqualTails.pad {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) (q : E.Site) : E.EqualTails x y (s + q) (t + q) := by
  intro v
  simpa only [add_assoc] using h (q + v)

theorem equalTails_of_same_crop {A : Type u} {x y : PeriodStratum D A P}
    {a b : Quadrant D}
    (h : forward (a + periodDiagonal D (canonicalPeriodDepth x)) x.val =
      forward (b + periodDiagonal D (canonicalPeriodDepth y)) y.val) :
    E.EqualTails x y (E.fromQuadrant a) (E.fromQuadrant b) := by
  intro w
  have ha : L.site (a + E.rep w) = L.site E.conductor + E.val (E.fromQuadrant a + w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec]
    abel
  have hb : L.site (b + E.rep w) = L.site E.conductor + E.val (E.fromQuadrant b + w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec]
    abel
  rw [E.label_spec x _ _ ha, E.label_spec y _ _ hb]
  have he := congrFun h (E.rep w)
  simpa only [forward, add_assoc, add_left_comm] using he

theorem same_crop_of_equalTails {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) :
    forward (E.rep s + periodDiagonal D (canonicalPeriodDepth x)) x.val =
      forward (E.rep t + periodDiagonal D (canonicalPeriodDepth y)) y.val := by
  funext w
  have ha : L.site (E.rep s + w) = L.site E.conductor + E.val (s + E.fromQuadrant w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec, add_assoc]
  have hb : L.site (E.rep t + w) = L.site E.conductor + E.val (t + E.fromQuadrant w) := by
    rw [map_add, map_add, val_fromQuadrant, E.rep_spec, add_assoc]
  have he := h (E.fromQuadrant w)
  rw [E.label_spec x _ _ ha, E.label_spec y _ _ hb] at he
  simpa only [forward, add_assoc, add_left_comm] using he

theorem self_of_equalTails {A : Type u} (x : PeriodStratum D A P) {s t : E.Site}
    (h : E.EqualTails x x s t) : s = t := by
  have he := E.same_crop_of_equalTails h
  have hp : cropDifference (E.rep s + periodDiagonal D (canonicalPeriodDepth x))
      (E.rep t + periodDiagonal D (canonicalPeriodDepth x)) ∈ P :=
    (x.property _).mpr ⟨_, _, he, rfl⟩
  rw [signedCrop_add, signedCrop_same, add_zero] at hp
  have hst := (periodSite_eq_iff L _ _).mpr hp
  rw [E.rep_spec, E.rep_spec] at hst
  exact E.val_injective (add_left_cancel hst)

theorem commonFuture_of_equalTails {A : Type u} {x y : PeriodStratum D A P} {s t : E.Site}
    (h : E.EqualTails x y s t) : CommonFuture x.val y.val :=
  ⟨_, _, E.same_crop_of_equalTails h⟩

theorem equalTails_of_commonFuture {A : Type u} {x y : PeriodStratum D A P}
    (h : CommonFuture x.val y.val) :
    ∃ a b : Quadrant D, E.EqualTails x y (E.fromQuadrant a) (E.fromQuadrant b) := by
  have hc := quadrantFuture_trans (quadrantFuture_symm
    (quadrantFuture_shift x.val (periodDiagonal D (canonicalPeriodDepth x))))
    (quadrantFuture_trans h (quadrantFuture_shift y.val (periodDiagonal D (canonicalPeriodDepth y))))
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨a, b, E.equalTails_of_same_crop (by simpa only [quadrantForward_add] using hab)⟩

end PeriodExpansion

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsNames

-- BEGIN COMPLETE MODULE ComparisonProof.BenchFiniteCycles
section
                                   
                                        

set_option autoImplicit false

open Function MeasureTheory

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- A periodic Borel transformation admits three colors on its nontrivial successor edges. -/
theorem exists_measurable_cycleColor {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (T : X → X) (hT : Measurable T) (N : ℕ) (hN : 0 < N) (hCycle : ∀ x, (T^[N]) x = x) :
    ∃ color : X → Fin 3, Measurable color ∧ ∀ x, T x ≠ x → color (T x) ≠ color x := by
  classical
  let enc := embeddingReal X
  have hEnc := measurableEmbedding_embeddingReal X
  let key (x : X) (n : ℕ) := enc ((T^[n]) x)
  let best (n : ℕ) (x : X) : Prop := ∀ k : ℕ, key x n ≤ key x k
  have hExist (x : X) : ∃ n, best n x := by
    let f (n : Fin N) := key x n
    let n₀ : Fin N := ⟨0, hN⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f ⟨n₀, Finset.mem_univ n₀⟩
    refine ⟨i.val, fun k => ?_⟩
    let j : Fin N := ⟨k % N, Nat.mod_lt _ hN⟩
    have h := hi j (Finset.mem_univ j)
    have eq : (T^[k % N]) x = (T^[k]) x := (show IsPeriodicPt T N x from hCycle x).iterate_mod_apply k
    change key x i.val ≤ enc ((T^[k % N]) x) at h
    rw [eq] at h
    exact h
  let wait (x : X) := Nat.find (hExist x)
  have hWait : Measurable wait := by
    refine Measurable.find (f := fun n (_ : X) => n) (p := best) (fun _ => measurable_const) ?_ hExist
    intro n
    change MeasurableSet {x : X | ∀ k : ℕ, key x n ≤ key x k}
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le (hEnc.measurable.comp (hT.iterate n)) (hEnc.measurable.comp (hT.iterate k))
  have key_next (x : X) (n : ℕ) : key (T x) n = key x (n + 1) :=
    congrArg enc (iterate_succ_apply T n x).symm
  have key_prev (x : X) (n : ℕ) : ∃ i, key x n = key (T x) i := by
    cases n with
    | zero =>
      refine ⟨N - 1, ?_⟩
      rw [key_next, show N - 1 + 1 = N by omega]
      exact congrArg enc (hCycle x).symm
    | succ n => exact ⟨n, (key_next x n).symm⟩
  have best_next (x : X) (n : ℕ) : best n (T x) ↔ best (n + 1) x := by
    constructor
    · intro h k
      obtain ⟨j, hj⟩ := key_prev x k
      rw [← key_next, hj]
      exact h j
    · intro h k
      rw [key_next, key_next]
      exact h (k + 1)
  have hstep (x : X) (h : wait x ≠ 0) : wait (T x) + 1 = wait x := by
    have h1 : wait x ≤ wait (T x) + 1 :=
      Nat.find_min' (hExist x) ((best_next x _).mp (Nat.find_spec (hExist (T x))))
    have hh : best (wait x - 1) (T x) := by
      apply (best_next x _).mpr
      rw [show wait x - 1 + 1 = wait x by omega]
      exact Nat.find_spec (hExist x)
    have h2 : wait (T x) ≤ wait x - 1 := Nat.find_min' (hExist (T x)) hh
    omega
  have hzero (x : X) (hne : T x ≠ x) (hx : wait x = 0) : wait (T x) ≠ 0 := by
    intro hy
    have hb₀ : best 0 x := by simpa only [← hx] using Nat.find_spec (hExist x)
    have hNext := (best_next x 0).mp (show best 0 (T x) from by
      simpa only [← hy] using Nat.find_spec (hExist (T x)))
    have hEq : key x 0 = key x 1 := le_antisymm (hb₀ 1) (hNext 0)
    exact hne (hEnc.injective hEq.symm)
  let paint (n : ℕ) : Fin 3 := if n = 0 then ⟨2, by decide⟩ else ⟨n % 2, by omega⟩
  refine ⟨paint ∘ wait, (measurable_of_countable paint).comp hWait, ?_⟩
  intro x hx e
  have eq := congrArg Fin.val e
  change (paint (wait (T x))).val = (paint (wait x)).val at eq
  by_cases h : wait x = 0
  · have hn := hzero x hx h
    simp [paint, h, hn] at eq
    omega
  · have hS := hstep x h
    by_cases h' : wait (T x) = 0
    · simp [paint, h, h'] at eq
      omega
    · simp [paint, h, h'] at eq
      omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchFiniteCycles

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPhaseColors
section
                                        
                                       

set_option autoImplicit false
set_option maxHeartbeats 900000

open Function

namespace HypersmoothCounterexamples.Comparisons

abbrev PhaseSamples (d n : ℕ) := Fin n → Quadrant d → Bool

def nextPhase {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

def rotatePhase {d n : ℕ} (hn : 0 < n) (z : PhaseSamples d n) : PhaseSamples d n :=
  fun i => z (nextPhase hn i)

theorem measurable_rotatePhase {d n : ℕ} (hn : 0 < n) :
    Measurable (rotatePhase (d := d) hn) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (nextPhase hn i)

theorem rotatePhase_iterate {d n : ℕ} (hn : 0 < n) (z : PhaseSamples d n) (m : ℕ) (i : Fin n) :
    ((rotatePhase hn)^[m]) z i = z ⟨(i.val + m) % n, Nat.mod_lt _ hn⟩ := by
  induction m generalizing i with
  | zero =>
    have eq : (⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
      apply Fin.ext
      simp [Nat.mod_eq_of_lt i.isLt]
    rw [eq]
    rfl
  | succ m ih =>
    rw [iterate_succ_apply' (rotatePhase hn), rotatePhase, ih]
    congr 1
    apply Fin.ext
    change (((i.val + 1) % n + m) % n) = (i.val + (m+1)) % n
    rw [Nat.mod_add_mod]
    congr 1
    omega

theorem rotatePhase_period {d n : ℕ} (hn : 0 < n) (z : PhaseSamples d n) :
    ((rotatePhase hn)^[n]) z = z := by
  funext i
  rw [rotatePhase_iterate hn]
  have eq : (⟨(i.val + n) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt i.isLt]
  rw [eq]

def phaseCrop {d : ℕ} (v : Fin d → ℤ) (n r m k : ℕ) : Quadrant d :=
  periodDiagonal d (m + r) + k • periodPositivePart v + (n - k) • periodNegativePart v

theorem phaseCrop_deep {d : ℕ} (v : Fin d → ℤ) (n r m k : ℕ) (i : Fin d) :
    m + r ≤ phaseCrop v n r m k i := by
  change m + r ≤ (m + r + k * (periodPositivePart v i)) + (n - k) * periodNegativePart v i
  omega

theorem phaseCrop_succ {d : ℕ} (v : Fin d → ℤ) (n r m k : ℕ) (hk : k < n) :
    cropDifference (phaseCrop v n r m (k + 1)) (phaseCrop v n r m k) = v := by
  funext i
  let p := periodPositivePart v i
  let q := periodNegativePart v i
  change ((m + r + (k + 1) * p + (n - (k + 1)) * q : ℕ) : ℤ) -
    ((m + r + k * p + (n - k) * q : ℕ) : ℤ) = v i
  have hq : (n - k) * q = (n - (k + 1)) * q + q := by
    rw [show n - k = n - (k + 1) + 1 by omega, Nat.add_mul, one_mul]
  rw [Nat.succ_mul k p, hq]
  have hv := congrFun (signedCrop_positive_negative v) i
  change (p : ℤ) - (q : ℤ) = v i at hv
  omega

theorem phaseCrop_wrap {d : ℕ} (v : Fin d → ℤ) (n r m : ℕ) :
    cropDifference (phaseCrop v n r m n) (phaseCrop v n r m 0) = n • v := by
  funext i
  let p := periodPositivePart v i
  let q := periodNegativePart v i
  change ((m + r + n * p + (n - n) * q : ℕ) : ℤ) -
    ((m + r + 0 * p + (n - 0) * q : ℕ) : ℤ) = (n : ℤ) * v i
  simp only [Nat.sub_self, zero_mul, add_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_mul]
  have hv := congrFun (signedCrop_positive_negative v) i
  change (p : ℤ) - (q : ℤ) = v i at hv
  rw [← hv]
  ring

noncomputable def phaseName {d : ℕ} (v : Fin d → ℤ) (n r : ℕ)
    (z : OnePeriodArray Bool (n • v)) : PhaseSamples d n :=
  fun i => forward (phaseCrop v n r (onePeriodDepth z) i.val) z.val

theorem measurable_phaseName {d : ℕ} (v : Fin d → ℤ) (n r : ℕ) : Measurable (phaseName v n r) := by
  classical
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro u
  exact Measurable.find
    (f := fun m (z : OnePeriodArray Bool (n • v)) => z.val (u + phaseCrop v n r m i.val))
    (p := fun m z => OnePeriodWorks z.val (n • v) m)
    (fun m => (measurable_pi_apply _).comp measurable_subtype_coe)
    (fun m => (measurableSet_onePeriodWorks (n • v) m).preimage measurable_subtype_coe)
    exists_onePeriodWorks

theorem phaseName_not_fixed {d : ℕ} (v : Fin d → ℤ) (n r : ℕ) (hn : 0 < n)
    (z : OnePeriodArray Bool (n • v)) (hv : v ∉ periodGroup z.val) :
    rotatePhase hn (phaseName v n r z) ≠ phaseName v n r z := by
  intro h
  have hN : 1 < n := by
    by_contra! hn'
    have e : n = 1 := by omega
    have ev : n • v = v := by rw [e, one_nsmul]
    exact hv ((congrArg (fun w => w ∈ periodGroup z.val) ev).mp z.property)
  let zero : Fin n := ⟨0, hn⟩
  have hZ : (nextPhase hn zero).val = 1 := Nat.mod_eq_of_lt hN
  have hEq := congrFun h zero
  change forward (phaseCrop v n r (onePeriodDepth z) (nextPhase hn zero).val) z.val =
    forward (phaseCrop v n r (onePeriodDepth z) 0) z.val at hEq
  rw [hZ] at hEq
  exact hv ⟨_, _, hEq, phaseCrop_succ v n r (onePeriodDepth z) 0 hn⟩

theorem matched_site_cropDifference {d : ℕ} (a b p : Quadrant d) (hp : b ≤ p) :
    cropDifference ((p - b) + a) p = cropDifference a b := by
  funext i
  change ((p i - b i + a i : ℕ) : ℤ) - (p i : ℤ) = (a i : ℤ) - (b i : ℤ)
  have hb : b i ≤ p i := hp i
  omega

theorem phaseName_match {d : ℕ} (v : Fin d → ℤ) (n r : ℕ) (hn : 0 < n)
    (x y : OnePeriodArray Bool (n • v)) {a b : Quadrant d}
    (hB : ∀ i, b i ≤ r) (hAB : cropDifference a b = v)
    (he : forward a x.val = forward b y.val) (hM : onePeriodDepth x = onePeriodDepth y) :
    phaseName v n r y = rotatePhase hn (phaseName v n r x) := by
  funext k u
  let m := onePeriodDepth x
  let p := u + phaseCrop v n r m k.val
  let q := u + phaseCrop v n r m (k.val + 1)
  have hP (i : Fin d) : m + r ≤ p i :=
    (phaseCrop_deep v n r m k.val i).trans (Nat.le_add_left _ _)
  have hQ (i : Fin d) : m + r ≤ q i :=
    (phaseCrop_deep v n r m (k.val + 1) i).trans (Nat.le_add_left _ _)
  have hbp : b ≤ p := fun i => by change b i ≤ p i; exact (hB i).trans ((Nat.le_add_left r m).trans (hP i))
  have hMatch := bounded_crop_match_sites he p hbp
  have dq : cropDifference q p = v := by
    rw [show q = u + phaseCrop v n r m (k.val + 1) by rfl,
      show p = u + phaseCrop v n r m k.val by rfl, signedCrop_add, signedCrop_same, zero_add]
    exact phaseCrop_succ v n r m k.val k.isLt
  have hQeq : ((p - b) + a) = q := by
    have eq := (matched_site_cropDifference a b p hbp).trans (hAB.trans dq.symm)
    exact add_right_cancel ((signedCrop_eq_iff_add _ _ _ _).mp eq)
  rw [hQeq] at hMatch
  change y.val (u + phaseCrop v n r (onePeriodDepth y) k.val) =
    x.val (u + phaseCrop v n r m (nextPhase hn k).val)
  rw [← hM]
  by_cases hNext : k.val + 1 < n
  · rw [show (nextPhase hn k).val = k.val + 1 from Nat.mod_eq_of_lt hNext]
    exact hMatch.symm
  · have hEnd : k.val + 1 = n := by have := k.isLt; omega
    let t := u + phaseCrop v n r m 0
    have ht : (nextPhase hn k).val = 0 := by
      change (k.val + 1) % n = 0
      rw [hEnd, Nat.mod_self]
    have hPt (i : Fin d) : m ≤ t i :=
      (Nat.le_add_right _ _).trans ((phaseCrop_deep v n r m 0 i).trans (Nat.le_add_left _ _))
    have hD : cropDifference q t = n • v := by
      change cropDifference (u + phaseCrop v n r m (k.val+1)) (u + phaseCrop v n r m 0) = _
      rw [hEnd, signedCrop_add, signedCrop_same, zero_add, phaseCrop_wrap]
    have hW := onePeriodDepth_spec x q t
      (fun i => (Nat.le_add_right _ _).trans (hQ i)) hPt hD
    rw [ht]
    exact hMatch.symm.trans hW

theorem exists_bounded_phaseColor {d : ℕ} (v : Fin d → ℤ) (n r : ℕ) (hn : 0 < n) :
    ∃ c : OnePeriodArray Bool (n • v) → Fin (r + 1) × Fin 3,
      Measurable c ∧ ∀ (x y : OnePeriodArray Bool (n • v)),
        v ∉ periodGroup x.val → ∀ a b : Quadrant d,
        (∀ i, a i ≤ r) → (∀ i, b i ≤ r) → cropDifference a b = v →
        forward a x.val = forward b y.val → c x ≠ c y := by
  obtain ⟨paint, hPaint, hDiff⟩ := exists_measurable_cycleColor (rotatePhase (d := d) hn)
    (measurable_rotatePhase hn) n hn (rotatePhase_period hn)
  let depthColor (m : ℕ) : Fin (r+1) := ⟨m % (r+1), Nat.mod_lt _ (by omega)⟩
  let color (z : OnePeriodArray Bool (n • v)) :=
    (depthColor (onePeriodDepth z), paint (phaseName v n r z))
  refine ⟨color, ((measurable_of_countable depthColor).comp measurable_onePeriodDepth).prodMk
    (hPaint.comp (measurable_phaseName v n r)), ?_⟩
  intro x y hNon a b ha hb hab hf e
  have hClose := onePeriodDepth_close x y ha hb hf
  have modEq : onePeriodDepth x % (r+1) = onePeriodDepth y % (r+1) :=
    congrArg (fun p => p.1.val) e
  have hM := eq_of_bounded_diff_modEq hClose.1 hClose.2 modEq
  have e2 := congrArg Prod.snd e
  change paint (phaseName v n r x) = paint (phaseName v n r y) at e2
  rw [phaseName_match v n r hn x y hb hab hf hM] at e2
  exact hDiff _ (phaseName_not_fixed v n r hn x hNon) e2.symm

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPhaseColors

-- BEGIN COMPLETE MODULE ComparisonProof.BenchObservationColors
section
                                       
                                            
                                                 

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace HypersmoothCounterexamples.Comparisons

universe u

theorem exists_bounded_observationColor_for_displacement {d : ℕ} {X : Type u} [MeasurableSpace X]
    [AddAction (Quadrant d) X] (φ : ℕ → X → Quadrant d → Bool)
    (hφ : ∀ i, Measurable (φ i))
    (hCov : ∀ i (a : Quadrant d) x, φ i (a +ᵥ x) = forward a (φ i x))
    (v : Fin d → ℤ) (r : ℕ)
    (hTorsion : ∀ x i, ∃ n : ℕ, 0 < n ∧ n • v ∈ periodGroup (φ i x))
    (hNon : ∀ x, ∃ i, v ∉ periodGroup (φ i x)) :
    ∃ color : X → Fin (r + 1) × Fin 3, Measurable color ∧
      ∀ (x y : X) (a b : Quadrant d), (∀ i, a i ≤ r) → (∀ i, b i ≤ r) →
        a +ᵥ x = b +ᵥ y → cropDifference a b = v → color x ≠ color y := by
  classical
  let different (i : ℕ) (x : X) : Prop := v ∉ periodGroup (φ i x)
  have hDiff (i : ℕ) : MeasurableSet {x : X | different i x} :=
    ((measurableSet_periodGroup_mem v).preimage (hφ i)).compl
  let i (x : X) := Nat.find (hNon x)
  let z (x : X) := φ (i x) x
  have zMeas : Measurable z := Measurable.find (f := φ) (p := different) hφ hDiff hNon
  have zNon (x : X) : v ∉ periodGroup (z x) := Nat.find_spec (hNon x)
  have agrees (x y : X) (a b : Quadrant d) (h : a +ᵥ x = b +ᵥ y) (i : ℕ) :
      forward a (φ i x) = forward b (φ i y) := by
    rw [← hCov, ← hCov, h]
  have zAgrees (x y : X) (a b : Quadrant d) (h : a +ᵥ x = b +ᵥ y) :
      forward a (z x) = forward b (z y) := by
    have inv (j : ℕ) : different j x ↔ different j y := by
      unfold different
      rw [periodGroup_eq_of_commonFuture ⟨a, b, agrees x y a b h j⟩]
    have hI : i x = i y := le_antisymm
      (Nat.find_min' (hNon x) ((inv _).mpr (Nat.find_spec (hNon y))))
      (Nat.find_min' (hNon y) ((inv _).mp (Nat.find_spec (hNon x))))
    change forward a (φ (i x) x) = forward b (φ (i y) y)
    rw [← hI]
    exact agrees x y a b h _
  let isMultiple (n : ℕ) (x : X) := (n+1) • v ∈ periodGroup (z x)
  have hMult (x : X) : ∃ n, isMultiple n x := by
    obtain ⟨n, hn, hp⟩ := hTorsion x (i x)
    refine ⟨n - 1, ?_⟩
    change (n - 1 + 1) • v ∈ periodGroup (z x)
    rwa [show n - 1 + 1 = n by omega]
  have hMultM (n : ℕ) : MeasurableSet {x : X | isMultiple n x} :=
    (measurableSet_periodGroup_mem ((n+1) • v)).preimage zMeas
  choose C hCm hC using fun n : ℕ => exists_bounded_phaseColor v (n+1) r (Nat.succ_pos n)
  let sample (n : ℕ) (x : X) : Fin (r+1) × Fin 3 :=
    if h : isMultiple n x then C n ⟨z x, h⟩ else (0, 0)
  have hSample (n : ℕ) : Measurable (sample n) := by
    let S : Set X := {x | isMultiple n x}
    let f (x : S) := C n ⟨z x.val, x.property⟩
    have hM : Measurable f := (hCm n).comp (zMeas.comp measurable_subtype_coe).subtype_mk
    exact Measurable.dite hM measurable_const (hMultM n)
  let multiple (x : X) : ℕ := Nat.find (hMult x)
  let color (x : X) := sample (multiple x) x
  refine ⟨color, Measurable.find hSample hMultM hMult, ?_⟩
  intro x y a b ha hb he hv
  have hXY := zAgrees x y a b he
  have hP := periodGroup_eq_of_commonFuture ⟨a, b, hXY⟩
  have minEq : multiple x = multiple y := by
    have inv (n : ℕ) : isMultiple n x ↔ isMultiple n y := by simp only [isMultiple, hP]
    exact le_antisymm (Nat.find_min' (hMult x) ((inv _).mpr (Nat.find_spec (hMult y))))
      (Nat.find_min' (hMult y) ((inv _).mp (Nat.find_spec (hMult x))))
  let n := multiple x
  have ha' : isMultiple n x := Nat.find_spec (hMult x)
  have hb' : isMultiple n y := by
    have h : isMultiple (multiple y) y := Nat.find_spec (hMult y)
    rw [← minEq] at h
    exact h
  have hXYColor := hC n ⟨z x, ha'⟩ ⟨z y, hb'⟩ (zNon x) a b ha hb hv hXY
  change sample (multiple x) x ≠ sample (multiple y) y
  rw [← minEq]
  change sample n x ≠ sample n y
  rw [show sample n x = C n ⟨z x, ha'⟩ from dif_pos ha',
    show sample n y = C n ⟨z y, hb'⟩ from dif_pos hb']
  exact hXYColor

/-- A single finite palette handles all bounded nonzero displacements in the saturated group. -/
theorem boundedObservationColors {d : ℕ} {X : Type u} [MeasurableSpace X]
    [AddAction (Quadrant d) X] (Λ : AddSubgroup (Fin d → ℤ))
    (φ : ℕ → X → Quadrant d → Bool) (hφ : ∀ i, Measurable (φ i))
    (hCov : ∀ i (a : Quadrant d) x, φ i (a +ᵥ x) = forward a (φ i x))
    (hTorsion : ∀ x v, v ∈ Λ → ∀ i, ∃ n : ℕ, 0 < n ∧ n • v ∈ periodGroup (φ i x))
    (hPeriod : ∀ x v, (∀ i, IsEventualPeriod (φ i x) v) → v = 0)
    (r : ℕ) : ∃ m : ℕ, ∃ color : X → Fin m, Measurable color ∧
      ∀ (x y : X) (a b : Quadrant d), (∀ i, a i ≤ r) → (∀ i, b i ≤ r) →
        a +ᵥ x = b +ᵥ y → cropDifference a b ∈ Λ → a ≠ b → color x ≠ color y := by
  classical
  let V := {v : Fin d → ℤ // (∀ i, (v i).natAbs ≤ r) ∧ v ∈ Λ ∧ v ≠ 0}
  haveI : Finite V := by
    let f (v : V) (i : Fin d) : Fin (2*r+1) :=
      ⟨(v.val i + (r : ℤ)).toNat, by have := v.property.1 i; omega⟩
    apply Finite.of_injective f
    intro v w eq
    apply Subtype.ext
    funext i
    have h := congrArg (fun p => (p i).val) eq
    change (v.val i + (r : ℤ)).toNat = (w.val i + (r : ℤ)).toNat at h
    have := v.property.1 i
    have := w.property.1 i
    omega
  let n : ℕ := Nat.card (V → Fin (r+1) × Fin 3)
  letI : Fintype (V → Fin (r+1) × Fin 3) := Fintype.ofFinite _
  let code : (V → Fin (r+1) × Fin 3) ≃ Fin n :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  have existsNon (v : V) (x : X) : ∃ i, v.val ∉ periodGroup (φ i x) := by
    by_contra! h
    apply v.property.2.2 (hPeriod x v.val _)
    intro i
    obtain ⟨a,b,he,hd⟩ := mem_periodGroup.mp (h i)
    exact ⟨a,b,he,hd.symm⟩
  choose Cv hCv hSep using fun v : V =>
    exists_bounded_observationColor_for_displacement φ hφ hCov v.val r
      (fun x => hTorsion x _ v.property.2.1) (existsNon v)
  let name (x : X) (v : V) := Cv v x
  refine ⟨n, code ∘ name, (measurable_of_countable code).comp (measurable_pi_lambda _ hCv), ?_⟩
  intro x y a b ha hb he hΛ hne hEq
  have bound (i : Fin d) : ((cropDifference a b) i).natAbs ≤ r := by
    change ((a i : ℤ) - (b i : ℤ)).natAbs ≤ r
    have := ha i
    have := hb i
    omega
  let v : V := ⟨cropDifference a b, bound, hΛ, cropDifference_ne_zero hne⟩
  have eq := congrFun (code.injective hEq) v
  exact hSep v x y a b ha hb he rfl eq

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchObservationColors

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsPadding
section
                                   
                                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open Function

universe u v w

/-- Keep the initial coordinates of a site. -/
def periodHead {r s : ℕ} (hrs : r ≤ s) (q : Quadrant s) : Quadrant r :=
  fun i => q (i.castLE hrs)

/-- Zero the initial coordinates, retaining the rest. -/
def periodTail {s : ℕ} (r : ℕ) (q : Quadrant s) : Quadrant s :=
  fun i => if r ≤ i.val then q i else 0

/-- Embed a site in the initial coordinates, filling the rest with zeros. -/
def periodExtend {r s : ℕ} (q : Quadrant r) : Quadrant s :=
  fun i => if h : i.val < r then q ⟨i.val, h⟩ else 0

@[simp] theorem periodHead_add {r s : ℕ} (hrs : r ≤ s) (a b : Quadrant s) :
    periodHead hrs (a + b) = periodHead hrs a + periodHead hrs b := rfl

@[simp] theorem periodTail_add {s : ℕ} (r : ℕ) (a b : Quadrant s) :
    periodTail r (a + b) = periodTail r a + periodTail r b := by
  funext i
  simp only [periodTail, Pi.add_apply]
  split <;> simp_all

@[simp] theorem periodHead_zero {r s : ℕ} (hrs : r ≤ s) :
    periodHead hrs (0 : Quadrant s) = 0 := rfl

@[simp] theorem periodTail_zero {s : ℕ} (r : ℕ) :
    periodTail r (0 : Quadrant s) = 0 := by
  funext i
  simp [periodTail]

@[simp] theorem periodHead_extend {r s : ℕ} (hrs : r ≤ s) (q : Quadrant r) :
    periodHead hrs (periodExtend (s := s) q) = q := by
  funext i
  simp [periodHead, periodExtend, i.isLt]

@[simp] theorem periodTail_extend {r s : ℕ} (q : Quadrant r) :
    periodTail r (periodExtend (s := s) q) = 0 := by
  funext i
  by_cases hi : r ≤ i.val
  · simp [periodTail, periodExtend, hi, not_lt.mpr hi]
  · simp [periodTail, hi]

theorem periodHead_tail_injective {r s : ℕ} (hrs : r ≤ s) {a b : Quadrant s}
    (h₁ : periodHead hrs a = periodHead hrs b) (h₂ : periodTail r a = periodTail r b) :
    a = b := by
  funext i
  by_cases hi : i.val < r
  · exact congrFun h₁ ⟨i.val, hi⟩
  · simpa [periodTail, Nat.le_of_not_gt hi] using congrFun h₂ i

section Padding

variable {r s : ℕ} {A : Type u} {C : Type v} {K : Type w}
variable {code : K × A × Quadrant s → C}

/-- Add a constant stratum tag and record the coordinates in the new axes. -/
def periodPad (hrs : r ≤ s) (code : K × A × Quadrant s → C) (k : K)
    (x : Quadrant r → A) (q : Quadrant s) : C :=
  code (k, x (periodHead hrs q), periodTail r q)

theorem periodPad_crop {hrs : r ≤ s} (hcode : Injective code)
    {k l : K} {x y : Quadrant r → A} {a b : Quadrant s}
    (h : forward a (periodPad hrs code k x) = forward b (periodPad hrs code l y)) :
    k = l ∧ periodTail r a = periodTail r b ∧
    forward (periodHead hrs a) x = forward (periodHead hrs b) y := by
  have h0 := hcode (congrFun h 0)
  refine ⟨congrArg Prod.fst h0, ?_, ?_⟩
  · have htail : periodTail r (0 + a) = periodTail r (0 + b) :=
      congrArg (fun t : K × A × Quadrant s => t.2.2) h0
    simpa only [zero_add] using htail
  · funext v
    have hlabel : x (periodHead hrs (periodExtend v + a)) =
        y (periodHead hrs (periodExtend v + b)) :=
      congrArg (fun t : K × A × Quadrant s => t.2.1) (hcode (congrFun h (periodExtend v)))
    simpa only [periodHead_add, periodHead_extend, forward] using hlabel

theorem periodPad_free {hrs : r ≤ s} (hcode : Injective code) (k : K)
    {x : Quadrant r → A} (hx : HasFreeTranslates x) :
    HasFreeTranslates (periodPad hrs code k x) := by
  intro a b h
  obtain ⟨_, htail, hhead⟩ := periodPad_crop hcode h
  exact periodHead_tail_injective hrs (hx hhead) htail

theorem commonFuture_periodPad_same {hrs : r ≤ s} (hcode : Injective code) (k : K)
    (x y : Quadrant r → A) :
    CommonFuture x y ↔ CommonFuture (periodPad hrs code k x) (periodPad hrs code k y) := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨periodExtend a, periodExtend b, ?_⟩
    funext v
    have hlabel := congrFun h (periodHead hrs v)
    simpa only [forward, periodPad, periodHead_add, periodHead_extend, periodTail_add,
      periodTail_extend, add_zero] using
        congrArg (fun c => code (k, c, periodTail r v)) hlabel
  · rintro ⟨a, b, h⟩
    exact ⟨periodHead hrs a, periodHead hrs b, (periodPad_crop hcode h).2.2⟩

theorem periodPad_tags_of_commonFuture {r' : ℕ} {hrs : r ≤ s} {hr's : r' ≤ s}
    (hcode : Injective code) {k l : K} {x : Quadrant r → A} {y : Quadrant r' → A}
    (h : CommonFuture (periodPad hrs code k x) (periodPad hr's code l y)) : k = l := by
  obtain ⟨a, b, hab⟩ := h
  exact congrArg Prod.fst (hcode (congrFun hab 0))

theorem measurable_periodPad [MeasurableSpace K] [MeasurableSpace A] [MeasurableSpace C]
    {hrs : r ≤ s} (hcode : Measurable code) (k : K) :
    Measurable (periodPad hrs code k) := by
  apply measurable_pi_lambda
  intro q
  exact hcode.comp (measurable_const.prodMk
    ((measurable_pi_apply (periodHead hrs q)).prodMk measurable_const))

end Padding

theorem periodQuotientRank_le (d : ℕ) (P : AddSubgroup (Fin d → ℤ)) :
    periodQuotientRank d P ≤ d := by
  let W := Submodule.span ℚ ((fun h : Fin d → ℤ => fun i => (h i : ℚ)) '' (P : Set (Fin d → ℤ)))
  have h := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at h
  change Module.finrank ℚ ((Fin d → ℚ) ⧸ W) ≤ d
  omega

theorem periodQuotientRank_lt_of_ne_bot (d : ℕ) (P : AddSubgroup (Fin d → ℤ))
    (hP : P ≠ ⊥) : periodQuotientRank d P < d := by
  classical
  let W := Submodule.span ℚ ((fun h : Fin d → ℤ => fun i => (h i : ℚ)) '' (P : Set (Fin d → ℤ)))
  have hw : W ≠ ⊥ := by
    intro hw
    apply hP
    apply le_antisymm _ bot_le
    intro h hh
    have hcast : (fun i : Fin d => (h i : ℚ)) ∈ W :=
      Submodule.subset_span ⟨h, hh, rfl⟩
    have hzero : (fun i : Fin d => (h i : ℚ)) = 0 := by
      simpa [hw] using hcast
    change h = 0
    funext i
    have hi : (h i : ℚ) = 0 := congrFun hzero i
    exact_mod_cast hi
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  have hp : 0 < Module.finrank ℚ W := Module.finrank_pos
  have he := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at he
  change Module.finrank ℚ ((Fin d → ℚ) ⧸ W) < d
  omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsPadding

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsGluing
section
                                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u v

/-- The two reductions on any one fixed eventual-period stratum. -/
def PeriodRankReduces (D : ℕ) (A : Type u) [MeasurableSpace A]
    (P : AddSubgroup (Fin D → ℤ)) : Prop :=
  let r := periodQuotientRank D P
  (r = 0 → Smooth (PeriodStratumRel D A P)) ∧
    (0 < r → BorelReducible (PeriodStratumRel D A P) (FreeShiftRel r Cantor))

/-- Interpret a smooth classification as a free, zero-dimensional array. -/
theorem smooth_borelReducible_zero {X : Type u} [MeasurableSpace X]
    {E : X → X → Prop} (hE : Smooth E) :
    BorelReducible E (FreeShiftRel 0 Cantor) := by
  obtain ⟨f, hf, hrel⟩ := hE
  let g (x : X) : FreeArray 0 Cantor :=
    ⟨fun _ => f x, fun {_ _} _ => Subsingleton.elim _ _⟩
  refine ⟨g, (measurable_pi_lambda _ fun _ => hf).subtype_mk, ?_⟩
  intro x y
  rw [hrel]
  constructor
  · intro h
    exact ⟨0, 0, by funext q; exact h⟩
  · rintro ⟨a, b, h⟩
    exact congrFun h 0

/-- Glue Borel rank-stratum reductions using constant tags and the added site coordinates. -/
theorem glue_periodRanks {D s : ℕ} {X : Type u} {A : Type v}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableEq A]
    (F : X → Quadrant D → A) (hF : Measurable F)
    (rankBound : ∀ x, periodQuotientRank D (periodGroup (F x)) ≤ s)
    (stratum : ∀ P, PeriodRankReduces D A P) :
    BorelReducible (fun x y => CommonFuture (F x) (F y)) (FreeShiftRel s Cantor) := by
  classical
  let Parent := AddSubgroup (Fin D → ℤ)
  letI : Countable Parent := countable_periodSubgroups D
  let Index := {P : Parent // periodQuotientRank D P ≤ s}
  let idx (x : X) : Index := ⟨periodGroup (F x), rankBound x⟩
  let fiber (p : Index) : Set X := {x | idx x = p}
  have hfiber (p : Index) : MeasurableSet (fiber p) := by
    change MeasurableSet {x | idx x = p}
    rw [show {x | idx x = p} = F ⁻¹' {z | periodGroup z = p.val} by
      ext x
      change idx x = p ↔ periodGroup (F x) = p.val
      refine ⟨congrArg Subtype.val, fun h => ?_⟩
      apply Subtype.ext
      exact h]
    exact (measurableSet_periodGroup_eq p.val).preimage hF
  obtain ⟨tag, htag⟩ := exists_injective_nat Index
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      (ℕ × Cantor × Quadrant s)
  have branchExists (p : Index) :
      BorelReducible (fun x y : fiber p => CommonFuture (F x) (F y))
        (FreeShiftRel (periodQuotientRank D p.val) Cantor) := by
    have hP := stratum p.val
    have hP' : BorelReducible (PeriodStratumRel D A p.val)
        (FreeShiftRel (periodQuotientRank D p.val) Cantor) := by
      by_cases hp : periodQuotientRank D p.val = 0
      · have h := hP.1 hp
        rw [hp]
        exact smooth_borelReducible_zero h
      · exact hP.2 (Nat.pos_of_ne_zero hp)
    obtain ⟨g, hg, hrel⟩ := hP'
    let emb (x : fiber p) : PeriodStratum D A p.val :=
      ⟨F x, (periodGroup_eq_iff_stratum _ _).mp (congrArg Subtype.val x.property)⟩
    exact ⟨g ∘ emb, hg.comp (hF.comp measurable_subtype_coe).subtype_mk,
      fun x y => hrel (emb x) (emb y)⟩
  choose g hg hrel using branchExists
  let branch (p : Index) (x : fiber p) : FreeArray s Cantor :=
    ⟨periodPad p.property code (tag p) (g p x).val,
      periodPad_free hinj (tag p) (g p x).property⟩
  have hbranch (p : Index) : Measurable (branch p) :=
    ((measurable_periodPad hcode (tag p)).comp (measurable_subtype_coe.comp (hg p))).subtype_mk
  let f (x : X) : FreeArray s Cantor := branch (idx x) ⟨x, rfl⟩
  refine ⟨f, ?_, ?_⟩
  · intro t ht
    rw [show f ⁻¹' t = ⋃ p : Index, Subtype.val '' ((branch p) ⁻¹' t) by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hx
        exact ⟨idx x, ⟨x, rfl⟩, hx, rfl⟩
      · rintro ⟨p, z, hz, rfl⟩
        obtain ⟨z, hzP⟩ := z
        subst p
        exact hz]
    exact MeasurableSet.iUnion fun p =>
      (MeasurableEmbedding.subtype_coe (hfiber p)).measurableSet_image.mpr ((hbranch p) ht)
  · have same {p q : Index} (x : fiber p) (y : fiber q) (h : p = q) :
        CommonFuture (F x) (F y) ↔ FreeShiftRel s Cantor (branch p x) (branch q y) := by
      subst q
      exact (hrel p x y).trans (commonFuture_periodPad_same hinj (tag p) _ _)
    intro x y
    constructor
    · intro h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (Subtype.ext (periodGroup_eq_of_commonFuture h))).mp h
    · intro h
      have htag' : tag (idx x) = tag (idx y) := periodPad_tags_of_commonFuture hinj h
      exact (same ⟨x, rfl⟩ ⟨y, rfl⟩ (htag htag')).mpr h

theorem freeReplacement_of_periodRanks (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (cantorRank : ∀ D P, PeriodRankReduces D Cantor P)
    (arbitraryRank : ∀ D P, PeriodRankReduces D A P) :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) := by
  constructor
  · intro d _
    exact glue_periodRanks id measurable_id
      (fun x => periodQuotientRank_le d (periodGroup x)) (cantorRank d)
  · intro D hD
    have h := glue_periodRanks (X := NonfreeArray D A) (s := D - 1)
      Subtype.val measurable_subtype_coe (fun x => by
        have hp : periodGroup x.val ≠ ⊥ := fun e => x.property ((periodGroup_eq_bot_iff x.val).mp e)
        have hr := periodQuotientRank_lt_of_ne_bot D (periodGroup x.val) hp
        omega) (arbitraryRank D)
    obtain ⟨f, hf, hr⟩ := h
    exact ⟨Subtype.val ∘ f, measurable_subtype_coe.comp hf, hr⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsGluing

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsRank
section
                                   
                                    

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

namespace PeriodExpansion

variable {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
variable {L : PeriodLatticeModel D r P} (E : PeriodExpansion L)

noncomputable def orbitNames {A : Type u} (x : PeriodStratum D A P) (q : Quadrant r)
    (g : L.Torsion) (v : E.Site) : A :=
  E.label x (E.atBasis q g + v)

theorem orbitNames_range_of_equalTails {A : Type u} {x y : PeriodStratum D A P}
    {a b : Quadrant r} {s t : L.Torsion}
    (h : E.EqualTails x y (E.atBasis a s) (E.atBasis b t)) :
    Set.range (E.orbitNames x a) = Set.range (E.orbitNames y b) := by
  have incl {x' y' : PeriodStratum D A P} {a' b' : Quadrant r} {s' t' : L.Torsion}
      (h' : E.EqualTails x' y' (E.atBasis a' s') (E.atBasis b' t')) :
      Set.range (E.orbitNames x' a') ⊆ Set.range (E.orbitNames y' b') := by
    rintro _ ⟨z, rfl⟩
    refine ⟨t' + (z - s'), ?_⟩
    funext u
    have eq := (EqualTails.pad E h' (E.atBasis 0 (z - s'))) u
    rw [← E.atBasis_add, ← E.atBasis_add, add_zero, add_zero] at eq
    rw [show s' + (z - s') = z by abel] at eq
    exact eq.symm
  exact le_antisymm (incl h) (incl (fun u => (h u).symm))

/-- Alignment in the free lattice, with the remaining finite torsion lag. -/
theorem equalTails_at_basis_of_commonFuture {A : Type u} {x y : PeriodStratum D A P}
    (h : CommonFuture x.val y.val) :
    ∃ (a b : Quadrant r) (f : L.Torsion),
      E.EqualTails x y (E.atBasis a 0) (E.atBasis b f) := by
  obtain ⟨s, t, ht⟩ := E.equalTails_of_commonFuture h
  obtain ⟨a, b, hdiff, hpad⟩ := E.align s t
  let w : E.Site := (⟨periodBasisMap E.e b - L.proj t, hpad⟩, -(L.site s).2)
  have hw₁ : E.fromQuadrant s + w = E.atBasis a 0 := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj s + (periodBasisMap E.e b - L.proj t) = periodBasisMap E.e a
      calc
        L.proj s + (periodBasisMap E.e b - L.proj t) =
            (L.proj s - L.proj t) + periodBasisMap E.e b := by abel
        _ = periodBasisMap E.e a := by rw [← hdiff]; abel
    · change (L.site s).2 + -(L.site s).2 = 0
      exact add_neg_cancel _
  have hw₂ : E.fromQuadrant t + w = E.atBasis b ((L.site t).2 - (L.site s).2) := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj t + (periodBasisMap E.e b - L.proj t) = periodBasisMap E.e b
      abel
    · change (L.site t).2 + -(L.site s).2 = (L.site t).2 - (L.site s).2
      rw [sub_eq_add_neg]
  have hh := EqualTails.pad E ht w
  rw [hw₁, hw₂] at hh
  exact ⟨a, b, _, hh⟩

end PeriodExpansion

/-- Names of expanded configurations in the free quotient coordinates. -/
theorem periodStratum_reduces_to_free {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
    (L : PeriodLatticeModel D r P)
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] :
    BorelReducible (PeriodStratumRel D A P) (FreeShiftRel r Cantor) := by
  obtain ⟨E⟩ := exists_periodExpansion L
  let X := PeriodStratum D A P
  let Z := E.Site → A
  obtain ⟨code, hcode, hcodeConst, hcodeReflect⟩ := exists_finiteRange_code L.Torsion Z
  let name (x : X) (q : Quadrant r) := code (E.orbitNames x q)
  have hmeas : Measurable name := by
    apply measurable_pi_lambda
    intro q
    apply hcode.comp
    apply measurable_pi_lambda
    intro g
    apply measurable_pi_lambda
    intro u
    exact E.measurable_label (E.atBasis q g + u)
  have decode {x y : X} {a b : Quadrant r}
      (h : name x a = name y b) :
      ∃ s t, E.EqualTails x y (E.atBasis a s) (E.atBasis b t) := by
    obtain ⟨s, t, ht⟩ := hcodeReflect _ _ h
    exact ⟨s, t, fun u => congrFun ht u⟩
  have hfree (x : X) : HasFreeTranslates (name x) := by
    intro a b hab
    obtain ⟨s, t, ht⟩ := decode (by simpa only [forward, zero_add] using congrFun hab 0)
    have hs := E.self_of_equalTails x ht
    apply periodBasisMap_injective E.e
    exact congrArg (fun u : E.Site => u.1.val) hs
  refine ⟨fun x => ⟨name x, hfree x⟩, hmeas.subtype_mk, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨a, b, g, htail⟩ := E.equalTails_at_basis_of_commonFuture h
    refine ⟨a, b, ?_⟩
    funext v
    change name x (v + a) = name y (v + b)
    apply hcodeConst
    apply E.orbitNames_range_of_equalTails
    have hv := PeriodExpansion.EqualTails.pad E htail (E.atBasis v 0)
    rw [← E.atBasis_add, ← E.atBasis_add, add_zero, add_comm a v, add_comm b v] at hv
    exact hv
  · rintro ⟨a, b, hab⟩
    obtain ⟨s, t, ht⟩ := decode (by simpa only [forward, zero_add] using congrFun hab 0)
    exact E.commonFuture_of_equalTails ht

/-- A fixed period stratum is smooth at rank zero and otherwise reduces to a free Cantor shift. -/
theorem periodRankReduction_proof
    (D : ℕ) (A : Type u) [MeasurableSpace A] [StandardBorelSpace A]
    (P : AddSubgroup (Fin D → ℤ)) : PeriodRankReduces D A P := by
  obtain ⟨L⟩ := exists_periodLatticeModel D P
  have hr := periodStratum_reduces_to_free L A
  constructor
  · intro hzero
    rw [hzero] at hr
    obtain ⟨f, hf, hrel⟩ := hr
    refine ⟨fun x => (f x).val 0, (measurable_pi_apply 0).comp
      (measurable_subtype_coe.comp hf), ?_⟩
    intro x y
    rw [hrel]
    constructor
    · rintro ⟨a, b, h⟩
      have hh := congrFun h 0
      change (f x).val (0 + a) = (f y).val (0 + b) at hh
      rwa [Subsingleton.elim (0 + a) 0, Subsingleton.elim (0 + b) 0] at hh
    · intro h
      refine ⟨0, 0, ?_⟩
      funext w
      change (f x).val (w + 0) = (f y).val (w + 0)
      exact Subsingleton.elim (0 : Quadrant 0) (w + 0) ▸ h
  · intro _
    exact hr

/-- Padding and tagging combine all eventual-period strata into one free shift. -/
theorem freeReplacement_proof
    (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] :
    (∀ d : ℕ, 1 ≤ d → BorelReducible (ShiftRel d Cantor) (FreeShiftRel d Cantor)) ∧
    (∀ D : ℕ, 2 ≤ D → BorelReducible (NonfreeRel D A) (ShiftRel (D - 1) Cantor)) :=
  freeReplacement_of_periodRanks A (fun D P => periodRankReduction_proof D Cantor P)
    (fun D P => periodRankReduction_proof D A P)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsRank

-- BEGIN COMPLETE MODULE ComparisonProof.BenchSaturationProjection
section
                                             

set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

/-- The projection to the free part of a period quotient has the saturated kernel. -/
theorem periodLattice_fst_kernel_saturation {d r : ℕ} {P : AddSubgroup (Fin d → ℤ)}
    (L : PeriodLatticeModel d r P) (z : Fin d → ℤ) :
    (L.map z).1 = 0 ↔ z ∈ periodRationalSaturation P := by
  constructor
  · intro hf
    letI : Fintype L.Torsion := Fintype.ofFinite _
    let N := Fintype.card L.Torsion
    have hn : 0 < N := Fintype.card_pos
    have h : N • z ∈ P := by
      apply (L.mem_ker _).mp
      rw [map_nsmul]
      apply Prod.ext
      · change N • (L.map z).1 = 0
        rw [hf, nsmul_zero]
      · exact card_nsmul_eq_zero
    exact (periodRationalSpan_mem_iff P).mpr ⟨N, hn, h⟩
  · intro h
    obtain ⟨n,hn,hP⟩ := (periodRationalSpan_mem_iff P).mp
      (show rationalSite z ∈ periodRationalSpan P from h)
    have hz := (L.mem_ker _).mpr hP
    rw [map_nsmul] at hz
    have first := congrArg Prod.fst hz
    change n • (L.map z).1 = 0 at first
    funext i
    have hzero := congrFun first i
    change (n : ℤ) * (L.map z).1 i = 0 at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hn.ne')

theorem exists_periodSaturationSection {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) :
    let r := periodQuotientRank d P
    ∃ (q : (Fin d → ℤ) →+ (Fin r → ℤ)) (s : (Fin r → ℤ) →+ (Fin d → ℤ)),
      (∀ z, q z = 0 ↔ z ∈ periodRationalSaturation P) ∧
      Function.RightInverse s q := by
  classical
  let r := periodQuotientRank d P
  obtain ⟨L⟩ := exists_periodLatticeModel d P
  let q : (Fin d → ℤ) →+ (Fin r → ℤ) := (AddMonoidHom.fst _ _).comp L.map
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨v,hv⟩ := L.surjective (z,0)
    exact ⟨v,congrArg Prod.fst hv⟩
  choose b hb using fun j : Fin r => hq (Pi.single j 1)
  let s : (Fin r → ℤ) →+ (Fin d → ℤ) :=
    { toFun := fun v => ∑ j, v j • b j
      map_zero' := by simp
      map_add' := by intro x y; simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
  refine ⟨q, s, periodLattice_fst_kernel_saturation L, ?_⟩
  intro x
  change q (∑ j, x j • b j) = x
  rw [map_sum]
  simp only [map_zsmul, hb]
  have he (j : Fin r) : x j • (Pi.single j (1 : ℤ) : Fin r → ℤ) = Pi.single j (x j) := by
    funext i
    by_cases h : i = j <;> simp [Pi.single_apply, h]
  simp only [he]
  exact Finset.univ_sum_single x

theorem exists_periodSaturationProjection {d : ℕ} (P : AddSubgroup (Fin d → ℤ)) :
    ∃ proj : (Fin d → ℤ) →+ (Fin d → ℤ),
      (∀ z, proj z = 0 ↔ z ∈ periodRationalSaturation P) ∧
      ∀ z, z - proj z ∈ periodRationalSaturation P := by
  obtain ⟨q,s,hKer,hSection⟩ := exists_periodSaturationSection P
  refine ⟨s.comp q, ?_, ?_⟩
  · intro z
    have hInj := hSection.injective
    change s (q z) = 0 ↔ z ∈ periodRationalSaturation P
    rw [← s.map_zero, hInj.eq_iff]
    exact hKer z
  · intro z
    apply (hKer _).mp
    change q (z - s (q z)) = 0
    rw [map_sub, hSection _, sub_self]

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchSaturationProjection

-- BEGIN COMPLETE MODULE ComparisonProof.BenchRankOneLag
section
                                  
                                                
                                     

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators
open Function

namespace HypersmoothCounterexamples.Comparisons

universe u

namespace PeriodExpansion

variable {D r : ℕ} {P : AddSubgroup (Fin D → ℤ)}
variable {L : PeriodLatticeModel D r P} (E : PeriodExpansion L)

theorem basis_equalTails_with_lag {A : Type u} {x y : PeriodStratum D A P}
    {a b : Quadrant D} (h : forward a x.val = forward b y.val) :
    ∃ (α β : Quadrant r) (g : L.Torsion),
      E.EqualTails x y (E.atBasis α 0) (E.atBasis β g) ∧
      periodBasisMap E.e α - periodBasisMap E.e β =
        L.proj a - L.proj b +
          L.proj (periodDiagonal D (canonicalPeriodDepth y)) -
          L.proj (periodDiagonal D (canonicalPeriodDepth x)) := by
  let X := periodDiagonal D (canonicalPeriodDepth x)
  let Y := periodDiagonal D (canonicalPeriodDepth y)
  let s := a + Y
  let t := b + X
  have hs : s + X = (X+Y) + a := by dsimp [s]; abel
  have ht : t + Y = (X+Y) + b := by dsimp [t]; abel
  have hT : E.EqualTails x y (E.fromQuadrant s) (E.fromQuadrant t) := by
    apply E.equalTails_of_same_crop
    change forward (s+X) x.val = forward (t+Y) y.val
    rw [hs, ht]
    simpa only [quadrantForward_add] using congrArg (forward (X+Y)) h
  obtain ⟨α, β, hdiff, hpad⟩ := E.align s t
  let w : E.Site := (⟨periodBasisMap E.e β - L.proj t, hpad⟩, -(L.site s).2)
  have hw₁ : E.fromQuadrant s + w = E.atBasis α 0 := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj s + (periodBasisMap E.e β - L.proj t) = periodBasisMap E.e α
      calc
        L.proj s + (periodBasisMap E.e β - L.proj t) =
            (L.proj s - L.proj t) + periodBasisMap E.e β := by abel
        _ = periodBasisMap E.e α := by rw [← hdiff]; abel
    · exact add_neg_cancel (L.site s).2
  have hw₂ : E.fromQuadrant t + w = E.atBasis β ((L.site t).2 - (L.site s).2) := by
    apply E.val_injective
    rw [map_add, val_fromQuadrant, val_atBasis]
    refine Prod.ext ?_ ?_
    · change L.proj t + (periodBasisMap E.e β - L.proj t) = periodBasisMap E.e β
      abel
    · change (L.site t).2 + -(L.site s).2 = (L.site t).2 - (L.site s).2
      rw [sub_eq_add_neg]
  have hh := EqualTails.pad E hT w
  rw [hw₁, hw₂] at hh
  refine ⟨α, β, _, hh, hdiff.trans ?_⟩
  change L.proj (a+Y) - L.proj (b+X) = L.proj a - L.proj b + L.proj Y - L.proj X
  rw [map_add, map_add]
  abel

theorem exists_freeName_with_lag (A : Type u) [MeasurableSpace A] [StandardBorelSpace A] :
    ∃ name : PeriodStratum D A P → FreeArray r Cantor, Measurable name ∧
      ∀ (x y : PeriodStratum D A P) (a b : Quadrant D),
        forward a x.val = forward b y.val →
        ∃ α β : Quadrant r, forward α (name x).val = forward β (name y).val ∧
          periodBasisMap E.e α - periodBasisMap E.e β =
            L.proj a - L.proj b +
              L.proj (periodDiagonal D (canonicalPeriodDepth y)) -
              L.proj (periodDiagonal D (canonicalPeriodDepth x)) := by
  let X := PeriodStratum D A P
  let Z := E.Site → A
  obtain ⟨code, hcode, hcodeConst, hcodeReflect⟩ := exists_finiteRange_code L.Torsion Z
  let name (x : X) (q : Quadrant r) := code (E.orbitNames x q)
  have hmeas : Measurable name := by
    apply measurable_pi_lambda
    intro q
    apply hcode.comp
    apply measurable_pi_lambda
    intro g
    apply measurable_pi_lambda
    intro u
    exact E.measurable_label (E.atBasis q g + u)
  have hfree (x : X) : HasFreeTranslates (name x) := by
    intro a b e
    have h : name x a = name x b := by simpa only [forward, zero_add] using congrFun e 0
    obtain ⟨s,t,hst⟩ := hcodeReflect _ _ h
    have hs := E.self_of_equalTails x (fun u => congrFun hst u)
    apply periodBasisMap_injective E.e
    exact congrArg (fun u : E.Site => u.1.val) hs
  refine ⟨fun x => ⟨name x, hfree x⟩, hmeas.subtype_mk, ?_⟩
  intro x y a b h
  obtain ⟨α,β,g,hTail,hLag⟩ := E.basis_equalTails_with_lag h
  refine ⟨α,β,?_,hLag⟩
  funext v
  change name x (v + α) = name y (v + β)
  apply hcodeConst
  apply E.orbitNames_range_of_equalTails
  have hv := EqualTails.pad E hTail (E.atBasis v 0)
  rw [← E.atBasis_add, ← E.atBasis_add, add_zero, add_zero, add_comm α v, add_comm β v] at hv
  exact hv

end PeriodExpansion

noncomputable def freeQuadOneStep (x : FreeArray 1 Cantor) : FreeArray 1 Cantor :=
  ⟨forward (periodDiagonal 1 1) x.val, by
    apply (periodGroup_eq_bot_iff _).mp
    rw [periodGroup_forward]
    exact (periodGroup_eq_bot_iff _).mpr x.property⟩

theorem freeQuadOneStep_iterate (n : ℕ) (x : FreeArray 1 Cantor) :
    ((freeQuadOneStep^[n]) x).val = forward (periodDiagonal 1 n) x.val := by
  induction n with
  | zero => simp [show periodDiagonal 1 0 = 0 from rfl]
  | succ n ih =>
    rw [Function.iterate_succ_apply' freeQuadOneStep]
    change forward (periodDiagonal 1 1) ((freeQuadOneStep^[n]) x).val =
      forward (periodDiagonal 1 (n+1)) x.val
    rw [ih, quadrantForward_add]
    congr 1
    funext i
    change 1+n = n+1
    omega

theorem exists_freePlanarRankOne_indices :
    ∃ k : ℕ → FreeArray 1 Cantor → ℕ, (∀ n, Measurable (k n)) ∧
      ∀ (x y : FreeArray 1 Cantor) (a b : Quadrant 1),
        forward a x.val = forward b y.val →
        ∃ N, ∀ n ≥ N, (k n x : ℤ) - (k n y : ℤ) = (a 0 : ℤ) - (b 0 : ℤ) := by
  have hm : Measurable freeQuadOneStep :=
    ((measurable_quadrantForward _).comp measurable_subtype_coe).subtype_mk
  have hf (x : FreeArray 1 Cantor) : Function.Injective (fun n => (freeQuadOneStep^[n]) x) := by
    intro m n e
    have h := congrArg Subtype.val e
    rw [freeQuadOneStep_iterate, freeQuadOneStep_iterate] at h
    exact congrFun (x.property h) 0
  letI : StandardBorelSpace (FreeArray 1 Cantor) :=
    (measurableSet_hasFreeTranslates (A := Cantor)).standardBorel
  obtain ⟨k, hk, hEq⟩ := exists_aperiodicIterationPotentials freeQuadOneStep hm hf
  refine ⟨k, hk, ?_⟩
  intro x y a b h
  apply hEq x y (a 0) (b 0)
  apply Subtype.ext
  rw [freeQuadOneStep_iterate, freeQuadOneStep_iterate]
  have one (x : Quadrant 1) : periodDiagonal 1 (x 0) = x := by
    funext j
    exact congrArg x (Subsingleton.elim 0 j)
  rw [one,one]
  exact h

/-- A period stratum of quotient rank one has Borel approximations to its full saturated lag. -/
theorem exists_rankOneSaturatedPotentials {D : ℕ} (A : Type u)
    [MeasurableSpace A] [StandardBorelSpace A] (P : AddSubgroup (Fin D → ℤ))
    (hRank : periodQuotientRank D P = 1)
    (proj : (Fin D → ℤ) →+ (Fin D → ℤ))
    (hProj : ∀ v ∈ periodRationalSaturation P, proj v = 0) :
    ∃ p : ℕ → PeriodStratum D A P → Fin D → ℤ, (∀ n, Measurable (p n)) ∧
      ∀ (x y : PeriodStratum D A P) (a b : Quadrant D), forward a x.val = forward b y.val →
        ∃ N, ∀ n ≥ N, p n x - p n y = proj (cropDifference a b) := by
  let X := PeriodStratum D A P
  obtain ⟨L⟩ : Nonempty (PeriodLatticeModel D 1 P) :=
    hRank ▸ exists_periodLatticeModel D P
  obtain ⟨E⟩ := exists_periodExpansion L
  obtain ⟨name, hName, hLag⟩ := E.exists_freeName_with_lag A
  obtain ⟨k, hk, hK⟩ := exists_freePlanarRankOne_indices
  let q : (Fin D → ℤ) →+ (Fin 1 → ℤ) := (AddMonoidHom.fst _ _).comp L.map
  let one : Fin 1 → ℤ := fun _ => 1
  obtain ⟨w, hw⟩ := L.surjective (E.e one, 0)
  have hqw : q w = E.e one := congrArg Prod.fst hw
  let pos (n : ℕ) (x : X) := (k n (name x) : ℤ) • w + integralSite (periodDiagonal D (canonicalPeriodDepth x))
  let p (n : ℕ) (x : X) := proj (pos n x)
  have hP (n : ℕ) : Measurable (p n) := by
    exact (measurable_of_countable (fun t : ℕ × ℕ =>
      proj ((t.1 : ℤ) • w + integralSite (periodDiagonal D t.2)))).comp
      (((hk n).comp hName).prodMk (measurable_canonicalPeriodDepth P))
  refine ⟨p,hP,?_⟩
  intro x y a b he
  obtain ⟨α,β,hAB,hΔ⟩ := hLag x y a b he
  obtain ⟨N, hN⟩ := hK (name x) (name y) α β hAB
  refine ⟨N, fun n hn => ?_⟩
  have hl : (k n (name x) : ℤ) - (k n (name y) : ℤ) = (α 0 : ℤ) - (β 0 : ℤ) := hN n hn
  have hBasis (a : Quadrant 1) : periodBasisMap E.e a = (a 0 : ℤ) • q w := by
    change E.e (integralSite a) = _
    rw [hqw, ← map_zsmul]
    congr 1
    funext t
    change (a t : ℤ) = (a 0 : ℤ) * 1
    rw [mul_one, show t = 0 from Subsingleton.elim _ _]
  have hFree : q (pos n x - pos n y) = q (cropDifference a b) := by
    rw [signedCrop_eq_sub, map_sub, map_sub]
    change q ((k n (name x) : ℤ) • w + integralSite (periodDiagonal D (canonicalPeriodDepth x))) -
      q ((k n (name y) : ℤ) • w + integralSite (periodDiagonal D (canonicalPeriodDepth y))) =
      L.proj a - L.proj b
    simp only [map_add, map_zsmul]
    change ((k n (name x) : ℤ) • q w + L.proj (periodDiagonal D (canonicalPeriodDepth x))) -
      ((k n (name y) : ℤ) • q w + L.proj (periodDiagonal D (canonicalPeriodDepth y))) =
      L.proj a - L.proj b
    have hInc :
        (k n (name x) : ℤ) • q w - (k n (name y) : ℤ) • q w =
          (α 0 : ℤ) • q w - (β 0 : ℤ) • q w := by
      have h := congrArg (fun c : ℤ => c • q w) hl
      simpa only [sub_eq_add_neg, add_zsmul, neg_zsmul] using h
    rw [hBasis, hBasis, ← hInc] at hΔ
    calc
      _ = ((k n (name x) : ℤ) • q w - (k n (name y) : ℤ) • q w) +
          L.proj (periodDiagonal D (canonicalPeriodDepth x)) -
          L.proj (periodDiagonal D (canonicalPeriodDepth y)) := by abel
      _ = _ := by rw [hΔ]; abel
  have hKer : pos n x - pos n y - cropDifference a b ∈ periodRationalSaturation P := by
    apply (periodLattice_fst_kernel_saturation L _).mp
    change q (pos n x - pos n y - cropDifference a b) = 0
    rw [map_sub, hFree, sub_self]
  have hz := hProj _ hKer
  rw [map_sub, map_sub, sub_eq_zero] at hz
  exact hz

theorem exists_lowRankSaturatedPotentials {D : ℕ} (A : Type u)
    [MeasurableSpace A] [StandardBorelSpace A] (P : AddSubgroup (Fin D → ℤ))
    (hRank : periodQuotientRank D P ≤ 1)
    (proj : (Fin D → ℤ) →+ (Fin D → ℤ))
    (hProj : ∀ v ∈ periodRationalSaturation P, proj v = 0) :
    ∃ p : ℕ → PeriodStratum D A P → Fin D → ℤ, (∀ n, Measurable (p n)) ∧
      ∀ (x y : PeriodStratum D A P) (a b : Quadrant D), forward a x.val = forward b y.val →
        ∃ N, ∀ n ≥ N, p n x - p n y = proj (cropDifference a b) := by
  by_cases h : periodQuotientRank D P = 0
  · obtain ⟨q, _, hKer, _⟩ := exists_periodSaturationSection P
    have zeroProj (v : Fin D → ℤ) : proj v = 0 := by
      apply hProj
      apply (hKer v).mp
      haveI : Subsingleton (Fin (periodQuotientRank D P) → ℤ) := by
        rw [h]
        infer_instance
      exact Subsingleton.elim _ _
    exact ⟨fun _ _ => 0, fun _ => measurable_const, fun _ _ a b _ => ⟨0, fun _ _ => by
      rw [zeroProj (cropDifference a b), sub_self]⟩⟩
  · exact exists_rankOneSaturatedPotentials A P (by omega) proj hProj

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchRankOneLag

-- BEGIN COMPLETE MODULE ComparisonProof.BenchPlanarCriterion
section
                                              
                                          
                                             
                                      
                                        

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace HypersmoothCounterexamples.Comparisons

open Filter Function

/-- Exact Borel synchronization of crops in free finite-alphabet planes. -/
def FreeFinitePlanarCrops : Prop :=
  ∀ m : ℕ, ∃ C : ℕ → FreeArray 2 (Fin m → Bool) → Quadrant 2,
    (∀ n, Measurable (C n)) ∧
    ∀ x y : FreeArray 2 (Fin m → Bool), FreeShiftRel 2 (Fin m → Bool) x y →
      ∀ᶠ n in atTop, forward (C n x) x.val = forward (C n y) y.val

theorem bench_hypersmooth_of_planar_observations_of_free_crops
    (hFreeCrops : FreeFinitePlanarCrops)
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant 2) X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (φ : ℕ → X → Quadrant 2 → Bool)
    (hφ : ∀ i, Measurable (φ i))
    (hequiv : ∀ (i : ℕ) (a : Quadrant 2) (x : X),
      φ i (a +ᵥ x) = forward a (φ i x))
    (hperiod : ∀ (x : X) (v : Fin 2 → ℤ), (∀ i, IsEventualPeriod (φ i x) v) → v = 0) :
    Hypersmooth (ActionRel (d := 2) (X := X)) := by
  apply hypersmooth_of_observationRankStrata φ hφ hequiv
  intro N P
  let S := observationRankStratum φ N P
  letI : StandardBorelSpace S := (measurableSet_observationRankStratum φ hφ N P).standardBorel
  have hInv (a : Quadrant 2) (x : S) : a +ᵥ x.val ∈ S :=
    (observationRankStratum_invariant φ hequiv N P x.val (a +ᵥ x.val)
      (bench_actionRel_translate a x.val)).mp x.property
  letI : AddAction (Quadrant 2) S :=
    { vadd := fun a x => ⟨a +ᵥ x.val,hInv a x⟩
      zero_vadd := fun x => Subtype.ext (zero_vadd (Quadrant 2) x.val)
      add_vadd := fun a b x => Subtype.ext (add_vadd a b x.val) }
  have hAction (a : Quadrant 2) (x : S) : (a +ᵥ x).val = a +ᵥ x.val := rfl
  have hRestrict : ∀ x y : S, ActionRel (d := 2) x.val y.val ↔ ActionRel (d := 2) x y := by
    intro x y
    constructor
    · rintro ⟨a,b,h⟩
      exact ⟨a,b,Subtype.ext h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨a,b,congrArg Subtype.val h⟩
  apply hypersmooth_of_borelReducible (D := ActionRel (d := 2) (X := S))
    (⟨id,measurable_id,hRestrict⟩ : BorelReducible _ _)
  have hTS (a : Quadrant 2) : Measurable (fun x : S => a +ᵥ x) :=
    ((hT a).comp measurable_subtype_coe).subtype_mk
  let A := Fin (N+1) → Bool
  let name (x : S) : PeriodStratum 2 A P := ⟨observationPrefix φ N x.val,
    (periodGroup_eq_iff_stratum P _).mp x.property.1⟩
  have hn : Measurable name :=
    ((measurable_observationPrefix φ hφ N).comp measurable_subtype_coe).subtype_mk
  have hCrop (x y : S) (a b : Quadrant 2) (h : a +ᵥ x = b +ᵥ y) :
      forward a (name x).val = forward b (name y).val := by
    change forward a (observationPrefix φ N x.val) = forward b (observationPrefix φ N y.val)
    rw [← observationPrefix_covariant φ hequiv, ← observationPrefix_covariant φ hequiv]
    rw [← hAction a x, ← hAction b y, h]
  by_cases hP : P = ⊥
  · let freeName (x : S) : FreeArray 2 A := ⟨(name x).val,
      (periodGroup_eq_bot_iff _).mp (x.property.1.trans hP)⟩
    have hf : Measurable freeName := (measurable_subtype_coe.comp hn).subtype_mk
    obtain ⟨C,hC,hSync⟩ := hFreeCrops (N+1)
    let p (n : ℕ) (x : S) := integralSite (C n (freeName x))
    refine bench_hypersmooth_of_planar_alignment hTS ⊥ (AddMonoidHom.id _)
      (fun v => by simp) ?_ p (fun n => (measurable_of_countable integralSite).comp ((hC n).comp hf)) ?_
    · intro r
      refine ⟨1,fun _ => 0,measurable_const,fun x y a b ha hb he h hne => ?_⟩
      exact (hne ((signedCrop_eq_zero_iff a b).mp h)).elim
    · intro x y a b he
      filter_upwards [hSync (freeName x) (freeName y) ⟨a,b,hCrop x y a b he⟩] with n h
      let c := C n (freeName x)
      let d := C n (freeName y)
      have hcd : forward c (name x).val = forward d (name y).val := h
      have e : forward (c+b) (name y).val = forward (a+d) (name y).val := calc
        _ = forward c (forward b (name y).val) := (quadrantForward_add _ _ _).symm
        _ = forward c (forward a (name x).val) := congrArg (forward c) (hCrop x y a b he).symm
        _ = forward a (forward c (name x).val) := by
          rw [quadrantForward_add,quadrantForward_add,add_comm c a]
        _ = forward a (forward d (name y).val) := congrArg (forward a) hcd
        _ = _ := quadrantForward_add _ _ _
      have eh := (freeName y).property e
      change integralSite c - integralSite d = cropDifference a b
      exact (signedCrop_eq_iff_add c d a b).mpr eh
  · obtain ⟨proj,hKer,hProj⟩ := exists_periodSaturationProjection P
    have hr : periodQuotientRank 2 P ≤ 1 := by
      have := periodQuotientRank_lt_of_ne_bot 2 P hP
      omega
    obtain ⟨p,hp,hSync⟩ := exists_lowRankSaturatedPotentials A P hr proj
      (fun z hz => (hKer z).mpr hz)
    have hPalette := boundedObservationColors (X := S) (periodRationalSaturation P) (fun i x => φ i x.val)
        (fun i => (hφ i).comp measurable_subtype_coe) (fun i a x => hequiv i a x.val)
        (fun x v hv i => observationRankStratum_torsion φ x.property hv i)
        (fun x v => hperiod x.val v)
    exact bench_hypersmooth_of_planar_alignment hTS (periodRationalSaturation P) proj hProj
      hPalette (fun n x => p n (name x)) (fun n => (hp n).comp hn) (fun x y a b he =>
        eventually_atTop.mpr (hSync (name x) (name y) a b (hCrop x y a b he)))

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchPlanarCriterion

-- BEGIN COMPLETE MODULE ComparisonProof.BenchSchneiderConclusion
section
                                           
                                            
                                           

set_option autoImplicit false

open Set Filter

namespace HypersmoothCounterexamples.Comparisons

theorem freeFinitePlanarCrops_of_unitDirectionCropDichotomies
    (hBase : ∀ (B : Type) [MeasurableSpace B] [StandardBorelSpace B] [Finite B],
      ∀ p q : Quadrant 2, IsUnitDirection p q → UnitDirectionCropDichotomy B p q) :
    FreeFinitePlanarCrops := by
  intro m
  let A := Fin m → Bool
  let X := FreeArray 2 A
  obtain ⟨C,hC,hSync⟩ := synchronizedCropsOn_univ_of_unitDirectionCropDichotomies A hBase
  let into (x : X) : (Set.univ : Set X) := ⟨x,Set.mem_univ _⟩
  have hInto : Measurable into := measurable_id.subtype_mk
  refine ⟨fun n x => C n (into x),fun n => (hC n).comp hInto,?_⟩
  intro x y e
  exact eventually_atTop.mpr (hSync (into x) (into y) e)

theorem freeFinitePlanarCrops_of_four_unit_crop_cases
    (h0 : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (Pi.single 0 1) 0)
    (h1 : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (Pi.single 1 1) 0)
    (hD : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (periodDiagonal 2 1) 0)
    (hM : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (Pi.single 0 1) (Pi.single 1 1)) :
    FreeFinitePlanarCrops := by
  apply freeFinitePlanarCrops_of_unitDirectionCropDichotomies
  intro A _ _ _ p q hp
  exact unitDirectionCropDichotomy_of_four_cases A (h0 A) (h1 A) (hD A) (hM A) p q hp

/-- Horizontal, diagonal and mixed directions suffice for the crop synchronization theorem. -/
theorem freeFinitePlanarCrops_of_three_unit_crop_cases
    (hHorizontal : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (Pi.single 0 1) 0)
    (hDiagonal : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (periodDiagonal 2 1) 0)
    (hMixed : ∀ (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A],
      UnitDirectionCropDichotomy A (Pi.single 0 1) (Pi.single 1 1)) :
    FreeFinitePlanarCrops :=
  freeFinitePlanarCrops_of_four_unit_crop_cases hHorizontal
    (fun A _ _ _ => axis1_unitDirectionCropDichotomy (hHorizontal A)) hDiagonal hMixed

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.BenchSchneiderConclusion

-- BEGIN COMPLETE MODULE Solutions.ComparisonPlanarObservations
section
                                          
                                           
                                            
                                         
                                               

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

private theorem finitePlanarCrops : FreeFinitePlanarCrops := by
  have first (A : Type) [MeasurableSpace A] [StandardBorelSpace A] [Finite A] :
      UnitDirectionCropDichotomy A (Pi.single 0 1) 0 := by
    have eq : axisSite (0 : Fin 2) 1 = Pi.single 0 1 := by
      funext i
      fin_cases i <;> simp [axisSite]
    simpa only [eq] using horizontalUnitCropDichotomy A
  exact freeFinitePlanarCrops_of_four_unit_crop_cases first
    (fun A => axis1_unitDirectionCropDichotomy (first A))
    (fun A => diagonal_unitDirectionCropDichotomy A)
    mixed_unitDirectionCropDichotomy

theorem hypersmooth_of_planar_observations
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant 2) X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (_hfree : ∀ x : X, Function.Injective (fun a : Quadrant 2 => a +ᵥ x))
    (φ : ℕ → X → Quadrant 2 → Bool)
    (hφ : ∀ i, Measurable (φ i))
    (hequiv : ∀ (i : ℕ) (a : Quadrant 2) (x : X), φ i (a +ᵥ x) = forward a (φ i x))
    (hperiod : ∀ (x : X) (v : Fin 2 → ℤ), (∀ i, IsEventualPeriod (φ i x) v) → v = 0) :
    Hypersmooth (ActionRel (d := 2) (X := X)) :=
  bench_hypersmooth_of_planar_observations_of_free_crops finitePlanarCrops X hT φ hφ hequiv hperiod

theorem planarObservationCriterion : PlanarObservationCriterion :=
  hypersmooth_of_planar_observations

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE Solutions.ComparisonPlanarObservations

set_option autoImplicit false
set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples in
theorem solution
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant 2) X]
    (hT : ∀ a : Quadrant 2, Measurable (fun x : X => a +ᵥ x))
    (hfree : ∀ x : X, Function.Injective (fun a : Quadrant 2 => a +ᵥ x))
    (φ : ℕ → X → Quadrant 2 → Bool)
    (hφ : ∀ i, Measurable (φ i))
    (hequiv : ∀ (i : ℕ) (a : Quadrant 2) (x : X), φ i (a +ᵥ x) = forward a (φ i x))
    (hperiod : ∀ (x : X) (v : Fin 2 → ℤ), (∀ i, IsEventualPeriod (φ i x) v) → v = 0) :
    Hypersmooth (ActionRel (d := 2) (X := X)) := by
  first
  | exact @HypersmoothCounterexamples.Comparisons.hypersmooth_of_planar_observations
  | apply @HypersmoothCounterexamples.Comparisons.hypersmooth_of_planar_observations <;> assumption

#print axioms solution

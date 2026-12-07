-- Prove2me | solution 1 for BorelGraphMission.weilacher_integerAction_edgeColoring
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-07T09:56:46.131495+00:00
-- url     : https://prove2.me/submissions/41e3e930-6c93-4726-8c60-32ea91aefd92

import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Range
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Order.Disjointed
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.CantorScheme

set_option autoImplicit false

/- From BorelGraphMission.EdgeGrid. -/

section
/-! Finite orbit balls and their Borel component relations. -/

namespace BorelGraphMission

open Function Set Relation

universe u

namespace FreeBorelIntegerAction

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

theorem act_neg_left (a : Fin n → ℤ) (x : X) : A.act (-a) (A.act a x) = x := by
  rw [← A.add_act, neg_add_cancel, A.zero_act]

theorem act_neg_right (a : Fin n → ℤ) (x : X) : A.act a (A.act (-a) x) = x := by
  rw [← A.add_act, add_neg_cancel, A.zero_act]

theorem act_injective (a : Fin n → ℤ) : Injective (A.act a) := by
  intro x y h
  simpa only [A.act_neg_left] using congrArg (A.act (-a)) h

theorem act_free_injective (x : X) : Injective (fun a : Fin n → ℤ => A.act a x) := by
  intro a b h
  change A.act a x = A.act b x at h
  have he : A.act (-b + a) x = x := by
    rw [A.add_act, h, A.act_neg_left]
  exact (neg_add_eq_zero.mp (A.free _ _ he)).symm

def integerBox (r : ℕ) : Set (Fin n → ℤ) :=
  {a | ∀ i, (a i).natAbs ≤ r}

theorem integerBox_finite (n r : ℕ) : (integerBox (n := n) r).Finite := by
  let I := Set.Icc (-(r : ℤ)) (r : ℤ)
  haveI : Finite I := (Set.finite_Icc _ _).to_subtype
  let f (a : integerBox (n := n) r) (j : Fin n) : I :=
    ⟨a.val j, by
      have hh := a.property j
      change -(r : ℤ) ≤ a.val j ∧ a.val j ≤ (r : ℤ)
      omega⟩
  haveI : Finite (integerBox (n := n) r) := Finite.of_injective f
    (fun _ _ h => Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j)))
  exact Set.toFinite _

def Within (r : ℕ) (x y : X) : Prop :=
  ∃ a ∈ integerBox r, A.act a x = y

theorem within_refl (r : ℕ) (x : X) : A.Within r x x :=
  ⟨0, fun _ => Nat.zero_le _, A.zero_act x⟩

theorem within_mono {r s : ℕ} (h : r ≤ s) {x y : X} :
    A.Within r x y → A.Within s x y :=
  fun ⟨a,ha,he⟩ => ⟨a, fun i => (ha i).trans h, he⟩

theorem within_symm {r : ℕ} {x y : X} (h : A.Within r x y) : A.Within r y x := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨-a, fun i => by simpa using ha i, A.act_neg_left a x⟩

theorem within_add {r s : ℕ} {x y z : X} (hxy : A.Within r x y) (hyz : A.Within s y z) :
    A.Within (r+s) x z := by
  obtain ⟨a,ha,rfl⟩ := hxy
  obtain ⟨b,hb,rfl⟩ := hyz
  refine ⟨b+a, fun i => ?_, A.add_act b a x⟩
  change (b i + a i).natAbs ≤ r+s
  exact (Int.natAbs_add_le _ _).trans (by have h := ha i; have hh := hb i; omega)

theorem within_zero_iff {x y : X} : A.Within 0 x y ↔ x = y := by
  constructor
  · rintro ⟨a,ha,he⟩
    have hzero : a = 0 := by
      funext i
      have h := ha i
      change a i = 0
      omega
    simpa [hzero, A.zero_act] using he
  · rintro rfl
    exact A.within_refl _ _

def OrbitBall (r : ℕ) (x : X) : Set X := {y | A.Within r x y}

theorem orbitBall_finite (r : ℕ) (x : X) : (A.OrbitBall r x).Finite :=
  (integerBox_finite n r).image (fun a => A.act a x)

def vicinity (r : ℕ) (S : Set X) : Set X := {x | ∃ y ∈ S, A.Within r y x}

theorem vicinity_mono {r s : ℕ} {S T : Set X} (hr : r ≤ s) (hS : S ⊆ T) :
    A.vicinity r S ⊆ A.vicinity s T :=
  fun _ ⟨y,hy,he⟩ => ⟨y, hS hy, A.within_mono hr he⟩

theorem subset_vicinity (r : ℕ) (S : Set X) : S ⊆ A.vicinity r S :=
  fun x hx => ⟨x,hx,A.within_refl r x⟩

theorem vicinity_vicinity_subset (r s : ℕ) (S : Set X) :
    A.vicinity s (A.vicinity r S) ⊆ A.vicinity (r+s) S :=
  fun _ ⟨_, ⟨z,hz,hzy⟩, hyx⟩ => ⟨z,hz,A.within_add hzy hyx⟩

variable [StandardBorelSpace X]

theorem within_measurable (r : ℕ) :
    MeasurableSet {p : X × X | A.Within r p.1 p.2} := by
  have h : {p : X × X | A.Within r p.1 p.2} =
      ⋃ a : integerBox (n := n) r, {p : X × X | A.act a.val p.1 = p.2} := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion]
    exact ⟨fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩, fun ⟨a,he⟩ => ⟨a.val,a.property,he⟩⟩
  rw [h]
  exact MeasurableSet.iUnion fun a =>
    measurableSet_eq_fun ((A.measurable_act a.val).comp measurable_fst) measurable_snd

omit [StandardBorelSpace X] in
theorem vicinity_measurable (r : ℕ) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (A.vicinity r S) := by
  have h : A.vicinity r S = ⋃ a : integerBox (n := n) r, (A.act (-a.val)) ⁻¹' S := by
    ext x
    simp only [vicinity, mem_setOf_eq, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨y,hy,a,ha,rfl⟩
      exact ⟨⟨a,ha⟩, by simpa only [A.act_neg_left] using hy⟩
    · rintro ⟨a,ha⟩
      exact ⟨_,ha,a.val,a.property,A.act_neg_right a.val x⟩
  rw [h]
  exact MeasurableSet.iUnion fun a => A.measurable_act _ hS

def WithinOn (r : ℕ) (S : Set X) (x y : X) : Prop :=
  x ∈ S ∧ y ∈ S ∧ A.Within r x y

def Component (r : ℕ) (S : Set X) (x : X) : Set X :=
  {y | ReflTransGen (A.WithinOn r S) x y}

omit [StandardBorelSpace X] in
theorem component_of_withinOn {r : ℕ} {S : Set X} {x y : X}
    (h : A.WithinOn r S x y) : y ∈ A.Component r S x := ReflTransGen.single h

omit [StandardBorelSpace X] in
theorem component_symm {r : ℕ} {S : Set X} {x y : X}
    (h : y ∈ A.Component r S x) : x ∈ A.Component r S y :=
  ReflTransGen.symmetric (fun _ _ hxy => ⟨hxy.2.1, hxy.1, A.within_symm hxy.2.2⟩) h

omit [StandardBorelSpace X] in
theorem component_target_mem {r : ℕ} {S : Set X} {x y : X}
    (hx : x ∈ S) (h : y ∈ A.Component r S x) : y ∈ S := by
  cases h with
  | refl => exact hx
  | tail _ hlast => exact hlast.2.1

omit [StandardBorelSpace X] in
theorem component_mono {r s : ℕ} {S T : Set X} (hr : r ≤ s) (hST : S ⊆ T) (x : X) :
    A.Component r S x ⊆ A.Component s T x :=
  fun _ h => h.mono fun _ _ hxy =>
    ⟨hST hxy.1, hST hxy.2.1, A.within_mono hr hxy.2.2⟩

omit [StandardBorelSpace X] in
theorem component_subset_orbit (r : ℕ) (S : Set X) (x : X) :
    A.Component r S x ⊆ Set.range (fun a => A.act a x) := by
  intro y hy
  induction hy with
  | refl => exact ⟨0,A.zero_act x⟩
  | tail _ h yz =>
    obtain ⟨a,ha⟩ := yz
    obtain ⟨b,_,hb⟩ := h.2.2
    rw [← ha] at hb
    exact ⟨b+a,(A.add_act b a x).trans hb⟩

omit [StandardBorelSpace X] in
theorem component_orbit_countable (r : ℕ) (S : Set X) (x : X) :
    (A.Component r S x).Countable :=
  (Set.countable_range (fun a => A.act a x)).mono (A.component_subset_orbit r S x)

def saturation (r : ℕ) (S T : Set X) : Set X :=
  T ∪ {x | ∃ y ∈ T ∩ S, x ∈ A.Component r S y}

omit [StandardBorelSpace X] in
theorem saturation_measurable (r : ℕ) {S T : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    MeasurableSet (A.saturation r S T) := by
  let F (U : Set X) : Set X := U ∪ (A.vicinity r (U ∩ S) ∩ S)
  have hFm (U : Set X) (hU : MeasurableSet U) : MeasurableSet (F U) :=
    hU.union ((A.vicinity_measurable r (hU.inter hS)).inter hS)
  have hStep : ∀ m, MeasurableSet (F^[m] T) := by
    intro m
    induction m with
    | zero => exact hT
    | succ m hm => rw [Function.iterate_succ_apply']; exact hFm _ hm
  have hr {x y : X} {m : ℕ} (hx : x ∈ F^[m] T) (hy : A.WithinOn r S x y) :
      y ∈ F^[m+1] T := by
    rw [Function.iterate_succ_apply']
    exact .inr ⟨⟨x,⟨hx,hy.1⟩,hy.2.2⟩, hy.2.1⟩
  have h : A.saturation r S T = ⋃ m, F^[m] T := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro (hx | ⟨y,hy,h⟩)
      · exact ⟨0,hx⟩
      · induction h with
        | refl => exact ⟨0,hy.1⟩
        | tail _ hl ih =>
          obtain ⟨m,hm⟩ := ih
          exact ⟨m+1,hr hm hl⟩
    · rintro ⟨m,hm⟩
      induction m generalizing x with
      | zero => exact .inl hm
      | succ m ih =>
        rw [Function.iterate_succ_apply'] at hm
        rcases hm with hx | ⟨⟨y,⟨hy,hys⟩,hyx⟩,hxs⟩
        · exact ih _ hx
        · rcases ih _ hy with h | ⟨z,hz,hh⟩
          · exact .inr ⟨y,⟨h,hys⟩,ReflTransGen.single ⟨hys,hxs,hyx⟩⟩
          · exact .inr ⟨z,hz,hh.tail ⟨hys,hxs,hyx⟩⟩
  rw [h]
  exact MeasurableSet.iUnion hStep

end FreeBorelIntegerAction

end BorelGraphMission
end

/- From BorelGraphMission.EdgeSeparation. -/

section
/-! Separation of orbit balls via bounded components at increasingly large scales. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set Relation
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

def BoundedComponents (r : ℕ) (S : Set X) (b : ℕ) : Prop :=
  ∀ x ∈ S, A.Component r S x ⊆ A.OrbitBall b x

theorem boundedComponents_finite {r b : ℕ} {S : Set X} (h : A.BoundedComponents r S b)
    (x : X) (hx : x ∈ S) : (A.Component r S x).Finite :=
  (A.orbitBall_finite b x).subset (h x hx)

theorem boundedComponents_mono {r s b c : ℕ} {S T : Set X}
    (h : A.BoundedComponents s T c) (hS : S ⊆ T) (hrs : r ≤ s) (hcb : c ≤ b) :
    A.BoundedComponents r S b := by
  intro x hx y hy
  exact A.within_mono hcb (h x (hS hx) (A.component_mono hrs hS x hy))

private theorem component_vicinity {r a : ℕ} {S T : Set X} (hT : T ⊆ A.vicinity a S)
    {x y : X} (hy : y ∈ S) (hyx : A.Within a y x) :
    A.Component r T x ⊆ A.vicinity a (A.Component (a+r+a) S y) := by
  intro z hz
  induction hz with
  | refl => exact ⟨y, ReflTransGen.refl, hyx⟩
  | tail _ hzz' ih =>
    obtain ⟨w,hw,hwz⟩ := ih
    obtain ⟨w',hw',hwz'⟩ := hT hzz'.2.1
    have hww' := A.within_add (A.within_add hwz hzz'.2.2) (A.within_symm hwz')
    exact ⟨w', hw.tail ⟨A.component_target_mem hy hw, hw', hww'⟩, hwz'⟩

theorem boundedComponents_vicinity {r a b : ℕ} {S T : Set X}
    (hT : T ⊆ A.vicinity a S) (hS : A.BoundedComponents (a+r+a) S b) :
    A.BoundedComponents r T (a+b+a) := by
  intro x hx z hz
  obtain ⟨y,hy,hyx⟩ := hT hx
  obtain ⟨w,hw,hwz⟩ := A.component_vicinity hT hy hyx hz
  exact A.within_add (A.within_add (A.within_symm hyx) (hS y hy hw)) hwz

theorem saturation_extensive (r : ℕ) (S T : Set X) : T ⊆ A.saturation r S T :=
  Set.subset_union_left

theorem saturation_subset_vicinity {r b : ℕ} {S : Set X}
    (hS : A.BoundedComponents r S b) (T : Set X) :
    A.saturation r S T ⊆ A.vicinity b T := by
  intro x hx
  rcases hx with hx | ⟨y,hy,h⟩
  · exact A.subset_vicinity b T hx
  · exact ⟨y,hy.1,hS y hy.2 h⟩

theorem component_absorbed_by_saturation {r : ℕ} {S T : Set X}
    {x y : X} (hy : y ∈ A.saturation r S T) (hyS : y ∈ S) (h : x ∈ A.Component r S y) :
    x ∈ A.saturation r S T := by
  rcases hy with hy | ⟨z,hz,hzy⟩
  · exact .inr ⟨y,⟨hy,hyS⟩,h⟩
  · exact .inr ⟨z,hz,hzy.trans h⟩

variable [StandardBorelSpace X]

def dividedBy (r : ℕ) (S : Set X) : Set X :=
  A.vicinity r S ∩ A.vicinity r Sᶜ

omit [StandardBorelSpace X] in
theorem dividedBy_measurable (r : ℕ) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (A.dividedBy r S) :=
  (A.vicinity_measurable r hS).inter (A.vicinity_measurable r hS.compl)

omit [StandardBorelSpace X] in
private theorem atomOn_ball {r s : ℕ} {S : Set X} {x y : X}
    (hxy : A.Within s x y)
    (h : A.OrbitBall (s+r) x ⊆ S ∨ Disjoint (A.OrbitBall (s+r) x) S) :
    y ∉ A.dividedBy r S := by
  rintro ⟨⟨z,hz,hzy⟩,w,hw,hwy⟩
  rcases h with h | h
  · exact hw (h (A.within_add hxy (A.within_symm hwy)))
  · exact Set.disjoint_left.mp h (A.within_add hxy (A.within_symm hzy)) hz

omit [StandardBorelSpace X] in
theorem two_borel_parts_of_separated_covers (r : ℕ) (V : ℕ → Set X)
    (hV : ∀ j, MeasurableSet (V j))
    (hbound : ∀ j, ∃ b, A.BoundedComponents (3*r) (V j) b)
    (hcover : ∀ x, ∃ j, A.OrbitBall r x ⊆ V j)
    (hsep : ∀ j m, j < m → ∀ x ∈ V j,
      A.OrbitBall (4*r) x ⊆ V m ∨ Disjoint (A.OrbitBall (4*r) x) (V m)) :
    ∃ S : Set X, MeasurableSet S ∧
      (∀ x ∈ S, (A.Component r S x).Finite) ∧
      ∀ x ∈ Sᶜ, (A.Component r Sᶜ x).Finite := by
  let S := ⋃ j, A.dividedBy r (V j)
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun j => A.dividedBy_measurable r (hV j)
  let P (x : X) (j : ℕ) := x ∈ A.dividedBy r (V j)
  have hP {x : X} : x ∈ S ↔ ∃ j, P x j := Set.mem_iUnion
  have hnear {x y : X} (hxy : A.Within r x y) {j m : ℕ}
      (hj : P x j) (hm : P y m) : j = m := by
    have hlt {x y : X} (hxy : A.Within r x y) {j m : ℕ}
        (hj : P x j) (hm : P y m) (hjm : j < m) : False := by
      obtain ⟨z,hz,hzx⟩ := hj.1
      have hzy : A.Within (r+r) z y := A.within_add hzx hxy
      have hsub : A.OrbitBall (r+r+r) z ⊆ A.OrbitBall (4*r) z :=
        fun _ h => A.within_mono (by omega) h
      have hf : A.OrbitBall (r+r+r) z ⊆ V m ∨
          Disjoint (A.OrbitBall (r+r+r) z) (V m) :=
        (hsep j m hjm z hz).imp (fun h => hsub.trans h) (fun h => h.mono_left hsub)
      exact A.atomOn_ball hzy hf hm
    rcases lt_trichotomy j m with hlt' | he | hgt'
    · exact (hlt hxy hj hm hlt').elim
    · exact he
    · exact (hlt (A.within_symm hxy) hm hj hgt').elim
  have hinside {x y : X} (hy : y ∈ Sᶜ) (hxy : A.Within r x y) {j : ℕ}
      (hj : A.OrbitBall r x ⊆ V j) : A.OrbitBall r y ⊆ V j := by
    intro z hzz
    by_contra hzn
    apply hy
    apply hP.mpr
    exact ⟨j, ⟨y,hj hxy,A.within_refl r y⟩, ⟨z,hzn,A.within_symm hzz⟩⟩
  refine ⟨S,hSm,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := hP.mp hx
    obtain ⟨b,hb⟩ := hbound j
    have hlarge : A.BoundedComponents r (A.vicinity r (V j)) (r+b+r) :=
      A.boundedComponents_vicinity Subset.rfl (by
        simpa only [show r+r+r = 3*r by omega] using hb)
    have hx' : x ∈ A.vicinity r (V j) := hj.1
    refine (A.boundedComponents_finite hlarge x hx').subset ?_
    intro y hxy
    have h : P y j ∧ y ∈ A.Component r (A.vicinity r (V j)) x := by
      induction hxy with
      | refl => exact ⟨hj,ReflTransGen.refl⟩
      | tail _ hed ih =>
        obtain ⟨m,hm⟩ := hP.mp hed.2.1
        have he := hnear hed.2.2 ih.1 hm
        subst m
        exact ⟨hm,ih.2.tail ⟨ih.1.1,hm.1,hed.2.2⟩⟩
    exact h.2
  · intro x hx
    obtain ⟨j,hj⟩ := hcover x
    obtain ⟨b,hb⟩ := hbound j
    have hsmall : A.BoundedComponents r (V j) b :=
      A.boundedComponents_mono hb Subset.rfl (by omega) le_rfl
    have hx' : x ∈ V j := hj (A.within_refl _ _)
    refine (A.boundedComponents_finite hsmall x hx').subset ?_
    intro y hxy
    have h : A.OrbitBall r y ⊆ V j ∧ y ∈ A.Component r (V j) x := by
      induction hxy with
      | refl => exact ⟨hj,ReflTransGen.refl⟩
      | tail _ hed ih =>
        have hh := hinside hed.2.1 hed.2.2 ih.1
        exact ⟨hh,ih.2.tail ⟨ih.1 (A.within_refl _ _),hh (A.within_refl _ _),hed.2.2⟩⟩
    exact h.2

end BorelGraphMission.FreeBorelIntegerAction
end

/- From BorelGraphMission.EdgeSeparatedCovers. -/

section
/-! Bounded multicolor covers yield Borel asymptotic separation index at most one.
This is the construction of Conley, Jackson, Marks, Seward, and Tucker-Drob
in *Borel asymptotic dimension and hyperfinite equivalence relations*,
Lemmas 4.5 and 4.7 and Theorem 4.8(a). -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set Relation
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

private def scaleSaturation (a : ℕ → ℕ) (V : ℕ → Set X) (i : ℕ) (T : Set X) : Set X :=
  A.saturation (2*a i) (A.vicinity (2*a i) (V i)) T

private def applySaturations (a : ℕ → ℕ) (V : ℕ → Set X)
    (indices : List ℕ) (T : Set X) : Set X :=
  indices.foldr (A.scaleSaturation a V) T

private theorem applySaturations_extensive (a : ℕ → ℕ) (V : ℕ → Set X)
    (indices : List ℕ) (T : Set X) : T ⊆ A.applySaturations a V indices T := by
  induction indices with
  | nil => exact Subset.rfl
  | cons i is ih =>
    exact ih.trans (A.saturation_extensive _ _ _)

private theorem applySaturations_upper (a b : ℕ → ℕ) (V : ℕ → Set X)
    (hV : ∀ i, A.BoundedComponents (6*a i) (V i) (b i))
    (indices : List ℕ) (T : Set X) :
    A.applySaturations a V indices T ⊆
      A.vicinity ((indices.map (fun i => 4*a i + b i)).sum) T := by
  induction indices with
  | nil => exact A.subset_vicinity 0 T
  | cons i is ih =>
    have hv : A.BoundedComponents (2*a i) (A.vicinity (2*a i) (V i)) (4*a i+b i) := by
      have h : A.BoundedComponents (2*a i) (A.vicinity (2*a i) (V i))
          ((2*a i) + b i + (2*a i)) :=
        A.boundedComponents_vicinity Subset.rfl (by simpa [show (2*a i)+(2*a i)+(2*a i) = 6*a i by omega] using hV i)
      simpa only [show (2*a i)+b i+(2*a i) = 4*a i+b i by omega] using h
    have hsub := (A.saturation_subset_vicinity hv (A.applySaturations a V is T)).trans
      ((A.vicinity_mono le_rfl ih).trans (A.vicinity_vicinity_subset _ _ _))
    simpa only [applySaturations, List.foldr_cons, scaleSaturation, List.map_cons, List.sum_cons,
      Nat.add_comm (4*a i+b i)] using hsub

private theorem applySaturations_measurable (a : ℕ → ℕ) (V : ℕ → Set X)
    (hV : ∀ i, MeasurableSet (V i)) (indices : List ℕ) {T : Set X}
    (hT : MeasurableSet T) : MeasurableSet (A.applySaturations a V indices T) := by
  induction indices with
  | nil => exact hT
  | cons i is ih =>
    exact A.saturation_measurable _ (A.vicinity_measurable _ (hV i)) ih

private theorem inflate_sequence (a b r : ℕ → ℕ) (V : ℕ → Set X)
    (hVm : ∀ i, MeasurableSet (V i)) (hV : ∀ i, A.BoundedComponents (6*a i) (V i) (b i))
    (ha : ∀ i, r i + ((List.range i).map (fun j => 4*a j + b j)).sum ≤ a i) :
    ∃ U : ℕ → Set X,
      (∀ i, MeasurableSet (U i)) ∧ (∀ i, V i ⊆ U i) ∧
      (∀ i, A.BoundedComponents (r i) (U i) (a i+b i+a i)) ∧
      (∀ i j, i < j → ∀ x ∈ U i,
        A.OrbitBall (r i) x ⊆ U j ∨ Disjoint (A.OrbitBall (r i) x) (U j)) := by
  let U (j : ℕ) := A.applySaturations a V (List.range j) (V j)
  have hUi (i : ℕ) : U i ⊆ A.vicinity (a i) (V i) := by
    exact (A.applySaturations_upper a b V hV (List.range i) (V i)).trans
      (A.vicinity_mono (by have h := ha i; omega) Subset.rfl)
  refine ⟨U,fun j => A.applySaturations_measurable a V hVm _ (hVm j),
    fun j => A.applySaturations_extensive a V _ _, ?_, ?_⟩
  · intro i
    exact A.boundedComponents_vicinity (hUi i)
      (A.boundedComponents_mono (hV i) Subset.rfl (by have h := ha i; omega) le_rfl)
  · intro i j hij x hx
    let rest := List.range' (i+1) (j-(i+1))
    let T := A.applySaturations a V rest (V j)
    let B := A.vicinity (2*a i) (V i)
    let W := A.saturation (2*a i) B T
    have hdecomp : U j = A.applySaturations a V (List.range i) W := by
      have h : List.range j = List.range i ++ i :: rest := by
        change List.range j = List.range i ++ i :: List.range' (i+1) (j-(i+1))
        simp only [← List.range'_succ, List.range_eq_range']
        have hj : i + (j-(i+1)+1) = j := by omega
        simpa only [Nat.zero_add, hj] using
          (List.range'_append_1 (s := 0) (m := i) (n := j-(i+1)+1)).symm
      simpa only [U, applySaturations, List.foldr_append, List.foldr_cons, W, B, T,
        scaleSaturation] using congrArg
          (fun l => l.foldr (A.scaleSaturation a V) (V j)) h
    have hBa : A.OrbitBall (a i) x ⊆ B := by
      intro y hxy
      obtain ⟨z,hz,hzx⟩ := hUi i hx
      exact ⟨z,hz,A.within_mono (by omega) (A.within_add hzx hxy)⟩
    have hcomponent {y z : X} (hy : y ∈ A.OrbitBall (a i) x)
        (hz : z ∈ A.OrbitBall (a i) x) : z ∈ A.Component (2*a i) B y :=
      A.component_of_withinOn ⟨hBa hy,hBa hz,
        A.within_mono (by omega) (A.within_add (A.within_symm hy) hz)⟩
    have hr : r i ≤ a i := by have h := ha i; omega
    by_cases hmeet : ∃ y ∈ A.OrbitBall (a i) x, y ∈ W
    · obtain ⟨y,hy,hyW⟩ := hmeet
      left
      intro z hz
      rw [hdecomp]
      exact A.applySaturations_extensive a V _ _ (A.component_absorbed_by_saturation hyW (hBa hy)
        (hcomponent hy (A.within_mono hr hz)))
    · right
      rw [Set.disjoint_left]
      intro z hz hzU
      rw [hdecomp] at hzU
      obtain ⟨y,hy,hz'⟩ := A.applySaturations_upper a b V hV (List.range i) W hzU
      exact hmeet ⟨y,A.within_mono (ha i) (A.within_add hz (A.within_symm hz')),hy⟩

structure ScaleCover (r q : ℕ) where
  carrier : Fin q → Set X
  bound : ℕ
  measurable : ∀ j, MeasurableSet (carrier j)
  cover : ∀ x, ∃ j, x ∈ carrier j
  bounded : ∀ j, A.BoundedComponents r (carrier j) bound

private theorem make_separated_scale_covers {q : ℕ} (C : ∀ t : ℕ, A.ScaleCover t q) (r : ℕ → ℕ) :
    ∃ U : ℕ → Fin q → Set X, ∃ b : ℕ → ℕ,
      (∀ i j, MeasurableSet (U i j)) ∧
      (∀ i x, ∃ j, x ∈ U i j) ∧
      (∀ i j, A.BoundedComponents (r i) (U i j) (b i)) ∧
      (∀ i m, i < m → ∀ j x, x ∈ U i j →
        A.OrbitBall (r i) x ⊆ U m j ∨ Disjoint (A.OrbitBall (r i) x) (U m j)) := by
  let a : ℕ → ℕ := Nat.rec (r 0) (fun j v => v + (4*v + (C (6*v)).bound) + r (j+1))
  let b (i : ℕ) := (C (6*a i)).bound
  have ha (i : ℕ) : r i + ((List.range i).map (fun j => 4*a j + b j)).sum ≤ a i := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have he : a (i+1) = a i + (4*a i + b i) + r (i+1) := rfl
      rw [he, List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      omega
  have ex (j : Fin q) := A.inflate_sequence a b r (fun i => (C (6*a i)).carrier j)
    (fun i => (C (6*a i)).measurable j) (fun i => (C (6*a i)).bounded j) ha
  choose V hVm hVcov hVb hVsep using ex
  exact ⟨fun i j => V j i, fun i => a i+b i+a i, fun i j => hVm j i,
    (fun i x => (C (6*a i)).cover x |>.imp (fun j hj => hVcov j i hj)),
    fun i j => hVb j i, fun i m him j x hx => hVsep j i m him x hx⟩

private def frequentColor {q : ℕ} (U : ℕ → Fin q → Set X) (j : Fin q) : Set X :=
  {x | ∀ i : ℕ, ∃ m : ℕ, i ≤ m ∧ x ∈ U m j}

private theorem frequentColor_measurable {q : ℕ} {U : ℕ → Fin q → Set X}
    (hU : ∀ i j, MeasurableSet (U i j)) (j : Fin q) : MeasurableSet (frequentColor U j) := by
  have h : frequentColor U j = ⋂ i : ℕ, ⋃ m : ℕ, ⋃ _ : i ≤ m, U m j := by
    ext x
    simp [frequentColor]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun _ => hU m j

omit [MeasurableSpace X] in
private theorem frequentColor_exists {q : ℕ} {U : ℕ → Fin q → Set X}
    (hU : ∀ i x, ∃ j, x ∈ U i j) (x : X) : ∃ j, x ∈ frequentColor U j := by
  by_contra! h
  have h' (j : Fin q) : ∃ i : ℕ, ∀ m : ℕ, i ≤ m → x ∉ U m j := by
    simpa only [frequentColor, Set.mem_setOf_eq, not_forall, not_exists, not_and] using h j
  choose i hi using h'
  obtain ⟨j,hj⟩ := hU (Finset.univ.sup i) x
  exact hi j _ (Finset.le_sup (Finset.mem_univ j)) hj

private def leastFrequentColor {q : ℕ} (U : ℕ → Fin q → Set X) (j : Fin q) : Set X :=
  frequentColor U j \ ⋃ l : Fin q, ⋃ _ : l < j, frequentColor U l

private theorem leastFrequentColor_measurable {q : ℕ} {U : ℕ → Fin q → Set X}
    (hU : ∀ i j, MeasurableSet (U i j)) (j : Fin q) : MeasurableSet (leastFrequentColor U j) :=
  (frequentColor_measurable hU j).diff (MeasurableSet.iUnion fun l =>
    MeasurableSet.iUnion fun _ => frequentColor_measurable hU l)

omit [MeasurableSpace X] in
private theorem leastFrequentColor_exists {q : ℕ} {U : ℕ → Fin q → Set X}
    (hU : ∀ i x, ∃ j, x ∈ U i j) (x : X) : ∃ j, x ∈ leastFrequentColor U j := by
  let J := Finset.univ.filter fun j => x ∈ frequentColor U j
  have hJ : J.Nonempty := by
    obtain ⟨j,hj⟩ := frequentColor_exists hU x
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩
  let j := J.min' hJ
  refine ⟨j,(Finset.mem_filter.mp (Finset.min'_mem J hJ)).2,?_⟩
  simp only [mem_iUnion, not_exists]
  intro l hlt hl
  exact (not_lt_of_ge (Finset.min'_le J l (Finset.mem_filter.mpr
    ⟨Finset.mem_univ l,hl⟩))) hlt

omit [MeasurableSpace X] in
private theorem leastFrequentColor_unique {q : ℕ} {U : ℕ → Fin q → Set X} {x : X}
    {j l : Fin q} (hj : x ∈ leastFrequentColor U j) (hl : x ∈ leastFrequentColor U l) : j = l := by
  rcases lt_trichotomy j l with h | he | h
  · exact (hl.2 (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨h,hj.1⟩⟩)).elim
  · exact he
  · exact (hj.2 (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨h,hl.1⟩⟩)).elim

variable [StandardBorelSpace X]

theorem two_borel_parts_of_scaleCovers {q : ℕ} (C : ∀ t : ℕ, A.ScaleCover t q) (r : ℕ) :
    ∃ S : Set X, MeasurableSet S ∧
      (∀ x ∈ S, (A.Component r S x).Finite) ∧
      ∀ x ∈ Sᶜ, (A.Component r Sᶜ x).Finite := by
  let radius (i : ℕ) := 4*r+i
  obtain ⟨U,b,hUm,hUc,hUb,hUsep⟩ := A.make_separated_scale_covers C radius
  have frequentBalls {j : Fin q} {x : X} (hx : x ∈ frequentColor U j) (s p : ℕ) :
      ∃ m ≥ p, A.OrbitBall s x ⊆ U m j := by
    obtain ⟨i,his,hi⟩ := hx s
    obtain ⟨m,hm,hx'⟩ := hx (max p (i+1))
    rcases hUsep i m (by omega) j x hi with h | h
    · exact ⟨m,by omega,fun _ hy => h (A.within_mono (by dsimp [radius]; omega) hy)⟩
    · exact (Set.disjoint_left.mp h (A.within_refl _ _) hx').elim
  have freq_invariant {s : ℕ} {x y : X} (hxy : A.Within s x y) (j : Fin q) :
      x ∈ frequentColor U j ↔ y ∈ frequentColor U j := by
    have himp {x y : X} (hxy : A.Within s x y) (hx : x ∈ frequentColor U j) :
        y ∈ frequentColor U j := by
      intro p
      obtain ⟨m,hm,h⟩ := frequentBalls hx s p
      exact ⟨m,hm,h hxy⟩
    exact ⟨himp hxy, himp (A.within_symm hxy)⟩
  have least_invariant {s : ℕ} {x y : X} (hxy : A.Within s x y) (j : Fin q) :
      x ∈ leastFrequentColor U j ↔ y ∈ leastFrequentColor U j := by
    have himp {x y : X} (hxy : A.Within s x y) (hx : x ∈ leastFrequentColor U j) :
        y ∈ leastFrequentColor U j := by
      refine ⟨(freq_invariant hxy j).mp hx.1,?_⟩
      rintro hy
      obtain ⟨l,hl⟩ := mem_iUnion.mp hy
      obtain ⟨hlt,hy⟩ := mem_iUnion.mp hl
      exact hx.2 (mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨hlt,(freq_invariant hxy l).mpr hy⟩⟩)
    exact ⟨himp hxy,himp (A.within_symm hxy)⟩
  let V (i : ℕ) := ⋃ j : Fin q, leastFrequentColor U j ∩ U i j
  apply A.two_borel_parts_of_separated_covers r V
  · intro i
    exact MeasurableSet.iUnion fun j => (leastFrequentColor_measurable hUm j).inter (hUm i j)
  · intro i
    refine ⟨b i, ?_⟩
    intro x hx y hy
    obtain ⟨j,hj,hx'⟩ := mem_iUnion.mp hx
    have hf : y ∈ leastFrequentColor U j ∧ y ∈ A.Component (3*r) (U i j) x := by
      induction hy with
      | refl => exact ⟨hj,ReflTransGen.refl⟩
      | tail _ h ih =>
        have h'y := (least_invariant h.2.2 j).mp ih.1
        obtain ⟨k,hk,hk'⟩ := mem_iUnion.mp h.2.1
        have he := leastFrequentColor_unique h'y hk
        subst k
        exact ⟨h'y,ih.2.tail ⟨A.component_target_mem hx' ih.2,hk',h.2.2⟩⟩
    exact A.within_mono le_rfl
      (hUb i j x hx' (A.component_mono (by dsimp [radius]; omega) Subset.rfl x hf.2))
  · intro x
    obtain ⟨j,hj⟩ := leastFrequentColor_exists hUc x
    obtain ⟨m,_,hm⟩ := frequentBalls hj.1 r 0
    exact ⟨m,fun y hy => mem_iUnion.mpr ⟨j,(least_invariant hy j).mp hj,hm hy⟩⟩
  · intro i m him x hx
    obtain ⟨j,hj,hx'⟩ := mem_iUnion.mp hx
    rcases hUsep i m him j x hx' with h | h
    · exact .inl (fun y hy => mem_iUnion.mpr ⟨j,(least_invariant hy j).mp hj,
        h (A.within_mono (by dsimp [radius]; omega) hy)⟩)
    · right
      rw [Set.disjoint_left]
      intro y hy hyV
      obtain ⟨k,hk,hk'⟩ := mem_iUnion.mp hyV
      have he := leastFrequentColor_unique ((least_invariant hy j).mp hj) hk
      subst k
      exact Set.disjoint_left.mp h (A.within_mono (by dsimp [radius]; omega) hy) hk'

end BorelGraphMission.FreeBorelIntegerAction
end

/- From BorelGraphMission.CountableCover. -/

section
/-
Adapted by Codex for Mathlib c5ea003 from David Benbennick's public
Lusin–Novikov Lean solution on Prove2Me, under Apache-2.0.
https://prove2.me/theorems/56a36182-ad8e-45dd-8475-a3b0c721fc6a
Accepted submission f9fe662d-527c-4889-82f1-90b6df10dbbc.
The mathematical proof follows Forte Shinko's Lusin–Novikov via sigma-ideals.
The code was adapted to the pinned Mathlib revision.
-/


/-!
# Lusin–Novikov via a σ-ideal

This file proves that a continuous map from a complete separable metric space
with countable fibres is covered by countably many Borel partial sections.
Following Forte Shinko, the proof studies the σ-ideal generated by Borel sets
on which the map is injective. A Cantor scheme of closed sets rules out a
nonempty remainder outside the ideal.
-/

set_option autoImplicit false

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-! ## §A. Shinko's theorem (metric form) -/
/-- A Borel partial section of `f`: a Borel set on which `f` is injective. -/
def IsBorelSection (f : X → Y) (A : Set X) : Prop :=
  MeasurableSet A ∧ InjOn f A

/-- Shinko's σ-ideal `I`: sets covered by countably many Borel partial sections. -/
def InI (f : X → Y) (A : Set X) : Prop :=
  ∃ S : ℕ → Set X, (∀ n, IsBorelSection f (S n)) ∧ A ⊆ ⋃ n, S n

end CFWPlan.Route
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-!
# Shinko's theorem in the metric setting

The definitions `IsBorelSection`, `InI`, and `IsNullFam` belong to `CFWPlan.Route`.
The lemmas in this section develop their properties and construct the Cantor
scheme used to obtain a countable cover.
-/
/-! ### A1. The σ-ideal `I` -/
/-- **A1a.** `I` is hereditary. -/
theorem InI.mono {f : X → Y} {A B : Set X} (hB : InI f B) (hAB : A ⊆ B) : InI f A := by
  obtain ⟨S, hS, hBS⟩ := hB
  exact ⟨S, hS, hAB.trans hBS⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A1b.** Borel partial sections are in `I`. -/
theorem inI_of_isBorelSection {f : X → Y} {A : Set X} (hA : IsBorelSection f A) : InI f A :=
  ⟨fun _ => A, fun _ => hA, subset_iUnion (fun _ : ℕ => A) 0⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- The empty set is a Borel partial section. -/
theorem isBorelSection_empty (f : X → Y) : IsBorelSection f ∅ :=
  ⟨MeasurableSet.empty, injOn_empty f⟩

/-- The empty set is in `I`. -/
theorem inI_empty (f : X → Y) : InI f ∅ :=
  inI_of_isBorelSection (isBorelSection_empty f)

/-- **A1c.** `I` is closed under countable unions. -/
theorem InI.iUnion {ι : Type*} [Countable ι] {f : X → Y} {A : ι → Set X}
    (hA : ∀ i, InI f (A i)) : InI f (⋃ i, A i) := by
  choose S hS hAS using hA
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine InI.mono (inI_empty f) ?_
    intro x hx
    obtain ⟨i, _⟩ := mem_iUnion.1 hx
    exact (IsEmpty.false i).elim
  · obtain ⟨e, he⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun m => S (e m).1 (e m).2, fun m => hS _ _, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAS i hi)
    obtain ⟨m, hm⟩ := he (i, n)
    exact mem_iUnion.2 ⟨m, by rw [hm]; exact hn⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Shinko's "null" finite family: a Borel cover `(B i)` of `Y`, indexed like the family,
with each `G i ∩ f⁻¹(B i)` in `I`. A singleton family `{A}` is null iff `A ∈ I`. -/
def IsNullFam {τ : Type*} (f : X → Y) (G : τ → Set X) : Prop :=
  ∃ B : τ → Set Y, (∀ i, MeasurableSet (B i)) ∧ (∀ y, ∃ i, y ∈ B i) ∧
    ∀ i, InI f (G i ∩ f ⁻¹' B i)

end CFWPlan.Route
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- `I` is closed under binary unions. -/
theorem InI.union {f : X → Y} {A B : Set X} (hA : InI f A) (hB : InI f B) : InI f (A ∪ B) := by
  rw [union_eq_iUnion]
  exact InI.iUnion fun b => by cases b <;> assumption

/-! ### A2–A5. Null families -/
/-- **A2a.** A family with an empty member is null. -/
theorem isNullFam_of_eq_empty {τ : Type*} {f : X → Y} {G : τ → Set X} {i₀ : τ}
    (h : G i₀ = ∅) : IsNullFam f G := by
  classical
  refine ⟨fun i => if i = i₀ then univ else ∅, fun i => ?_, fun y => ⟨i₀, by simp⟩,
    fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  · by_cases hi : i = i₀
    · subst hi
      rw [h, empty_inter]
      exact inI_empty f
    · simp only [hi, if_false, preimage_empty, inter_empty]
      exact inI_empty f

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A2b.** A one-member family is null iff its member is in `I`. -/
theorem isNullFam_unique_iff {τ : Type*} [Unique τ] {f : X → Y} {G : τ → Set X} :
    IsNullFam f G ↔ InI f (G default) := by
  constructor
  · rintro ⟨B, -, hcov, hI⟩
    have hB : B default = univ := eq_univ_of_forall fun y => by
      obtain ⟨i, hi⟩ := hcov y
      rwa [Unique.eq_default i] at hi
    have h := hI default
    rwa [hB, preimage_univ, inter_univ] at h
  · intro h
    refine ⟨fun _ => univ, fun _ => MeasurableSet.univ, fun y => ⟨default, mem_univ y⟩,
      fun i => ?_⟩
    rw [Unique.eq_default i, preimage_univ, inter_univ]
    exact h

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A3.** If `G ∘ p` is null for some `p` from a countable type, then `G` is null. -/
theorem IsNullFam.of_comp {σ τ : Type*} [Countable σ] {f : X → Y}
    {G : τ → Set X} (p : σ → τ) (h : IsNullFam f (G ∘ p)) : IsNullFam f G := by
  obtain ⟨B, hBm, hcov, hI⟩ := h
  refine ⟨fun s => ⋃ (t : σ) (_ : p t = s), B t,
    fun s => MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => hBm t,
    fun y => ?_, fun s => ?_⟩
  · obtain ⟨t, ht⟩ := hcov y
    exact ⟨p t, mem_iUnion₂.2 ⟨t, rfl, ht⟩⟩
  · refine InI.mono (InI.iUnion hI) ?_
    rintro x ⟨hx, hx'⟩
    simp only [mem_preimage, mem_iUnion] at hx'
    obtain ⟨t, rfl, ht⟩ := hx'
    exact mem_iUnion.2 ⟨t, hx, ht⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A4. Shinko's Lemma 1** (duplicate-member form). -/
theorem IsNullFam.of_split {τ : Type*} [Countable τ] [DecidableEq τ] {f : X → Y}
    (hf : Measurable f) {G : τ → Set X} {j k : τ} (hjk : j ≠ k) (hGjk : G j = G k)
    (hU : MeasurableSet (G j)) {ι : Type*} [Countable ι] {V W : ι → Set X}
    (hV : ∀ n, MeasurableSet (V n)) (hW : ∀ n, MeasurableSet (W n))
    (hcov : ∀ x ∈ G j, ∀ x' ∈ G j, x ≠ x' → ∃ n, x ∈ V n ∧ x' ∈ W n)
    (h : ∀ n, IsNullFam f (update (update G j (V n)) k (W n))) : IsNullFam f G := by
  choose B hBm hBcov hBI using h
  have hj : ∀ n, update (update G j (V n)) k (W n) j = V n := fun n => by
    rw [update_of_ne hjk, update_self]
  have hk : ∀ n, update (update G j (V n)) k (W n) k = W n := fun n => update_self _ _ _
  have ho : ∀ n i, i ≠ j → i ≠ k → update (update G j (V n)) k (W n) i = G i :=
    fun n i hij hik => by rw [update_of_ne hik, update_of_ne hij]
  -- the part of `Y` claimed by the other members
  set O : Set Y := ⋃ (i : τ) (_ : i ≠ j ∧ i ≠ k), ⋃ n, B n i with hO
  have hOm : MeasurableSet O :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun n => hBm n i
  -- the removed part of `G j`
  set R : Set X := (⋃ n, V n ∩ f ⁻¹' B n j) ∪ ⋃ n, W n ∩ f ⁻¹' B n k with hR
  have hRm : MeasurableSet R :=
    (MeasurableSet.iUnion fun n => (hV n).inter (hf (hBm n j))).union
      (MeasurableSet.iUnion fun n => (hW n).inter (hf (hBm n k)))
  have hRI : InI f R := by
    refine InI.union (InI.iUnion fun n => ?_) (InI.iUnion fun n => ?_)
    · have := hBI n j
      rwa [hj] at this
    · have := hBI n k
      rwa [hk] at this
  have hZ : IsBorelSection f ((G j ∩ f ⁻¹' Oᶜ) \ R) := by
    refine ⟨(hU.inter (hf hOm.compl)).diff hRm, ?_⟩
    rintro x ⟨⟨hxU, hxO⟩, hxR⟩ x' ⟨⟨hx'U, -⟩, hx'R⟩ hxx'
    by_contra hne
    obtain ⟨n, hxV, hx'W⟩ := hcov x hxU x' hx'U hne
    obtain ⟨i, hi⟩ := hBcov n (f x)
    by_cases hij : i = j
    · subst hij
      exact hxR (Or.inl (mem_iUnion.2 ⟨n, hxV, hi⟩))
    by_cases hik : i = k
    · subst hik
      refine hx'R (Or.inr (mem_iUnion.2 ⟨n, hx'W, ?_⟩))
      show f x' ∈ B n i
      rw [← hxx']
      exact hi
    · exact hxO (mem_iUnion₂.2 ⟨i, ⟨hij, hik⟩, mem_iUnion.2 ⟨n, hi⟩⟩)
  refine ⟨fun i => if i = j then Oᶜ else if i = k then ∅ else ⋃ n, B n i, fun i => ?_,
    fun y => ?_, fun i => ?_⟩
  · dsimp only
    split_ifs
    · exact hOm.compl
    · exact MeasurableSet.empty
    · exact MeasurableSet.iUnion fun n => hBm n i
  · by_cases hy : y ∈ O
    · obtain ⟨i, ⟨hij, hik⟩, hyi⟩ := mem_iUnion₂.1 hy
      exact ⟨i, by simp only [hij, hik, if_false]; exact hyi⟩
    · exact ⟨j, by simp only [if_true]; exact hy⟩
  · by_cases hij : i = j
    · subst hij
      simp only [if_true]
      refine InI.mono (InI.union (inI_of_isBorelSection hZ) hRI) ?_
      intro x hx
      by_cases hxR : x ∈ R
      · exact Or.inr hxR
      · exact Or.inl ⟨hx, hxR⟩
    by_cases hik : i = k
    · subst hik
      simp only [hij, if_false, if_true, preimage_empty, inter_empty]
      exact inI_empty f
    · simp only [hij, hik, if_false]
      refine InI.mono (InI.iUnion fun n => hBI n i) ?_
      rintro x ⟨hx, hx'⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx'
      refine mem_iUnion.2 ⟨n, ?_, hn⟩
      rw [ho n i hij hik]
      exact hx

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A5. Shinko's Lemma 2.** Refine by a countable Borel cover `(A m)` of `Y`. -/
theorem IsNullFam.of_cover {τ : Type*} {f : X → Y} {G : τ → Set X} {ι : Type*} [Countable ι]
    {A : ι → Set Y} (hA : ∀ m, MeasurableSet (A m)) (hAcov : ⋃ m, A m = univ)
    (h : ∀ m, IsNullFam f fun i => G i ∩ f ⁻¹' A m) : IsNullFam f G := by
  choose B hBm hBcov hBI using h
  refine ⟨fun i => ⋃ m, A m ∩ B m i,
    fun i => MeasurableSet.iUnion fun m => (hA m).inter (hBm m i), fun y => ?_, fun i => ?_⟩
  · have hy : y ∈ ⋃ m, A m := hAcov.symm ▸ mem_univ y
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    obtain ⟨i, hi⟩ := hBcov m y
    exact ⟨i, mem_iUnion.2 ⟨m, hm, hi⟩⟩
  · refine InI.mono (InI.iUnion fun m => hBI m i) ?_
    rintro x ⟨hx, hx'⟩
    obtain ⟨m, hm, hm'⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨m, ⟨hx, hm⟩, hm'⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-! ### A6–A7. Shinko's two observations -/
/-- **A6. Observation 1.** The off-diagonal of a closed `U` is covered by countably many
products `V n × W n` of disjoint closed subsets of `U` of diameter `≤ ε`. -/
theorem exists_split_cover [SeparableSpace X] {U : Set X} (hU : IsClosed U) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ V W : ℕ → Set X, (∀ n, IsClosed (V n)) ∧ (∀ n, IsClosed (W n)) ∧ (∀ n, V n ⊆ U) ∧
      (∀ n, W n ⊆ U) ∧ (∀ n, Disjoint (V n) (W n)) ∧
      (∀ n, Bornology.IsBounded (V n) ∧ diam (V n) ≤ ε) ∧
      (∀ n, Bornology.IsBounded (W n) ∧ diam (W n) ≤ ε) ∧
      ∀ x ∈ U, ∀ x' ∈ U, x ≠ x' → ∃ n, x ∈ V n ∧ x' ∈ W n := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ => ∅, fun _ => ∅, fun _ => isClosed_empty, fun _ => isClosed_empty,
      fun _ => empty_subset _, fun _ => empty_subset _, fun _ => disjoint_empty _,
      fun _ => ⟨Bornology.isBounded_empty, by simp [hε.le]⟩,
      fun _ => ⟨Bornology.isBounded_empty, by simp [hε.le]⟩, fun x => ?_⟩
    exact (IsEmpty.false x).elim
  obtain ⟨d, hd⟩ := exists_dense_seq X
  -- radii
  set ρ : ℕ → ℝ := fun r => ε / (2 * ((r : ℝ) + 1)) with hρ
  have hρpos : ∀ r, 0 < ρ r := fun r => by positivity
  have hρle : ∀ r, 2 * ρ r ≤ ε := fun r => by
    have h1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [r.cast_nonneg (α := ℝ)]
    simp only [hρ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  -- the cover indexed by `ℕ × ℕ × ℕ`
  let V' : ℕ × ℕ × ℕ → Set X := fun i =>
    if 2 * ρ i.2.2 < dist (d i.1) (d i.2.1) then U ∩ closedBall (d i.1) (ρ i.2.2) else ∅
  let W' : ℕ × ℕ × ℕ → Set X := fun i =>
    if 2 * ρ i.2.2 < dist (d i.1) (d i.2.1) then U ∩ closedBall (d i.2.1) (ρ i.2.2) else ∅
  have hsmall : ∀ (c : X) (r : ℕ), Bornology.IsBounded (U ∩ closedBall c (ρ r)) ∧
      diam (U ∩ closedBall c (ρ r)) ≤ ε := fun c r =>
    ⟨isBounded_closedBall.subset inter_subset_right,
      ((diam_mono inter_subset_right isBounded_closedBall).trans
        (diam_closedBall (hρpos r).le)).trans (hρle r)⟩
  have hemp : Bornology.IsBounded (∅ : Set X) ∧ diam (∅ : Set X) ≤ ε :=
    ⟨Bornology.isBounded_empty, by simp [hε.le]⟩
  let e := Denumerable.eqv (ℕ × ℕ × ℕ)
  refine ⟨fun n => V' (e.symm n), fun n => W' (e.symm n), fun n => ?_, fun n => ?_,
    fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, ?_⟩
  · simp only [V']; split_ifs
    · exact hU.inter isClosed_closedBall
    · exact isClosed_empty
  · simp only [W']; split_ifs
    · exact hU.inter isClosed_closedBall
    · exact isClosed_empty
  · simp only [V']; split_ifs
    · exact inter_subset_left
    · exact empty_subset _
  · simp only [W']; split_ifs
    · exact inter_subset_left
    · exact empty_subset _
  · simp only [V', W']; split_ifs with h
    · refine (closedBall_disjoint_closedBall ?_).mono inter_subset_right inter_subset_right
      linarith
    · exact disjoint_empty _
  · simp only [V']; split_ifs
    · exact hsmall _ _
    · exact hemp
  · simp only [W']; split_ifs
    · exact hsmall _ _
    · exact hemp
  · intro x hx x' hx' hxx'
    have hδ : 0 < dist x x' := dist_pos.2 hxx'
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (show 0 < dist x x' / (2 * ε) by positivity)
    have hρr : 4 * ρ r < dist x x' := by
      have : ρ r = ε / 2 * (1 / ((r : ℝ) + 1)) := by
        simp only [hρ]; field_simp
      rw [this]
      have h2 : ε / 2 * (1 / ((r : ℝ) + 1)) < ε / 2 * (dist x x' / (2 * ε)) :=
        mul_lt_mul_of_pos_left hr (by positivity)
      have h3 : ε / 2 * (dist x x' / (2 * ε)) = dist x x' / 4 := by
        field_simp; ring
      linarith
    obtain ⟨p, hp⟩ := hd.exists_dist_lt x (hρpos r)
    obtain ⟨q, hq⟩ := hd.exists_dist_lt x' (hρpos r)
    have hpq : 2 * ρ r < dist (d p) (d q) := by
      have := dist_triangle4 x (d p) (d q) x'
      rw [dist_comm (d q) x'] at this
      linarith
    refine ⟨e (p, q, r), ?_, ?_⟩
    · simp only [Equiv.symm_apply_apply, V', hpq, if_true]
      exact ⟨hx, mem_closedBall.2 hp.le⟩
    · simp only [Equiv.symm_apply_apply, W', hpq, if_true]
      exact ⟨hx', mem_closedBall.2 hq.le⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A7. Observation 2.** `Y` is a countable union of closed sets of diameter `≤ ε`. -/
theorem exists_small_closed_cover [SeparableSpace Y] {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ → Set Y, (∀ m, IsClosed (A m)) ∧
      (∀ m, Bornology.IsBounded (A m) ∧ diam (A m) ≤ ε) ∧ ⋃ m, A m = univ := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun _ => ∅, fun _ => isClosed_empty,
      fun _ => ⟨Bornology.isBounded_empty, by simp [hε.le]⟩,
      eq_univ_of_forall fun y => (IsEmpty.false y).elim⟩
  · obtain ⟨d, hd⟩ := exists_dense_seq Y
    refine ⟨fun m => closedBall (d m) (ε / 2), fun m => isClosed_closedBall,
      fun m => ⟨isBounded_closedBall, (diam_closedBall (by positivity)).trans (by linarith)⟩,
      eq_univ_of_forall fun y => ?_⟩
    obtain ⟨m, hm⟩ := hd.exists_dist_lt y (half_pos hε)
    exact mem_iUnion.2 ⟨m, mem_closedBall.2 hm.le⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-! ### A8. One level of the Cantor scheme -/
/-- `Fin.snoc s b` determines `s`. -/
theorem snoc_ne_snoc_of_ne {n : ℕ} {s s' : Fin n → Bool} (h : s ≠ s') (b b' : Bool) :
    (Fin.snoc s b : Fin (n + 1) → Bool) ≠ Fin.snoc s' b' := by
  intro hss
  apply h
  have := congrArg Fin.init hss
  rwa [Fin.init_snoc, Fin.init_snoc] at this

/-- The two children of a node are distinct. -/
theorem snoc_false_ne_snoc_true {n : ℕ} (s : Fin n → Bool) :
    (Fin.snoc s false : Fin (n + 1) → Bool) ≠ Fin.snoc s true := by
  intro hss
  have := congrFun hss (Fin.last n)
  simp only [Fin.snoc_last] at this
  exact Bool.false_ne_true this

/-- The splitting half of **A8**, by induction over the finite set `S` of parents already
split: the parents in `S` have been split into two disjoint small closed children by Shinko's
Lemma 1 (A4 + A6), the others still have both children equal to the parent. -/
theorem exists_split_level [SeparableSpace X] {f : X → Y} (hf : Continuous f) {n : ℕ}
    {F : (Fin n → Bool) → Set X} (hFc : ∀ s, IsClosed (F s)) (hF : ¬ IsNullFam f F)
    {ε : ℝ} (hε : 0 < ε) (S : Finset (Fin n → Bool)) :
    ∃ G : (Fin (n + 1) → Bool) → Set X, (∀ t, IsClosed (G t)) ∧ ¬ IsNullFam f G ∧
      (∀ t, G t ⊆ F (Fin.init t)) ∧
      (∀ s ∈ S, Disjoint (G (Fin.snoc s false)) (G (Fin.snoc s true))) ∧
      (∀ s ∈ S, ∀ b, Bornology.IsBounded (G (Fin.snoc s b)) ∧ diam (G (Fin.snoc s b)) ≤ ε) ∧
      (∀ s ∉ S, ∀ b, G (Fin.snoc s b) = F s) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨F ∘ Fin.init, fun t => hFc _, fun h => hF (IsNullFam.of_comp (Fin.init : (Fin (n + 1) → Bool) → Fin n → Bool) h),
      fun t => subset_rfl, fun s hs => absurd hs (Finset.notMem_empty s),
      fun s hs => absurd hs (Finset.notMem_empty s), fun s _ b => ?_⟩
    simp only [comp_apply, Fin.init_snoc]
  | @insert s S hs ih =>
    obtain ⟨G, hGc, hGn, hGsub, hGdisj, hGsmall, hGeq⟩ := ih
    set j : Fin (n + 1) → Bool := Fin.snoc s false with hj
    set k : Fin (n + 1) → Bool := Fin.snoc s true with hk
    have hjk : j ≠ k := snoc_false_ne_snoc_true s
    have hGj : G j = F s := hGeq s hs false
    have hGk : G k = F s := hGeq s hs true
    obtain ⟨V, W, hVc, hWc, hVU, hWU, hVW, hVs, hWs, hcov⟩ := exists_split_cover (hFc s) hε
    have : ∃ m, ¬ IsNullFam f (update (update G j (V m)) k (W m)) := by
      by_contra hcon
      push Not at hcon
      refine hGn (IsNullFam.of_split hf.measurable hjk (hGj.trans hGk.symm)
        (hGj ▸ (hFc s).measurableSet) (fun m => (hVc m).measurableSet)
        (fun m => (hWc m).measurableSet) ?_ hcon)
      rw [hGj]
      exact hcov
    obtain ⟨m, hm⟩ := this
    have hj' : update (update G j (V m)) k (W m) j = V m := by
      rw [update_of_ne hjk, update_self]
    have hk' : update (update G j (V m)) k (W m) k = W m := update_self _ _ _
    have ho : ∀ t, t ≠ j → t ≠ k → update (update G j (V m)) k (W m) t = G t :=
      fun t htj htk => by rw [update_of_ne htk, update_of_ne htj]
    have hos : ∀ s', s' ≠ s → ∀ b,
        update (update G j (V m)) k (W m) (Fin.snoc s' b) = G (Fin.snoc s' b) :=
      fun s' hs' b => ho _ (snoc_ne_snoc_of_ne hs' b false) (snoc_ne_snoc_of_ne hs' b true)
    refine ⟨update (update G j (V m)) k (W m), fun t => ?_, hm, fun t => ?_, fun s' hs' => ?_,
      fun s' hs' b => ?_, fun s' hs' b => ?_⟩
    · by_cases htk : t = k
      · rw [htk, hk']; exact hWc m
      by_cases htj : t = j
      · rw [htj, hj']; exact hVc m
      rw [ho t htj htk]; exact hGc t
    · by_cases htk : t = k
      · rw [htk, hk', hk, Fin.init_snoc]; exact hWU m
      by_cases htj : t = j
      · rw [htj, hj', hj, Fin.init_snoc]; exact hVU m
      rw [ho t htj htk]; exact hGsub t
    · by_cases hss : s' = s
      · subst hss
        rw [← hj, ← hk, hj', hk']
        exact hVW m
      · rw [hos s' hss, hos s' hss]
        exact hGdisj s' (Finset.mem_of_mem_insert_of_ne hs' hss)
    · by_cases hss : s' = s
      · subst hss
        cases b
        · rw [← hj, hj']; exact hVs m
        · rw [← hk, hk']; exact hWs m
      · rw [hos s' hss]
        exact hGsmall s' (Finset.mem_of_mem_insert_of_ne hs' hss) b
    · have hss : s' ≠ s := fun h => hs' (h ▸ Finset.mem_insert_self s S)
      rw [hos s' hss]
      exact hGeq s' (fun h => hs' (Finset.mem_insert_of_mem h)) b

/-- **A8. One level of the Cantor scheme.** -/
theorem exists_next_level [SeparableSpace X] [SeparableSpace Y] {f : X → Y}
    (hf : Continuous f) {n : ℕ} {F : (Fin n → Bool) → Set X} (hFc : ∀ s, IsClosed (F s))
    (hF : ¬ IsNullFam f F) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : (Fin (n + 1) → Bool) → Set X, (∀ t, IsClosed (G t)) ∧ ¬ IsNullFam f G ∧
      (∀ t, G t ⊆ F (Fin.init t)) ∧
      (∀ s : Fin n → Bool, Disjoint (G (Fin.snoc s false)) (G (Fin.snoc s true))) ∧
      (∀ t, Bornology.IsBounded (G t) ∧ diam (G t) ≤ ε) ∧
      ∃ A : Set Y, Bornology.IsBounded A ∧ diam A ≤ ε ∧ ∀ t, G t ⊆ f ⁻¹' A := by
  obtain ⟨G, hGc, hGn, hGsub, hGdisj, hGsmall, -⟩ :=
    exists_split_level hf hFc hF hε Finset.univ
  obtain ⟨A, hAc, hAs, hAcov⟩ := exists_small_closed_cover (Y := Y) hε
  have : ∃ m, ¬ IsNullFam f fun t => G t ∩ f ⁻¹' A m := by
    by_contra hcon
    push Not at hcon
    exact hGn (IsNullFam.of_cover (fun m => (hAc m).measurableSet) hAcov hcon)
  obtain ⟨m, hm⟩ := this
  refine ⟨fun t => G t ∩ f ⁻¹' A m, fun t => (hGc t).inter ((hAc m).preimage hf), hm,
    fun t => inter_subset_left.trans (hGsub t),
    fun s => (hGdisj s (Finset.mem_univ s)).mono inter_subset_left inter_subset_left,
    fun t => ?_, A m, (hAs m).1, (hAs m).2, fun t => inter_subset_right⟩
  have := hGsmall (Fin.init t) (Finset.mem_univ _) (t (Fin.last n))
  rw [Fin.snoc_init_self] at this
  exact ⟨this.1.subset inter_subset_left, (diam_mono inter_subset_left this.1).trans this.2⟩

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-! ### A9–A11. The Cantor scheme and the theorem -/
/-- **A9. The Cantor scheme.** -/
theorem exists_cantorScheme [SeparableSpace X] [SeparableSpace Y] {f : X → Y}
    (hf : Continuous f) (h : ¬ InI f univ) :
    ∃ F : (n : ℕ) → (Fin n → Bool) → Set X,
      (∀ n s, IsClosed (F n s)) ∧ (∀ n s, (F n s).Nonempty) ∧
      (∀ n (t : Fin (n + 1) → Bool), F (n + 1) t ⊆ F n (Fin.init t)) ∧
      (∀ n s s', s ≠ s' → Disjoint (F n s) (F n s')) ∧
      (∀ (n : ℕ) s, Bornology.IsBounded (F (n + 1) s) ∧
        diam (F (n + 1) s) ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, ∃ A : Set Y, Bornology.IsBounded A ∧ diam A ≤ 1 / ((n : ℝ) + 1) ∧
        ∀ s, F (n + 1) s ⊆ f ⁻¹' A) := by
  have step : ∀ n (F : {F : (Fin n → Bool) → Set X // (∀ s, IsClosed (F s)) ∧
      ¬ IsNullFam f F}),
      ∃ G : {G : (Fin (n + 1) → Bool) → Set X // (∀ t, IsClosed (G t)) ∧ ¬ IsNullFam f G},
        (∀ t, G.1 t ⊆ F.1 (Fin.init t)) ∧
        (∀ s : Fin n → Bool, Disjoint (G.1 (Fin.snoc s false)) (G.1 (Fin.snoc s true))) ∧
        (∀ t, Bornology.IsBounded (G.1 t) ∧ diam (G.1 t) ≤ 1 / ((n : ℝ) + 1)) ∧
        ∃ A : Set Y, Bornology.IsBounded A ∧ diam A ≤ 1 / ((n : ℝ) + 1) ∧
          ∀ t, G.1 t ⊆ f ⁻¹' A := by
    intro n F
    obtain ⟨G, hGc, hGn, h1, h2, h3, h4⟩ :=
      exists_next_level hf F.2.1 F.2.2 (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨G, hGc, hGn⟩, h1, h2, h3, h4⟩
  choose next hnext using step
  have h0 : ¬ IsNullFam f (fun _ : Fin 0 → Bool => (univ : Set X)) := fun hn =>
    h (isNullFam_unique_iff.1 hn)
  let L : (n : ℕ) → {F : (Fin n → Bool) → Set X // (∀ s, IsClosed (F s)) ∧
      ¬ IsNullFam f F} := fun n =>
    Nat.rec (motive := fun n => {F : (Fin n → Bool) → Set X // (∀ s, IsClosed (F s)) ∧
      ¬ IsNullFam f F}) ⟨fun _ => univ, fun _ => isClosed_univ, h0⟩ (fun n F => next n F) n
  have hL : ∀ n, L (n + 1) = next n (L n) := fun n => rfl
  have hdisj : ∀ n (s s' : Fin n → Bool), s ≠ s' → Disjoint ((L n).1 s) ((L n).1 s') := by
    intro n
    induction n with
    | zero => intro s s' hss; exact absurd (Subsingleton.elim s s') hss
    | succ n ih =>
      intro t t' htt
      by_cases hinit : Fin.init t = Fin.init t'
      · obtain ⟨s, a, rfl⟩ : ∃ s a, t = Fin.snoc s a := ⟨_, _, (Fin.snoc_init_self t).symm⟩
        obtain ⟨s', a', rfl⟩ : ∃ s a, t' = Fin.snoc s a :=
          ⟨_, _, (Fin.snoc_init_self t').symm⟩
        rw [Fin.init_snoc, Fin.init_snoc] at hinit
        subst hinit
        rw [hL]
        have key := (hnext n (L n)).2.1 s
        cases a <;> cases a'
        · exact absurd rfl htt
        · exact key
        · exact key.symm
        · exact absurd rfl htt
      · rw [hL]
        exact (ih _ _ hinit).mono ((hnext n (L n)).1 t) ((hnext n (L n)).1 t')
  refine ⟨fun n => (L n).1, fun n s => (L n).2.1 s, fun n s => ?_, fun n t => ?_, hdisj,
    fun n s => ?_, fun n => ?_⟩
  · by_contra hne
    exact (L n).2.2 (isNullFam_of_eq_empty (not_nonempty_iff_eq_empty.1 hne))
  · exact (hnext n (L n)).1 t
  · exact (hnext n (L n)).2.2.1 s
  · exact (hnext n (L n)).2.2.2

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A10. A fibre contains a copy of Cantor space.** -/
theorem exists_injective_cantor_in_fiber [CompleteSpace X] [SeparableSpace X]
    [SeparableSpace Y] {f : X → Y} (hf : Continuous f) (h : ¬ InI f univ) :
    ∃ y : Y, ∃ c : (ℕ → Bool) → X, Injective c ∧ ∀ b, f (c b) = y := by
  obtain ⟨F, hFc, hFne, hFsub, hFdisj, hFdiam, hFimg⟩ := exists_cantorScheme hf h
  -- the prefixes of a branch
  let pre : (ℕ → Bool) → (n : ℕ) → Fin n → Bool := fun b n i => b i
  have hnest : ∀ b n, F (n + 1) (pre b (n + 1)) ⊆ F n (pre b n) := fun b n =>
    hFsub n (pre b (n + 1))
  have hanti : ∀ b, Antitone fun n => F (n + 1) (pre b (n + 1)) := fun b =>
    antitone_nat_of_succ_le fun n => hnest b (n + 1)
  have hne : ∀ b, (⋂ n, F (n + 1) (pre b (n + 1))).Nonempty := fun b =>
    Metric.nonempty_iInter_of_nonempty_biInter (fun n => hFc _ _) (fun n => (hFdiam n _).1)
      (fun N => (hFne _ _).mono (subset_iInter₂ fun n hn => hanti b hn))
      (squeeze_zero (fun n => diam_nonneg) (fun n => (hFdiam n _).2)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  choose c hc using hne
  have hcmem : ∀ b n, c b ∈ F (n + 1) (pre b (n + 1)) := fun b n => mem_iInter.1 (hc b) n
  refine ⟨f (c fun _ => false), c, fun b b' hbb => ?_, fun b => ?_⟩
  · by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hpre : pre b (i + 1) ≠ pre b' (i + 1) := fun hp => hi (congrFun hp (Fin.last i))
    have h1 := hcmem b i
    have h2 := hcmem b' i
    rw [← hbb] at h2
    exact disjoint_left.1 (hFdisj (i + 1) _ _ hpre) h1 h2
  · apply dist_le_zero.1
    refine ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => ?_
    obtain ⟨A, hAb, hAd, hAsub⟩ := hFimg n
    exact (dist_le_diam_of_mem hAb (hAsub _ (hcmem b n)) (hAsub _ (hcmem _ n))).trans hAd

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- `ℕ → Bool` is uncountable (Cantor's diagonal argument). -/
theorem not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨m, hm⟩ := hg fun i => !(g i i)
  have := congrFun hm m
  cases hgm : g m m <;> simp [hgm] at this

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace CFWPlan.Route.PartA
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- **A11. Shinko's Lusin–Novikov theorem, metric form.** -/
theorem inI_univ_of_countable_fibers [CompleteSpace X] [SeparableSpace X] [SeparableSpace Y]
    {f : X → Y} (hf : Continuous f) (hfib : ∀ y, (f ⁻¹' {y}).Countable) : InI f univ := by
  by_contra h
  obtain ⟨y, c, hc, hcy⟩ := exists_injective_cantor_in_fiber hf h
  have := (hfib y).to_subtype
  apply not_countable_nat_bool
  exact Injective.countable (f := fun b => (⟨c b, hcy b⟩ : f ⁻¹' {y}))
    fun b b' hbb => hc (congrArg Subtype.val hbb)

end CFWPlan.Route.PartA
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
alias inI_univ_of_countable_fibers := CFWPlan.Route.PartA.inI_univ_of_countable_fibers

end CFWPlan.Route
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route.PartB
/-!
# Lusin–Novikov for standard Borel spaces

The extension from the metric theorem follows the structure of Mathlib's proof
of `MeasurableSet.image_of_measurable_injOn`.
-/
/-- §A11 for Polish spaces with their Borel σ-algebras: endow both spaces with complete metrics
(`upgradeIsCompletelyMetrizable`, whose topology is the given one by `replaceTopology`) and
apply the metric form. -/
theorem exists_injOn_cover_of_continuous {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : Continuous f)
    (hfib : ∀ y, (f ⁻¹' {y}).Countable) :
    ∃ S : ℕ → Set X, (∀ n, MeasurableSet (S n)) ∧ (∀ n, InjOn f (S n)) ∧ ⋃ n, S n = univ := by
  let := upgradeIsCompletelyMetrizable X
  let := upgradeIsCompletelyMetrizable Y
  obtain ⟨S, hS, hcov⟩ := CFWPlan.Route.inI_univ_of_countable_fibers (X := X) (Y := Y) hf hfib
  exact ⟨S, fun n => (hS n).1, fun n => (hS n).2, univ_subset_iff.1 hcov⟩

end CFWPlan.Route.PartB
end

section
open MeasureTheory Set Function Metric Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CFWPlan.Route.PartB
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]
/-- **B1 = (LN-1).** -/
theorem exists_injOn_cover_of_countable_fibers {f : X → Y} (hf : Measurable f)
    (hfib : ∀ y, (f ⁻¹' {y}).Countable) :
    ∃ S : ℕ → Set X, (∀ n, MeasurableSet (S n)) ∧ (∀ n, InjOn f (S n)) ∧ ⋃ n, S n = univ := by
  obtain ⟨tX, hbX, hpX⟩ := ‹StandardBorelSpace X›.polish
  obtain ⟨tY, hbY, hpY⟩ := ‹StandardBorelSpace Y›.polish
  obtain ⟨t', ht'X, hf', hp'⟩ := hf.exists_continuous
  have hb' : @BorelSpace X t' _ :=
    ⟨by rw [hbX.measurable_eq, borel_eq_borel_of_le hp' hpX ht'X]⟩
  exact @exists_injOn_cover_of_continuous X Y t' hp' _ hb' tY hpY _ hbY f hf' hfib

end CFWPlan.Route.PartB
end
end

/- From BorelGraphMission.CountableProjection. -/

section
set_option autoImplicit false

namespace BorelGraphMission

open Set Function

universe u v

/-- The projection of a Borel set with countable vertical sections is Borel. -/
theorem lusinNovikov_projection {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Set (X × Y)) (hP : MeasurableSet P)
    (hSections : ∀ x : X, ({y : Y | (x, y) ∈ P} : Set Y).Countable) :
    MeasurableSet (Prod.fst '' P) := by
  letI : StandardBorelSpace P := hP.standardBorel
  let g : P → X := fun z => z.val.1
  have hg : Measurable g := measurable_fst.comp measurable_subtype_coe
  have hfib : ∀ x : X, (g ⁻¹' {x}).Countable := by
    intro x
    refine MapsTo.countable_of_injOn (f := fun z : P => z.val.2) (t := {y | (x, y) ∈ P})
      ?_ ?_ (hSections x)
    · intro z hz
      have hfirst : z.val.1 = x := hz
      change (x, z.val.2) ∈ P
      rw [← hfirst]
      exact z.property
    · intro z hz w hw heq
      have hz' : z.val.1 = x := hz
      have hw' : w.val.1 = x := hw
      exact Subtype.ext (Prod.ext (hz'.trans hw'.symm) heq)
  obtain ⟨A, hAm, hAi, hAu⟩ :=
    CFWPlan.Route.PartB.exists_injOn_cover_of_countable_fibers hg hfib
  have hcover : Prod.fst '' P = ⋃ n, g '' A n := by
    rw [← Set.image_iUnion, hAu, Set.image_univ]
    ext x
    exact ⟨fun ⟨z, hz, heq⟩ => ⟨⟨z,hz⟩,heq⟩,
      fun ⟨z,heq⟩ => ⟨z.val,z.property,heq⟩⟩
  rw [hcover]
  exact MeasurableSet.iUnion fun n => (hAm n).image_of_measurable_injOn hg (hAi n)

theorem measurableSet_exists_rel {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (R : X → Y → Prop) (hR : MeasurableSet {p : X × Y | R p.1 p.2})
    (hSection : ∀ x, {y | R x y}.Countable) :
    MeasurableSet {x : X | ∃ y : Y, R x y} := by
  have h := lusinNovikov_projection {p : X × Y | R p.1 p.2} hR hSection
  convert h using 1
  ext x
  exact ⟨fun ⟨y,hy⟩ => ⟨(x,y),hy,rfl⟩, fun ⟨⟨x',y⟩,hy,heq⟩ => ⟨y,heq ▸ hy⟩⟩

end BorelGraphMission
end

/- From BorelGraphMission.DegreeColoring. -/

section
set_option autoImplicit false

namespace BorelGraphMission

open Set Function

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private theorem measurableAdj (D : Digraph X) (hD : D.IsBorel) :
    MeasurableSet {z : X × X | D.Adj z.1 z.2} :=
  hD.union (measurable_swap hD)

private theorem independentPartition (D : Digraph X) (hD : D.IsBorel)
    (hFinite : ∀ x : X, {y | D.Adj x y}.Finite) :
    ∃ A : ℕ → Set X, (∀ i, MeasurableSet (A i)) ∧
      (∀ i, D.IsIndependent (A i)) ∧
      (∀ x : X, ∃ i, x ∈ A i) ∧ Pairwise (Disjoint on A) := by
  classical
  obtain ⟨U, hUm, hSep⟩ :=
    exists_seq_separating X MeasurableSet.univ (univ : Set X)
  let signature (n : ℕ) (x : X) (i : Fin n) : Bool := decide (x ∈ U i)
  have hSig (n : ℕ) (s : Fin n → Bool) :
      MeasurableSet {x | signature n x = s} := by
    have hset : {x | signature n x = s} =
        ⋂ i : Fin n, {x | signature n x i = s i} := by
      ext x
      simp [funext_iff]
    rw [hset]
    refine MeasurableSet.iInter fun i => ?_
    cases hs : s i
    · convert (hUm i).compl using 1
      ext x
      by_cases hx : x ∈ U i <;> simp [signature, hs, hx]
    · simpa [signature, hs] using hUm i
  let classes (a : Σ n : ℕ, Fin n → Bool) : Set X :=
    {x | signature a.1 x = a.2 ∧ ∀ y, D.Adj x y → signature a.1 y ≠ a.2}
  have hClass (a : Σ n : ℕ, Fin n → Bool) : MeasurableSet (classes a) := by
    have hProjection := measurableSet_exists_rel
      (fun x y => D.Adj x y ∧ signature a.1 y = a.2)
      ((measurableAdj D hD).inter (measurable_snd (hSig a.1 a.2)))
      (fun x => (hFinite x).countable.mono fun _ hy => hy.1)
    convert (hSig a.1 a.2).inter hProjection.compl using 1
    ext x
    simp [classes]
  have hCover (x : X) : ∃ a, x ∈ classes a := by
    have hDiff (y : {y | D.Adj x y}) :
        ∃ i : ℕ, (x ∈ U i) ≠ (y.val ∈ U i) := by
      by_contra! hn
      have hxy := hSep x (mem_univ _) y.val (mem_univ _) fun i => iff_of_eq (hn i)
      rcases y.property with h | h
      · exact D.loopless x (by simpa only [hxy] using h)
      · exact D.loopless x (by simpa only [hxy] using h)
    letI := (hFinite x).fintype
    choose index hIndex using hDiff
    let n : ℕ := Finset.univ.sup index + 1
    refine ⟨⟨n, signature n x⟩, rfl, ?_⟩
    intro y hy heq
    let z : {y | D.Adj x y} := ⟨y, hy⟩
    have hi : index z < n := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ z))
    have hs := congrFun heq ⟨index z, hi⟩
    exact hIndex z (propext (by simpa [signature, z, decide_eq_decide, iff_comm] using hs))
  have hInd (a : Σ n : ℕ, Fin n → Bool) : D.IsIndependent (classes a) := by
    intro x y hx hy hxy
    exact hx.2 y (Or.inl hxy) hy.1
  obtain ⟨codes, hCodes⟩ := exists_surjective_nat (Σ n : ℕ, Fin n → Bool)
  let C : ℕ → Set X := fun i => classes (codes i)
  let A : ℕ → Set X := disjointed C
  refine ⟨A, ?_, ?_, ?_, disjoint_disjointed C⟩
  · intro i
    rw [show A i = C i ∩ ⋂ j < i, (C j)ᶜ from disjointed_eq_inter_compl C i]
    exact (hClass _).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hClass _).compl)
  · intro i x y hx hy
    exact hInd _ (disjointed_subset C i hx) (disjointed_subset C i hy)
  · intro x
    obtain ⟨a, ha⟩ := hCover x
    obtain ⟨j, rfl⟩ := hCodes a
    have hx : x ∈ ⋃ i, C i := mem_iUnion.mpr ⟨j, ha⟩
    rw [← iUnion_disjointed] at hx
    exact mem_iUnion.mp hx

private noncomputable def chooseColor {d : ℕ} (P : Fin (d + 1) → Prop)
    (hP : ∃ a, P a) : Fin (d + 1) := by
  classical
  exact (Finset.univ.filter P).min'
    (let ⟨a, ha⟩ := hP
     ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)

private theorem chooseColor_spec {d : ℕ} (P : Fin (d + 1) → Prop)
    (hP : ∃ a, P a) (a : Fin (d + 1)) :
    chooseColor P hP = a ↔ P a ∧ ∀ b < a, ¬ P b := by
  classical
  unfold chooseColor
  have hm := Finset.min'_mem (Finset.univ.filter P)
    (let ⟨a, ha⟩ := hP
     ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩)
  constructor
  · intro he
    rw [he] at hm
    refine ⟨(Finset.mem_filter.mp hm).2, fun b hb hPb => ?_⟩
    have hle := Finset.min'_le (Finset.univ.filter P) b (Finset.mem_filter.mpr ⟨by simp, hPb⟩)
    rw [he] at hle
    exact (not_lt_of_ge hle) hb
  · rintro ⟨ha, hLower⟩
    apply le_antisymm (Finset.min'_le _ a (Finset.mem_filter.mpr ⟨by simp, ha⟩))
    exact le_of_not_gt fun h => hLower _ h (Finset.mem_filter.mp hm).2

variable {d : ℕ}

private theorem greedyStep (D : Digraph X) (hD : D.IsBorel)
    (hDegree : ∀ x : X, {y | D.Adj x y}.encard ≤ d) (S : Set X)
    (hS : MeasurableSet S) (f : X → Fin (d + 1))
    (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) :
    ∃ g : X → Fin (d + 1), (∀ a, MeasurableSet (g ⁻¹' {a})) ∧
      ∀ x y, y ∈ S → D.Adj x y → g x ≠ f y := by
  classical
  let P (x : X) (a : Fin (d + 1)) := ¬ ∃ y ∈ S, D.Adj x y ∧ f y = a
  have hFinite (x : X) := Set.finite_of_encard_le_coe (hDegree x)
  have hAvailable (x : X) : ∃ a, P x a := by
    let neighbors := (hFinite x).toFinset
    have hcard : neighbors.card ≤ d := by
      have hx := hDegree x
      rw [(hFinite x).encard_eq_coe_toFinset_card] at hx
      exact_mod_cast hx
    have hlt : (neighbors.image f).card < (Finset.univ : Finset (Fin (d + 1))).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans hcard)
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨a, ?_⟩
    rintro ⟨y, _, hy, rfl⟩
    exact ha (Finset.mem_image.mpr ⟨y, (hFinite x).mem_toFinset.mpr hy, rfl⟩)
  let g (x : X) := chooseColor (P x) (hAvailable x)
  have hP (a : Fin (d + 1)) : MeasurableSet {x | P x a} := by
    have hm := measurableSet_exists_rel (fun x y => y ∈ S ∧ D.Adj x y ∧ f y = a)
      ((measurable_snd hS).inter ((measurableAdj D hD).inter (measurable_snd (hf a))))
      (fun x => (hFinite x).countable.mono fun _ hy => hy.2.1)
    exact hm.compl
  refine ⟨g, ?_, ?_⟩
  · intro a
    convert (hP a).inter (MeasurableSet.iInter fun b : Fin (d + 1) =>
      MeasurableSet.iInter fun _ : b < a => (hP b).compl) using 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_setOf_eq, mem_iInter, mem_compl_iff]
    exact chooseColor_spec (P x) (hAvailable x) a
  · intro x y hy hAdj heq
    have hUse := ((chooseColor_spec (P x) (hAvailable x) (g x)).mp rfl).1
    exact hUse ⟨y, hy, hAdj, heq.symm⟩

/-- A Borel graph of degree bounded by d admits a Borel (d+1)-coloring. -/
theorem kst_borelColoring_of_degreeBound {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X) (hBorel : D.IsBorel) (d : ℕ)
    (hDegree : ∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ d) :
    D.HasColoring (d + 1) := by
  classical
  obtain ⟨A, hAm, hAi, hCover, hDisj⟩ :=
    independentPartition D hBorel (fun x => Set.finite_of_encard_le_coe (hDegree x))
  let prev (i : ℕ) : Set X := ⋃ j : ℕ, ⋃ (_ : j < i), A j
  have hPrev (i : ℕ) : MeasurableSet (prev i) :=
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hAm j
  let C := {f : X → Fin (d + 1) // ∀ a, MeasurableSet (f ⁻¹' {a})}
  let chooseStep (i : ℕ) (f : C) :=
    greedyStep D hBorel hDegree (prev i) (hPrev i) f.val f.property
  let update (i : ℕ) (f : C) : C := by
    let g := (chooseStep i f).choose
    refine ⟨(A i).piecewise g f.val, fun a => ?_⟩
    have he : (A i).piecewise g f.val ⁻¹' {a} =
        (A i ∩ g ⁻¹' {a}) ∪ ((A i)ᶜ ∩ f.val ⁻¹' {a}) := by
      ext x
      by_cases hx : x ∈ A i <;> simp [Set.piecewise, hx]
    rw [he]
    exact ((hAm i).inter ((chooseStep i f).choose_spec.1 a)).union
      ((hAm i).compl.inter (f.property a))
  let stages : ℕ → C := Nat.rec ⟨fun _ => 0, fun _ => measurable_const (MeasurableSet.singleton _)⟩
    update
  have hFixed (x : X) (i : ℕ) (hi : x ∈ A i) (j : ℕ) (hj : i + 1 ≤ j) :
      (stages j).val x = (stages (i + 1)).val x := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases heq : i = j
      · subst j
        rfl
      · have hx : x ∉ A j := fun hx => (Set.disjoint_left.mp (hDisj heq)) hi hx
        change (A j).piecewise (chooseStep j (stages j)).choose (stages j).val x = _
        rw [Set.piecewise_eq_of_notMem _ _ _ hx]
        exact ih (by omega)
  let index (x : X) := (hCover x).choose
  have hIndex (x : X) : x ∈ A (index x) := (hCover x).choose_spec
  have hIndexEq (x : X) (i : ℕ) : x ∈ A i ↔ index x = i := by
    constructor
    · intro hi
      by_contra hn
      exact Set.disjoint_left.mp (hDisj hn) (hIndex x) hi
    · intro hi
      exact hi ▸ hIndex x
  let f (x : X) := (stages (index x + 1)).val x
  have hValue (x : X) (i : ℕ) (hi : x ∈ A i) :
      f x = (stages (i + 1)).val x := by
    simp only [f, (hIndexEq x i).mp hi]
  refine ⟨f, ?_, ?_⟩
  · intro a
    have he : f ⁻¹' {a} = ⋃ i, A i ∩ (stages (i + 1)).val ⁻¹' {a} := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨index x, hIndex x, hx⟩
      · intro hx
        obtain ⟨i, hi, ha⟩ := mem_iUnion.mp hx
        change f x = a
        rw [hValue x i hi]
        exact ha
    rw [he]
    exact MeasurableSet.iUnion fun i => (hAm i).inter ((stages (i + 1)).property a)
  · have hLater (x y : X) (hAdj : D.Adj x y) (hlt : index y < index x) : f x ≠ f y := by
      have hy : y ∈ prev (index x) := mem_iUnion.mpr ⟨index y, mem_iUnion.mpr ⟨hlt, hIndex y⟩⟩
      have h := (chooseStep (index x) (stages (index x))).choose_spec.2 x y hy hAdj
      have hx : f x = (chooseStep (index x) (stages (index x))).choose x := by
        change (A (index x)).piecewise _ _ x = _
        exact Set.piecewise_eq_of_mem _ _ _ (hIndex x)
      rw [hx]
      exact h.trans_eq (hFixed y (index y) (hIndex y) (index x) hlt)
    intro x y hxy
    rcases lt_trichotomy (index x) (index y) with hl | he | hg
    · exact Ne.symm (hLater y x (Or.inr hxy) hl)
    · exact (hAi (index x) (hIndex x) (he.symm ▸ hIndex y) hxy).elim
    · exact hLater x y (Or.inl hxy) hg

end BorelGraphMission
end

/- From BorelGraphMission.EdgeScaleCover. -/

section
/-! Separated nets in integer orbits give bounded covers with a fixed finite palette. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set Relation
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

private def radiusGraph (r : ℕ) : Digraph X where
  Arc x y := x ≠ y ∧ A.Within r x y
  loopless _ h := h.1 rfl

private theorem radiusGraph_adj (r : ℕ) {x y : X} :
    (A.radiusGraph r).Adj x y ↔ x ≠ y ∧ A.Within r x y :=
  ⟨fun h => h.elim id (fun h => ⟨h.1.symm,A.within_symm h.2⟩), Or.inl⟩

private def netStage (A : FreeBorelIntegerAction n X) {q : ℕ} (r : ℕ) (c : X → Fin q) : ℕ → Set X
  | 0 => ∅
  | j+1 => netStage A r c j ∪ {x | (c x).val = j} \ A.vicinity r (netStage A r c j)

private theorem netStage_measurable {q : ℕ} (r : ℕ) (c : X → Fin q) (hc : Measurable c)
    (j : ℕ) : MeasurableSet (A.netStage r c j) := by
  induction j with
  | zero => exact MeasurableSet.empty
  | succ j ih =>
    exact ih.union (((measurable_of_countable Fin.val).comp hc (measurableSet_singleton j)).diff
      (A.vicinity_measurable r ih))

private theorem netStage_mono {q : ℕ} (r : ℕ) (c : X → Fin q) :
    Monotone (A.netStage r c) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

private theorem netStage_separated {q : ℕ} (r : ℕ) (c : X → Fin q)
    (hc : ∀ x y, (A.radiusGraph r).Arc x y → c x ≠ c y) (j : ℕ) :
    ∀ x ∈ A.netStage r c j, ∀ y ∈ A.netStage r c j, A.Within r x y → x = y := by
  induction j with
  | zero => simp [netStage]
  | succ j ih =>
    intro x hx y hy hnear
    rcases hx with hx | ⟨hx,hxn⟩ <;> rcases hy with hy | ⟨hy,hyn⟩
    · exact ih x hx y hy hnear
    · exact (hyn ⟨x,hx,hnear⟩).elim
    · exact (hxn ⟨y,hy,A.within_symm hnear⟩).elim
    · by_contra hne
      exact hc x y ⟨hne,hnear⟩ (Fin.ext (hx.trans hy.symm))

private theorem netStage_cover {q : ℕ} (r : ℕ) (c : X → Fin q) (x : X) :
    x ∈ A.vicinity r (A.netStage r c q) := by
  let j := (c x).val
  have hj : j + 1 ≤ q := (c x).isLt
  by_cases hx : x ∈ A.vicinity r (A.netStage r c j)
  · have hjq : j ≤ q := by omega
    exact A.vicinity_mono le_rfl (A.netStage_mono r c hjq) hx
  · have hx' : x ∈ A.netStage r c (j+1) := .inr ⟨rfl,hx⟩
    exact A.subset_vicinity _ _ (A.netStage_mono r c hj hx')

variable [StandardBorelSpace X]

private theorem radiusGraph_borel (r : ℕ) : (A.radiusGraph r).IsBorel :=
  (measurableSet_eq_fun measurable_fst measurable_snd).compl.inter (A.within_measurable r)

theorem exists_separated_net (r : ℕ) :
    ∃ S : Set X, MeasurableSet S ∧ A.vicinity r S = univ ∧
      ∀ x ∈ S, ∀ y ∈ S, A.Within r x y → x = y := by
  let d := (integerBox_finite n r).toFinset.card
  have hdeg (x : X) : ({y | (A.radiusGraph r).Adj x y} : Set X).encard ≤ d := by
    have hsub : {y | (A.radiusGraph r).Adj x y} ⊆ A.OrbitBall r x :=
      fun _ hy => ((A.radiusGraph_adj r).mp hy).2
    refine (Set.encard_le_encard hsub).trans ?_
    change ((fun a => A.act a x) '' integerBox r).encard ≤ d
    exact (Set.encard_image_le _ _).trans_eq ((integerBox_finite n r).encard_eq_coe_toFinset_card)
  obtain ⟨c,hm,hc⟩ := kst_borelColoring_of_degreeBound
    (A.radiusGraph r) (A.radiusGraph_borel r) d hdeg
  refine ⟨A.netStage r c (d+1), A.netStage_measurable r c (measurable_to_countable' hm) _, ?_,
    A.netStage_separated r c hc _⟩
  exact Set.eq_univ_of_forall (A.netStage_cover r c)

private def centerBucket (r : ℕ) (a : integerBox (n := n) (3*r)) (i : Fin n) : Fin 7 := by
  let p : ℤ := a.val i+3*(r : ℤ)
  have ha := a.property i
  have hp : p.toNat < 7*(r+1) := by dsimp [p]; omega
  exact ⟨p.toNat / (r+1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mpr hp⟩

omit [StandardBorelSpace X] in
private theorem centerBucket_within {r : ℕ}
    {a b : integerBox (n := n) (3*r)} (he : centerBucket r a = centerBucket r b)
    (x : X) : A.Within r (A.act a.val x) (A.act b.val x) := by
  refine ⟨b.val-a.val, ?_, ?_⟩
  · intro i
    have ha := a.property i
    have hb := b.property i
    let p : ℤ := a.val i + 3*(r : ℤ)
    let q : ℤ := b.val i + 3*(r : ℤ)
    have hp : 0 ≤ p := by dsimp [p]; omega
    have hq : 0 ≤ q := by dsimp [q]; omega
    have h := congrArg Fin.val (congrFun he i)
    change p.toNat / (r+1) = q.toNat / (r+1) at h
    have h₁ := Nat.mod_add_div p.toNat (r+1)
    have h₂ := Nat.mod_add_div q.toNat (r+1)
    rw [h] at h₁
    have hmod : p.toNat + q.toNat % (r+1) = q.toNat + p.toNat % (r+1) := by
      calc
        p.toNat + q.toNat % (r+1) =
            p.toNat % (r+1) + (r+1)*(q.toNat/(r+1)) + q.toNat % (r+1) :=
          congrArg (fun v => v + q.toNat % (r+1)) h₁.symm
        _ = (q.toNat % (r+1) + (r+1)*(q.toNat/(r+1))) + p.toNat % (r+1) := by ac_rfl
        _ = _ := congrArg (fun v => v + p.toNat % (r+1)) h₂
    have h₃ := Nat.mod_lt p.toNat (Nat.succ_pos r)
    have h₄ := Nat.mod_lt q.toNat (Nat.succ_pos r)
    change p.toNat % (r+1) < r+1 at h₃
    change q.toNat % (r+1) < r+1 at h₄
    have h₅ : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp
    have h₆ : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
    have hbnd : p.toNat ≤ q.toNat + r ∧ q.toNat ≤ p.toNat + r := by omega
    have hpq : p ≤ q + (r : ℤ) := by
      rw [← h₅, ← h₆]
      exact_mod_cast hbnd.1
    have hqp : q ≤ p + (r : ℤ) := by
      rw [← h₅, ← h₆]
      exact_mod_cast hbnd.2
    change (b.val i-a.val i).natAbs ≤ r
    dsimp [p,q] at hpq hqp
    omega
  · rw [← A.add_act, sub_add_cancel]

private theorem center_degree_bound {r : ℕ} {S : Set X}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, A.Within r x y → x = y) (x : S) :
    ({y | ((A.radiusGraph (3*r)).induce S).Adj x y} : Set S).encard ≤ 7^n := by
  let N := {y : S | ((A.radiusGraph (3*r)).induce S).Adj x y}
  have hwithin (y : N) : A.Within (3*r) x.val y.val.val :=
    ((A.radiusGraph_adj (3*r)).mp y.property).2
  choose a ha he using hwithin
  let color (y : N) : Fin n → Fin 7 := centerBucket r ⟨a y,ha y⟩
  have hi : Injective color := by
    intro y z h
    have hh := A.centerBucket_within h x.val
    rw [he y, he z] at hh
    exact Subtype.ext (Subtype.ext (hsep _ y.val.property _ z.val.property hh))
  have h := ENat.card_le_card_of_injective hi
  have hc : ENat.card (Fin n → Fin 7) = (7^n : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card (α := Fin n → Fin 7)]
    simp
  exact h.trans_eq hc

private theorem induced_radius_borel (r : ℕ) (S : Set X) :
    ((A.radiusGraph r).induce S).IsBorel := by
  let p (z : S × S) : X × X := (z.1.val,z.2.val)
  have hp : Measurable p := (measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)
  exact hp (A.radiusGraph_borel r)

noncomputable def gridScaleCover (r : ℕ) : A.ScaleCover r (7^n+1) := by
  have ex := A.exists_separated_net r
  let S := ex.choose
  obtain ⟨hSm,hSc,hSep⟩ := ex.choose_spec
  change MeasurableSet S at hSm
  change A.vicinity r S = univ at hSc
  change ∀ x ∈ S, ∀ y ∈ S, A.Within r x y → x = y at hSep
  letI : StandardBorelSpace S := hSm.standardBorel
  let D := (A.radiusGraph (3*r)).induce S
  have hex := kst_borelColoring_of_degreeBound D (A.induced_radius_borel _ _) (7^n)
    (A.center_degree_bound hSep)
  let c := hex.choose
  obtain ⟨hcm,hcp⟩ := hex.choose_spec
  change ∀ a, MeasurableSet (c ⁻¹' {a}) at hcm
  change ∀ x y, D.Arc x y → c x ≠ c y at hcp
  let M (j : Fin (7^n+1)) : Set X := Subtype.val '' (c ⁻¹' {j})
  let U (j : Fin (7^n+1)) := A.vicinity r (M j)
  refine ⟨U, 2*r, ?_, ?_, ?_⟩
  · intro j
    exact A.vicinity_measurable r
      ((MeasurableEmbedding.subtype_coe hSm).measurableSet_image.mpr (hcm j))
  · intro x
    have hx : x ∈ A.vicinity r S := hSc.symm ▸ Set.mem_univ x
    obtain ⟨y,hy,hxy⟩ := hx
    exact ⟨c ⟨y,hy⟩, y, ⟨⟨y,hy⟩,rfl,rfl⟩,hxy⟩
  · intro j x hx y hy
    obtain ⟨z,⟨w,hw,rfl⟩,hzw⟩ := hx
    have H : A.Within r w.val y := by
      induction hy with
      | refl => exact hzw
      | tail _ h ih =>
        obtain ⟨v,⟨u,hu,rfl⟩,hv⟩ := h.2.1
        have huw : u = w := by
          by_contra hne
          have hs : A.Within (3*r) u.val w.val := A.within_mono (by omega)
            (A.within_add (A.within_add hv (A.within_symm h.2.2)) (A.within_symm ih))
          exact hcp u w ⟨fun he => hne (Subtype.ext he),hs⟩ (hu.trans hw.symm)
        subst u
        exact hv
    exact A.within_mono (by omega) (A.within_add (A.within_symm hzw) H)

theorem grid_asymptotic_separation (r : ℕ) :
    ∃ S : Set X, MeasurableSet S ∧
      (∀ x ∈ S, (A.Component r S x).Finite) ∧
      ∀ x ∈ Sᶜ, (A.Component r Sᶜ x).Finite :=
  A.two_borel_parts_of_scaleCovers A.gridScaleCover r

end BorelGraphMission.FreeBorelIntegerAction
end

/- From BorelGraphMission.EdgeAnchors. -/

section
/-! Coherent Borel choices of representatives for finite components. -/

namespace BorelGraphMission

open Function Set Relation MeasureTheory
open scoped Classical

universe u

section Minimize

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

def IsSectionMinimum (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ∀ z : X, R x z → embeddingReal X y ≤ embeddingReal X z

private theorem isSectionMinimum_unique {R : X → X → Prop} {x y z : X}
    (hy : IsSectionMinimum R x y) (hz : IsSectionMinimum R x z) : y = z :=
  (measurableEmbedding_embeddingReal X).injective (le_antisymm (hy.2 z hz.1) (hz.2 y hy.1))

private theorem isSectionMinimum_exists {R : X → X → Prop} {x : X}
    (hfin : {y | R x y}.Finite) (hne : ∃ y, R x y) : ∃ y, IsSectionMinimum R x y :=
  Set.exists_min_image _ (embeddingReal X) hfin hne

theorem isSectionMinimum_measurable {R : X → X → Prop}
    (hR : MeasurableSet {p : X × X | R p.1 p.2}) (hfin : ∀ x, {y | R x y}.Finite) :
    MeasurableSet {p : X × X | IsSectionMinimum R p.1 p.2} := by
  let Bad (p : X × X) (z : X) := R p.1 z ∧ embeddingReal X z < embeddingReal X p.2
  have hbad : MeasurableSet {p : X × X | ∃ z, Bad p z} :=
    measurableSet_exists_rel Bad
      (((measurable_fst.fst).prodMk measurable_snd) hR |>.inter
        (measurableSet_lt ((measurable_embeddingReal X).comp measurable_snd)
          ((measurable_embeddingReal X).comp measurable_fst.snd)))
      (fun p => (hfin p.1).subset (fun _ h => h.1) |>.countable)
  have he : {p : X × X | IsSectionMinimum R p.1 p.2} =
      {p : X × X | R p.1 p.2} \ {p : X × X | ∃ z, Bad p z} := by
    ext ⟨x,y⟩
    simp only [IsSectionMinimum, Bad, mem_setOf_eq, Set.mem_diff, not_exists, not_and, not_lt]
  rw [he]
  exact hR.diff hbad

noncomputable def sectionMinimum (R : X → X → Prop) (hfin : ∀ x, {y | R x y}.Finite)
    (x : X) : X :=
  if h : ∃ y, R x y then (isSectionMinimum_exists (hfin x) h).choose else x

theorem sectionMinimum_is_minimum {R : X → X → Prop} {hfin : ∀ x, {y | R x y}.Finite}
    {x : X} (h : ∃ y, R x y) : IsSectionMinimum R x (sectionMinimum R hfin x) := by
  unfold sectionMinimum
  rw [dif_pos h]
  exact (isSectionMinimum_exists (hfin x) h).choose_spec

theorem sectionMinimum_eq_default {R : X → X → Prop} {hfin : ∀ x, {y | R x y}.Finite}
    {x : X} (h : ¬∃ y, R x y) : sectionMinimum R hfin x = x := dif_neg h

theorem sectionMinimum_congr {R : X → X → Prop} {hfin : ∀ x, {y | R x y}.Finite}
    {x y : X} (hx : ∃ z, R x z) (he : ∀ z, R x z ↔ R y z) :
    sectionMinimum R hfin x = sectionMinimum R hfin y := by
  have hy : ∃ z, R y z := hx.imp (fun z hz => (he z).mp hz)
  have h := sectionMinimum_is_minimum (hfin := hfin) hy
  apply isSectionMinimum_unique (sectionMinimum_is_minimum hx)
  exact ⟨(he _).mpr h.1, fun z hz => h.2 z ((he z).mp hz)⟩

theorem sectionMinimum_measurable {R : X → X → Prop}
    (hR : MeasurableSet {p : X × X | R p.1 p.2}) (hfin : ∀ x, {y | R x y}.Finite) :
    Measurable (sectionMinimum R hfin) := by
  have hm := isSectionMinimum_measurable hR hfin
  intro T hT
  let P (x y : X) := IsSectionMinimum R x y ∧ y ∈ T
  have hP : MeasurableSet {x | ∃ y, P x y} :=
    measurableSet_exists_rel P (hm.inter (measurable_snd hT))
      (fun x => (hfin x).countable.mono (fun _ h => h.1.1))
  have hne : MeasurableSet {x | ∃ y, R x y} :=
    measurableSet_exists_rel R hR (fun x => (hfin x).countable)
  have he : sectionMinimum R hfin ⁻¹' T = {x | ∃ y, P x y} ∪ (T \ {x | ∃ y, R x y}) := by
    ext x
    by_cases hx : ∃ y, R x y
    · have hmin := sectionMinimum_is_minimum (hfin := hfin) hx
      constructor
      · intro ht
        exact .inl ⟨_,hmin,ht⟩
      · rintro (⟨y,hmy,hy⟩ | ⟨_,hn⟩)
        · change sectionMinimum R hfin x ∈ T
          exact (isSectionMinimum_unique hmy hmin) ▸ hy
        · exact (hn hx).elim
    · change sectionMinimum R hfin x ∈ T ↔ _
      rw [sectionMinimum_eq_default hx]
      constructor
      · exact fun ht => .inr ⟨ht,hx⟩
      · rintro (⟨_,hy,_⟩ | h)
        · exact (hx ⟨_,hy.1⟩).elim
        · exact h.1
  rw [he]
  exact hP.union (hT.diff hne)

end Minimize

namespace FreeBorelIntegerAction

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {n : ℕ} (A : FreeBorelIntegerAction n X)

private def chains (A : FreeBorelIntegerAction n X) (r : ℕ) (S : Set X) : ℕ → X → X → Prop
  | 0 => Eq
  | k+1 => fun x y => ∃ z, chains A r S k x z ∧ A.WithinOn r S z y

omit [StandardBorelSpace X] in
private theorem chains_component {r : ℕ} {S : Set X} {x y : X} {k : ℕ} :
    A.chains r S k x y → y ∈ A.Component r S x := by
  induction k generalizing y with
  | zero =>
    intro h
    have he : x = y := h
    subst y
    exact ReflTransGen.refl
  | succ k ih =>
    rintro ⟨z,hxz,hzy⟩
    exact (ih hxz).tail hzy

omit [StandardBorelSpace X] in
private theorem component_chains {r : ℕ} {S : Set X} {x y : X}
    (h : y ∈ A.Component r S x) : ∃ k, A.chains r S k x y := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail _ hzy ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,_,hk,hzy⟩

private theorem chains_measurable (r : ℕ) {S : Set X} (hS : MeasurableSet S) (k : ℕ) :
    MeasurableSet {p : X × X | A.chains r S k p.1 p.2} := by
  induction k with
  | zero => exact measurableSet_eq_fun measurable_fst measurable_snd
  | succ k ih =>
    let R (p : X × X) (z : X) := A.chains r S k p.1 z ∧ A.WithinOn r S z p.2
    have hW : MeasurableSet {p : X × X | A.WithinOn r S p.1 p.2} :=
      (measurable_fst hS).inter ((measurable_snd hS).inter (A.within_measurable r))
    apply measurableSet_exists_rel R
      ((((measurable_fst.fst).prodMk measurable_snd) ih).inter
        (((measurable_snd).prodMk measurable_fst.snd) hW))
    exact fun p => (A.component_orbit_countable r S p.1).mono fun _ h => A.chains_component h.1

theorem component_measurable (r : ℕ) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet {p : X × X | p.2 ∈ A.Component r S p.1} := by
  have h : {p : X × X | p.2 ∈ A.Component r S p.1} =
      ⋃ k, {p : X × X | A.chains r S k p.1 p.2} := by
    ext p
    exact ⟨fun h => mem_iUnion.mpr (A.component_chains h),
      fun h => (mem_iUnion.mp h).elim (fun _ h => A.chains_component h)⟩
  rw [h]
  exact MeasurableSet.iUnion (A.chains_measurable r hS)

def anchoredCandidates (R N : ℕ) (S : Set X) (x z : X) : Prop :=
  ∃ y ∈ S, A.Within N y x ∧ z ∈ A.Component R S y

theorem anchoredCandidates_measurable (R N : ℕ) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet {p : X × X | A.anchoredCandidates R N S p.1 p.2} := by
  let P (p : X × X) (y : X) := y ∈ S ∧ A.Within N y p.1 ∧ p.2 ∈ A.Component R S y
  apply measurableSet_exists_rel P
    ((measurable_snd hS).inter ((((measurable_snd).prodMk measurable_fst.fst)
      (A.within_measurable N)).inter (((measurable_snd).prodMk measurable_fst.snd)
      (A.component_measurable R hS))))
  intro p
  exact (A.orbitBall_finite N p.1).countable.mono fun _ h => A.within_symm h.2.1

omit [StandardBorelSpace X] in
theorem anchoredCandidates_finite {R N : ℕ} (hRN : 2*N ≤ R) {S : Set X}
    (hfin : ∀ y ∈ S, (A.Component R S y).Finite) (x : X) :
    {z | A.anchoredCandidates R N S x z}.Finite := by
  by_cases hx : x ∈ A.vicinity N S
  · obtain ⟨y,hy,hyx⟩ := hx
    refine (hfin y hy).subset ?_
    intro z hz
    obtain ⟨w,hw,hwx,hz⟩ := hz
    have hyw := A.within_mono (by omega : N+N ≤ R) (A.within_add hyx (A.within_symm hwx))
    exact (A.component_of_withinOn ⟨hy,hw,hyw⟩).trans hz
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨y,hy,hyx,_⟩
    exact (hx ⟨y,hy,hyx⟩).elim

noncomputable def anchor {R N : ℕ} (hRN : 2*N ≤ R) {S : Set X}
    (hfin : ∀ y ∈ S, (A.Component R S y).Finite) (x : X) : X :=
  sectionMinimum (A.anchoredCandidates R N S) (A.anchoredCandidates_finite hRN hfin) x

theorem anchor_measurable {R N : ℕ} (hRN : 2*N ≤ R) {S : Set X}
    (hSm : MeasurableSet S) (hfin : ∀ y ∈ S, (A.Component R S y).Finite) :
    Measurable (A.anchor hRN hfin) :=
  sectionMinimum_measurable (A.anchoredCandidates_measurable R N hSm)
    (A.anchoredCandidates_finite hRN hfin)

theorem anchor_orbit {R N : ℕ} (hRN : 2*N ≤ R) {S : Set X}
    (hfin : ∀ y ∈ S, (A.Component R S y).Finite) (x : X) :
    ∃ a : Fin n → ℤ, A.act a (A.anchor hRN hfin x) = x := by
  by_cases hx : ∃ y, A.anchoredCandidates R N S x y
  · obtain ⟨y,hy,hyx,ha⟩ := (sectionMinimum_is_minimum
      (hfin := A.anchoredCandidates_finite hRN hfin) hx).1
    obtain ⟨b,hb⟩ := A.component_subset_orbit R S y ha
    obtain ⟨c,_,hc⟩ := hyx
    refine ⟨c + -b,?_⟩
    change A.act (c + -b) (sectionMinimum (A.anchoredCandidates R N S)
      (A.anchoredCandidates_finite hRN hfin) x) = x
    rw [A.add_act, ← hb, A.act_neg_left, hc]
  · exact ⟨0, by rw [anchor, sectionMinimum_eq_default hx, A.zero_act]⟩

theorem anchor_congr_near {R N : ℕ} (hRN : 2*N ≤ R) (hRN' : 2*N+1 ≤ R) {S : Set X}
    (hfin : ∀ y ∈ S, (A.Component R S y).Finite)
    {x y : X} (hx : x ∈ A.vicinity N S) (hy : y ∈ A.vicinity N S) (hxy : A.Within 1 x y) :
    A.anchor hRN hfin x = A.anchor hRN hfin y := by
  have advance {x y : X} (hy : y ∈ A.vicinity N S) (hxy : A.Within 1 x y) {z : X}
      (h : A.anchoredCandidates R N S x z) : A.anchoredCandidates R N S y z := by
    obtain ⟨p,hp,hpx,hz⟩ := h
    obtain ⟨q,hq,hqy⟩ := hy
    have hqp := A.within_mono (by omega : N+1+N ≤ R)
      (A.within_add (A.within_add hqy (A.within_symm hxy)) (A.within_symm hpx))
    exact ⟨q,hq,hqy,(A.component_of_withinOn ⟨hq,hp,hqp⟩).trans hz⟩
  obtain ⟨p,hp,hpx⟩ := hx
  exact sectionMinimum_congr ⟨p,p,hp,hpx,ReflTransGen.refl⟩
    (fun _ => ⟨advance hy hxy, advance ⟨p,hp,hpx⟩ (A.within_symm hxy)⟩)

end FreeBorelIntegerAction

end BorelGraphMission
end

/- From BorelGraphMission.EdgePhaseSwitch. -/

section
/-! Changing one coordinate's parity protocol by swapping colors on matched squares. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

def signedBasis (i : Fin n) (s : Bool) : Fin n → ℤ :=
  if s then integerBasisVector i else -integerBasisVector i

def step (i : Fin n) (s : Bool) (x : X) : X := A.act (signedBasis i s) x

@[simp] theorem step_step_not (i : Fin n) (s : Bool) (x : X) :
    A.step i (!s) (A.step i s x) = x := by
  cases s
  · exact A.act_neg_right _ _
  · exact A.act_neg_left _ _

theorem step_comm (i j : Fin n) (s t : Bool) (x : X) :
    A.step i s (A.step j t x) = A.step j t (A.step i s x) := by
  unfold step
  rw [← A.add_act, ← A.add_act, add_comm]

theorem step_within (i : Fin n) (s : Bool) (x : X) : A.Within 1 x (A.step i s x) := by
  refine ⟨signedBasis i s, ?_, rfl⟩
  intro j
  cases s <;> by_cases hij : j = i <;> simp [signedBasis, integerBasisVector, hij]

def IsAlternatingPhase (p : X → Fin n → Bool) : Prop :=
  ∀ x i s j, p (A.step i s x) j = if j = i then !p x j else p x j

def portBit (p : X → Fin n → Bool) (x : X) (i : Fin n) (s : Bool) : Bool :=
  if s then p x i else !p x i

theorem portBit_step {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (x : X) (i : Fin n) (s : Bool) :
    portBit p (A.step i s x) i (!s) = portBit p x i s := by
  cases s <;> simp [portBit, hp x i _ i]

def phaseColor (p : X → Fin n → Bool) (x : X) (e : Fin n × Bool) : Fin n × Bool :=
  (e.1, portBit p x e.1 e.2)

omit [MeasurableSpace X] in
theorem phaseColor_injective (p : X → Fin n → Bool) (x : X) :
    Injective (phaseColor p x) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have hij : i = j := congrArg Prod.fst h
  subst j
  have he := congrArg Prod.snd h
  change portBit p x i s = portBit p x i t at he
  cases s <;> cases t <;> cases ph : p x i <;> simp_all [portBit]

def phaseMate (p : X → Fin n → Bool) (i : Fin n) (b : Bool) (x : X) : X :=
  A.step i (p x i == b) x

theorem phaseMate_of_portBit {p : X → Fin n → Bool} {x : X} {i : Fin n} {s b : Bool}
    (he : portBit p x i s = b) : A.phaseMate p i b x = A.step i s x := by
  subst b
  unfold phaseMate
  congr 1
  cases s <;> cases ph : p x i <;> simp [portBit, ph]

theorem phaseMate_involutive {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (i : Fin n) (b : Bool) : Involutive (A.phaseMate p i b) := by
  intro x
  let s := p x i == b
  have hbit : portBit p x i s = b := by
    cases b <;> cases ph : p x i <;> simp [portBit, s, ph]
  rw [A.phaseMate_of_portBit hbit,
    A.phaseMate_of_portBit ((A.portBit_step hp x i s).trans hbit), A.step_step_not]

theorem phaseMate_comm {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    {i j : Fin n} (hne : i ≠ j) (b c : Bool) (x : X) :
    A.phaseMate p i b (A.phaseMate p j c x) = A.phaseMate p j c (A.phaseMate p i b x) := by
  unfold phaseMate
  rw [hp, hp]
  simp only [hne, hne.symm, if_false]
  exact A.step_comm _ _ _ _ _

def toggledPhase {X : Type u} {n : ℕ} (p : X → Fin n → Bool)
    (i : Fin n) (τ : X → Bool) (x : X) (j : Fin n) : Bool :=
  if j = i then (p x j ^^ τ x) else p x j

omit [MeasurableSpace X] in
theorem toggledPhase_portBit {p : X → Fin n → Bool} (i : Fin n) (τ : X → Bool)
    (x : X) (j : Fin n) (s : Bool) :
    portBit (toggledPhase p i τ) x j s =
      if j = i then (portBit p x j s ^^ τ x) else portBit p x j s := by
  by_cases hji : j = i
  · subst j
    cases s <;> cases h : p x i <;> cases ht : τ x <;>
      simp [toggledPhase, portBit, h, ht]
  · simp [toggledPhase,portBit,hji]

def flipAt (p : X → Fin n → Bool) (i : Fin n) (τ : X → Bool) (x : X) : Bool :=
  τ x != τ (A.phaseMate p i false x)

def switchedColor (p : X → Fin n → Bool) (i j : Fin n) (τ : X → Bool)
    (x : X) (e : Fin n × Bool) : Fin n × Bool :=
  (if A.flipAt p i τ x then Equiv.swap (i,τ x) (j,false) else Equiv.refl _)
    (phaseColor (toggledPhase p i τ) x e)

theorem switchedColor_injective (p : X → Fin n → Bool) (i j : Fin n)
    (τ : X → Bool) (x : X) :
    Injective (A.switchedColor p i j τ x) :=
  (if A.flipAt p i τ x then Equiv.swap (i,τ x) (j,false) else Equiv.refl _).injective.comp
    (phaseColor_injective _ _)

private theorem switchedColor_eval (p : X → Fin n → Bool) {i j : Fin n} (hij : i ≠ j)
    (τ : X → Bool) (x : X) (k : Fin n) (s : Bool) :
    A.switchedColor p i j τ x (k,s) =
      if k = i then
        if portBit p x k s then (i,!τ x)
        else if A.flipAt p i τ x then (j,false) else (i,τ x)
      else if k = j ∧ portBit p x k s = false then
        if A.flipAt p i τ x then (i,τ x) else (j,false)
      else (k,portBit p x k s) := by
  unfold switchedColor phaseColor
  rw [toggledPhase_portBit]
  by_cases hki : k = i
  · subst k
    simp only
    cases h : portBit p x i s
    · simp only [Bool.false_xor, Bool.false_eq_true, if_false]
      split
      · exact Equiv.swap_apply_left _ _
      · rfl
    · simp only [Bool.true_xor, if_true]
      split
      · apply Equiv.swap_apply_of_ne_of_ne
        · intro he
          have hb := congrArg Prod.snd he
          cases hτ : τ x <;> simp_all
        · exact fun he => hij (congrArg Prod.fst he)
      · rfl
  · rw [if_neg hki, if_neg hki]
    by_cases h : k = j ∧ portBit p x k s = false
    · obtain ⟨rfl,he⟩ := h
      simp only [he, and_self, if_true]
      split
      · exact Equiv.swap_apply_right _ _
      · rfl
    · rw [if_neg h]
      split
      · apply Equiv.swap_apply_of_ne_of_ne
        · exact fun he => hki (congrArg Prod.fst he)
        · exact fun he => h ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
      · rfl

private theorem flipAt_mate_self {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (i : Fin n) (τ : X → Bool) (x : X) :
    A.flipAt p i τ (A.phaseMate p i false x) = A.flipAt p i τ x := by
  unfold flipAt
  rw [A.phaseMate_involutive hp]
  exact bne_comm

private theorem flipAt_mate_other {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    {i j : Fin n} (hij : i ≠ j) {τ : X → Bool}
    (hτ : ∀ x, τ (A.phaseMate p j false x) = τ x) (x : X) :
    A.flipAt p i τ (A.phaseMate p j false x) = A.flipAt p i τ x := by
  unfold flipAt
  rw [A.phaseMate_comm hp hij, hτ, hτ]

theorem switchedColor_consistent {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    {i j : Fin n} (hij : i ≠ j) {τ : X → Bool}
    (hi : ∀ x, τ (A.phaseMate p i true x) = τ x)
    (hj : ∀ x, τ (A.phaseMate p j false x) = τ x)
    (x : X) (k : Fin n) (s : Bool) :
    A.switchedColor p i j τ x (k,s) =
      A.switchedColor p i j τ (A.step k s x) (k,!s) := by
  rw [A.switchedColor_eval p hij, A.switchedColor_eval p hij, A.portBit_step hp]
  by_cases hk : k = i
  · subst k
    simp only
    cases he : portBit p x i s
    · rw [← A.phaseMate_of_portBit he]
      simp only [Bool.false_eq_true, if_false]
      rw [A.flipAt_mate_self hp]
      by_cases hflip : A.flipAt p i τ x = true
      · simp [hflip]
      · have hn : A.flipAt p i τ x = false := Bool.eq_false_of_not_eq_true hflip
        have hτ : τ x = τ (A.phaseMate p i false x) := by
          simpa [flipAt] using hn
        simp [hflip, hτ]
    · rw [← A.phaseMate_of_portBit he]
      simp [hi]
  · simp only [if_neg hk]
    by_cases hh : k = j ∧ portBit p x k s = false
    · rw [if_pos hh, if_pos hh]
      obtain ⟨rfl,he⟩ := hh
      rw [← A.phaseMate_of_portBit he, A.flipAt_mate_other hp hij hj, hj]
    · rw [if_neg hh, if_neg hh]

theorem switchedColor_eq_phase {p : X → Fin n → Bool} {i j : Fin n} {τ : X → Bool} {x : X}
    (h : τ (A.phaseMate p i false x) = τ x) :
    A.switchedColor p i j τ x = phaseColor (toggledPhase p i τ) x := by
  have he : A.flipAt p i τ x = false := by simp [flipAt,h]
  funext e
  simp [switchedColor, he]

end BorelGraphMission.FreeBorelIntegerAction
end

/- From BorelGraphMission.EdgePhaseInterpolation. -/

section
/-! Interpolate between two standard grid colorings across a bounded neighborhood. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

abbrev Port (n : ℕ) := Fin n × Bool

def ValidPortColoring (c : X → Port n → Port n) : Prop :=
  (∀ x, Injective (c x)) ∧
    ∀ x i s, c x (i,s) = c (A.step i s x) (i,!s)

theorem phaseColor_valid {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p) :
    A.ValidPortColoring (phaseColor p) :=
  ⟨phaseColor_injective p, fun x i s => congrArg (fun b => (i,b)) (A.portBit_step hp x i s).symm⟩

def pairedBlocks (p : X → Fin n → Bool) (i j : Fin n) (S : Set X) : Set X :=
  {x | x ∈ S ∨ A.phaseMate p i true x ∈ S ∨ A.phaseMate p j false x ∈ S ∨
    A.phaseMate p i true (A.phaseMate p j false x) ∈ S}

private theorem pairedBlocks_i {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    {i j : Fin n} (hij : i ≠ j) (S : Set X) (x : X) :
    A.phaseMate p i true x ∈ A.pairedBlocks p i j S ↔ x ∈ A.pairedBlocks p i j S := by
  let F := A.phaseMate p i true
  let G := A.phaseMate p j false
  have hf : F (F x) = x := A.phaseMate_involutive hp i true x
  have hfg : F (G x) = G (F x) := A.phaseMate_comm hp hij true false x
  have hf' : F (G (F x)) = G x := by rw [← hfg]; exact A.phaseMate_involutive hp i true (G x)
  change (F x ∈ S ∨ F (F x) ∈ S ∨ G (F x) ∈ S ∨ F (G (F x)) ∈ S) ↔
    (x ∈ S ∨ F x ∈ S ∨ G x ∈ S ∨ F (G x) ∈ S)
  rw [hf,hf',← hfg]
  tauto

private theorem pairedBlocks_j {p : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    {i j : Fin n} (S : Set X) (x : X) :
    A.phaseMate p j false x ∈ A.pairedBlocks p i j S ↔ x ∈ A.pairedBlocks p i j S := by
  let F := A.phaseMate p i true
  let G := A.phaseMate p j false
  have hg : G (G x) = x := A.phaseMate_involutive hp j false x
  change (G x ∈ S ∨ F (G x) ∈ S ∨ G (G x) ∈ S ∨ F (G (G x)) ∈ S) ↔
    (x ∈ S ∨ F x ∈ S ∨ G x ∈ S ∨ F (G x) ∈ S)
  rw [hg]
  tauto

theorem pairedBlocks_subset_vicinity (p : X → Fin n → Bool) (i j : Fin n) (S : Set X) :
    A.pairedBlocks p i j S ⊆ A.vicinity 2 S := by
  intro x hx
  rcases hx with h | h | h | h
  · exact A.subset_vicinity _ _ h
  · exact ⟨_,h,A.within_mono (by decide : 1 ≤ 2) (A.within_symm (A.step_within _ _ _))⟩
  · exact ⟨_,h,A.within_mono (by decide : 1 ≤ 2) (A.within_symm (A.step_within _ _ _))⟩
  · exact ⟨_,h,A.within_symm (A.within_add (A.step_within _ _ _) (A.step_within _ _ _))⟩

noncomputable def shellToggle (p q : X → Fin n → Bool) (i j : Fin n) (S : Set X) (x : X) : Bool :=
  if x ∈ A.pairedBlocks p i j (A.vicinity 1 S) then false else p x i ^^ q x i

private theorem phaseDelta_step {p q : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (hq : A.IsAlternatingPhase q) (x : X) (i j : Fin n) (s : Bool) :
    (p (A.step j s x) i ^^ q (A.step j s x) i) = (p x i ^^ q x i) := by
  rw [hp x j s i, hq x j s i]
  by_cases he : i = j
  · simp only [he, if_true]
    cases hl : p x j <;> cases hr : q x j <;> rfl
  · simp [he]

noncomputable def switchShell (p q : X → Fin n → Bool) (i j : Fin n) (S : Set X)
    (x : X) : Port n → Port n := A.switchedColor p i j (A.shellToggle p q i j S) x

theorem switchShell_valid {p q : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (hq : A.IsAlternatingPhase q) {i j : Fin n} (hij : i ≠ j) (S : Set X) :
    A.ValidPortColoring (A.switchShell p q i j S) := by
  refine ⟨A.switchedColor_injective p i j _,
    A.switchedColor_consistent hp hij ?_ ?_⟩
  · intro x
    unfold shellToggle
    rw [A.pairedBlocks_i hp hij, phaseMate, A.phaseDelta_step hp hq]
  · intro x
    unfold shellToggle
    rw [A.pairedBlocks_j hp, phaseMate, A.phaseDelta_step hp hq]

theorem switchShell_inner {p q : X → Fin n → Bool} (i j : Fin n) {S : Set X} {x : X}
    (hx : x ∈ S) : A.switchShell p q i j S x = phaseColor p x := by
  have ht : A.shellToggle p q i j S x = false :=
    if_pos (.inl (A.subset_vicinity 1 S hx))
  have ht' : A.shellToggle p q i j S (A.phaseMate p i false x) = false :=
    if_pos (.inl ⟨x,hx,A.step_within _ _ _⟩)
  unfold switchShell
  rw [A.switchedColor_eq_phase (ht'.trans ht.symm)]
  funext e
  rcases e with ⟨k,s⟩
  simp [phaseColor, toggledPhase_portBit, ht]

def phaseCoordinate (p q : X → Fin n → Bool) (i : Fin n) (x : X) (k : Fin n) : Bool :=
  if k = i then q x k else p x k

theorem switchShell_outer {p q : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (hq : A.IsAlternatingPhase q) (i j : Fin n) {S : Set X} {x : X}
    (hx : x ∉ A.vicinity 4 S) :
    A.switchShell p q i j S x = phaseColor (phaseCoordinate p q i) x := by
  let B := A.pairedBlocks p i j (A.vicinity 1 S)
  have hB : B ⊆ A.vicinity 3 S :=
    (A.pairedBlocks_subset_vicinity p i j _).trans (A.vicinity_vicinity_subset 1 2 S)
  have hX : x ∉ B := fun h => hx (A.vicinity_mono (by decide : 3 ≤ 4) Subset.rfl (hB h))
  have hY : A.phaseMate p i false x ∉ B := by
    intro h
    obtain ⟨y,hy,hym⟩ := hB h
    exact hx ⟨y,hy,A.within_add hym (A.within_symm (A.step_within _ _ _))⟩
  have ht : A.shellToggle p q i j S x = (p x i ^^ q x i) := if_neg hX
  have ht' : A.shellToggle p q i j S (A.phaseMate p i false x) = (p x i ^^ q x i) := by
    rw [shellToggle, if_neg hY, phaseMate, A.phaseDelta_step hp hq]
  unfold switchShell
  rw [A.switchedColor_eq_phase (ht'.trans ht.symm)]
  have he : toggledPhase p i (A.shellToggle p q i j S) x = phaseCoordinate p q i x := by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [toggledPhase,phaseCoordinate,ht]
      cases h₁ : p x i <;> cases h₂ : q x i <;> rfl
    · simp [toggledPhase,phaseCoordinate,hk]
  have hp' : ∀ (f g : X → Fin n → Bool), f x = g x → phaseColor f x = phaseColor g x := by
    intro f g h
    funext e
    unfold phaseColor portBit
    rw [h]
  exact hp' _ _ he

def prefixPhase (p q : X → Fin n → Bool) (m : ℕ) (x : X) (k : Fin n) : Bool :=
  if k.val < m then q x k else p x k

theorem prefixPhase_alternating {p q : X → Fin n → Bool} (hp : A.IsAlternatingPhase p)
    (hq : A.IsAlternatingPhase q) (m : ℕ) :
    A.IsAlternatingPhase (prefixPhase p q m) := by
  intro x i s k
  unfold prefixPhase
  by_cases hk : k.val < m
  · simpa only [if_pos hk] using hq x i s k
  · simpa only [if_neg hk] using hp x i s k

omit [MeasurableSpace X] in
private theorem prefixPhase_step (p q : X → Fin n → Bool) (m : ℕ) (hm : m < n) :
    phaseCoordinate (prefixPhase p q m) q ⟨m,hm⟩ = prefixPhase p q (m+1) := by
  funext x k
  by_cases hk : k = (⟨m,hm⟩ : Fin n)
  · subst k
    simp [phaseCoordinate,prefixPhase]
  · have hne : k.val ≠ m := fun h => hk (Fin.ext h)
    have he : k.val < m ↔ k.val < m+1 := by omega
    simp [phaseCoordinate,prefixPhase,hk,he]

def spareDirection (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩

theorem spareDirection_ne (hn : 2 ≤ n) (i : Fin n) : i ≠ spareDirection hn i := by
  intro h
  have he := congrArg Fin.val h
  unfold spareDirection at he
  split_ifs at he with hzero
  · change i.val = 1 at he
    omega
  · exact hzero he

noncomputable def interpolate (hn : 2 ≤ n) (S : Set X) (p q : X → Fin n → Bool) :
    ℕ → X → Port n → Port n
  | 0 => phaseColor p
  | m+1 => fun x =>
    if hm : m < n then
      if x ∈ A.vicinity (5*m) S then interpolate hn S p q m x
      else
        A.switchShell (prefixPhase p q m) q ⟨m,hm⟩ (spareDirection hn ⟨m,hm⟩)
          (A.vicinity (5*m+1) S) x
    else interpolate hn S p q m x

theorem interpolate_properties (hn : 2 ≤ n) (S : Set X) {p q : X → Fin n → Bool}
    (hp : A.IsAlternatingPhase p) (hq : A.IsAlternatingPhase q) (m : ℕ) (hm : m ≤ n) :
    A.ValidPortColoring (A.interpolate hn S p q m) ∧
    (∀ x ∈ S, A.interpolate hn S p q m x = phaseColor p x) ∧
    (∀ x ∉ A.vicinity (5*m) S, A.interpolate hn S p q m x = phaseColor (prefixPhase p q m) x) := by
  induction m with
  | zero =>
    exact ⟨A.phaseColor_valid hp, fun _ _ => rfl, fun x _ => by
      have he : prefixPhase p q 0 = p := by funext z k; exact if_neg (Nat.not_lt_zero _)
      rw [he]
      rfl⟩
  | succ m ih =>
    have hmn : m < n := hm
    let i : Fin n := ⟨m,hm⟩
    let j := spareDirection hn i
    let C := A.interpolate hn S p q m
    let B := A.vicinity (5*m) S
    let T := A.vicinity (5*m+1) S
    let W := A.switchShell (prefixPhase p q m) q i j T
    let g (x : X) := if x ∈ B then C x else W x
    have hg : A.interpolate hn S p q (m+1) = g := by
      funext x
      simp only [interpolate,dif_pos hmn]
      rfl
    have hBT : B ⊆ T := A.vicinity_mono (by omega) Subset.rfl
    have hv : A.ValidPortColoring W :=
      A.switchShell_valid (A.prefixPhase_alternating hp hq m) hq (spareDirection_ne hn i) T
    have hC := ih (by omega)
    have hnear {x y : X} (hxy : A.Within 1 x y) (hx : x ∈ B) : y ∈ T := by
      obtain ⟨z,hz,hzx⟩ := hx
      exact ⟨z,hz,A.within_add hzx hxy⟩
    have hCompat {x : X} (hT : x ∈ T) (hB : x ∉ B) : W x = C x :=
      (A.switchShell_inner i j hT).trans (hC.2.2 x hB).symm
    rw [hg]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro x
      by_cases hx : x ∈ B
      · simpa only [g,if_pos hx] using hC.1.1 x
      · simpa only [g,if_neg hx] using hv.1 x
    · intro x k s
      let y := A.step k s x
      have hxy : A.Within 1 x y := A.step_within _ _ _
      change g x (k,s) = g y (k,!s)
      by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
      · simpa only [g,if_pos hx,if_pos hy] using hC.1.2 x k s
      · have he := hCompat (hnear hxy hx) hy
        simp only [g,if_pos hx,if_neg hy,he]
        exact hC.1.2 x k s
      · have he := hCompat (hnear (A.within_symm hxy) hy) hx
        simp only [g,if_neg hx,if_pos hy,he]
        exact hC.1.2 x k s
      · simpa only [g,if_neg hx,if_neg hy] using hv.2 x k s
    · intro x hx
      exact (if_pos (A.subset_vicinity _ _ hx) : g x = C x).trans (hC.2.1 x hx)
    · intro x hx
      have hx' : x ∉ B := fun h =>
        hx (A.vicinity_mono (by omega) Subset.rfl h)
      have hx'' : x ∉ A.vicinity 4 T := fun h =>
        hx (A.vicinity_mono (by omega : 5*m+1+4 ≤ 5*(m+1)) Subset.rfl
          (A.vicinity_vicinity_subset (5*m+1) 4 S h))
      rw [show g x = W x from if_neg hx']
      unfold W
      rw [A.switchShell_outer (A.prefixPhase_alternating hp hq m) hq i j hx'',
        prefixPhase_step p q m (by omega)]

end BorelGraphMission.FreeBorelIntegerAction
end

/- From BorelGraphMission.EdgePhaseMeasurable. -/

section
/-! Measurability and orbit locality of the phase interpolation formula. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set
open scoped Classical

universe u v

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

section Measurability

variable {P : Type v} [MeasurableSpace P]

private theorem step_measurable (i : Fin n) (s : Bool) : Measurable (A.step i s) :=
  A.measurable_act _

private theorem phaseMate_measurable_param {p : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2)) (i : Fin n) (b : Bool) :
    Measurable (fun z : P × X => A.phaseMate (p z.1) i b z.2) := by
  have hbit := (measurable_pi_apply i).comp hp
  let Q : Set (P × X) := {z | p z.1 z.2 i = b}
  have hQ := hbit (measurableSet_singleton b)
  have he : (fun z : P × X => A.phaseMate (p z.1) i b z.2) =
      (fun z : P × X => if z ∈ Q then A.step i true z.2 else A.step i false z.2) := by
    funext z
    by_cases hb : p z.1 z.2 i = b
    · have hmem : z ∈ Q := hb
      simp [phaseMate, hb, hmem]
    · have hmem : z ∉ Q := hb
      have hbeq : (p z.1 z.2 i == b) = false := by simpa using hb
      simp [phaseMate, hbeq, hmem]
  rw [he]
  exact ((A.step_measurable i true).comp measurable_snd).ite hQ
    ((A.step_measurable i false).comp measurable_snd)

private theorem pairedBlocks_measurable_param {p : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2)) (i j : Fin n)
    {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet {z : P × X | z.2 ∈ A.pairedBlocks (p z.1) i j S} := by
  have hi := A.phaseMate_measurable_param hp i true
  have hj := A.phaseMate_measurable_param hp j false
  have hij := hi.comp (measurable_fst.prodMk hj)
  exact (measurable_snd hS).union ((hi hS).union ((hj hS).union (hij hS)))

private theorem shellToggle_measurable_param {p q : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2))
    (hq : Measurable (fun z : P × X => q z.1 z.2)) (i j : Fin n)
    {S : Set X} (hS : MeasurableSet S) :
    Measurable (fun z : P × X => A.shellToggle (p z.1) (q z.1) i j S z.2) := by
  have hB := A.pairedBlocks_measurable_param hp i j (A.vicinity_measurable 1 hS)
  have hxor : Measurable (fun z : P × X => p z.1 z.2 i ^^ q z.1 z.2 i) :=
    (measurable_of_countable (fun b : Bool × Bool => b.1 ^^ b.2)).comp
      (((measurable_pi_apply i).comp hp).prodMk ((measurable_pi_apply i).comp hq))
  exact measurable_const.ite hB hxor

private theorem switchedColor_measurable_param {p : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2)) (i j : Fin n)
    {τ : P → X → Bool} (hτ : Measurable (fun z : P × X => τ z.1 z.2)) :
    Measurable (fun z : P × X => A.switchedColor (p z.1) i j (τ z.1) z.2) := by
  let pack (z : P × X) :=
    (p z.1 z.2, τ z.1 z.2, τ z.1 (A.phaseMate (p z.1) i false z.2))
  have hpack : Measurable pack := hp.prodMk
    (hτ.prodMk (hτ.comp (measurable_fst.prodMk (A.phaseMate_measurable_param hp i false))))
  let F (u : (Fin n → Bool) × Bool × Bool) : Port n → Port n :=
    fun e =>
      (if u.2.1 != u.2.2 then Equiv.swap (i,u.2.1) (j,false) else Equiv.refl _)
        (phaseColor (toggledPhase (fun _ : Unit => u.1) i (fun _ => u.2.1)) () e)
  exact (measurable_of_countable F).comp hpack

private theorem switchShell_measurable_param {p q : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2))
    (hq : Measurable (fun z : P × X => q z.1 z.2)) (i j : Fin n)
    {S : Set X} (hS : MeasurableSet S) :
    Measurable (fun z : P × X => A.switchShell (p z.1) (q z.1) i j S z.2) :=
  A.switchedColor_measurable_param hp i j
    (τ := fun a => A.shellToggle (p a) (q a) i j S)
    (A.shellToggle_measurable_param hp hq i j hS)

theorem interpolate_measurable_param (hn : 2 ≤ n) {S : Set X} (hS : MeasurableSet S)
    {p q : P → X → Fin n → Bool}
    (hp : Measurable (fun z : P × X => p z.1 z.2))
    (hq : Measurable (fun z : P × X => q z.1 z.2)) (m : ℕ) :
    Measurable (fun z : P × X => A.interpolate hn S (p z.1) (q z.1) m z.2) := by
  induction m with
  | zero =>
    exact (measurable_of_countable (fun b : Fin n → Bool => phaseColor (fun _ : Unit => b) ())).comp hp
  | succ m ih =>
    by_cases hm : m < n
    · let i : Fin n := ⟨m,hm⟩
      let j := spareDirection hn i
      let T := A.vicinity (5*m+1) S
      let B := A.vicinity (5*m) S
      have he : (fun z : P × X => A.interpolate hn S (p z.1) (q z.1) (m+1) z.2) =
          (fun z : P × X => if z.2 ∈ B then A.interpolate hn S (p z.1) (q z.1) m z.2
            else A.switchShell (prefixPhase (p z.1) (q z.1) m) (q z.1) i j T z.2) := by
        funext z
        simp only [interpolate,dif_pos hm]
        rfl
      have hprefix : Measurable (fun z : P × X => prefixPhase (p z.1) (q z.1) m z.2) :=
        (measurable_of_countable (fun b : (Fin n → Bool) × (Fin n → Bool) =>
          prefixPhase (fun _ : Unit => b.1) (fun _ => b.2) m ())).comp (hp.prodMk hq)
      have hW : Measurable (fun z : P × X =>
          A.switchShell (prefixPhase (p z.1) (q z.1) m) (q z.1) i j T z.2) :=
        A.switchShell_measurable_param (p := fun a => prefixPhase (p a) (q a) m)
          hprefix hq i j (A.vicinity_measurable (5*m+1) hS)
      rw [he]
      exact ih.ite (measurable_snd (A.vicinity_measurable (5*m) hS)) hW
    · simpa only [interpolate,dif_neg hm] using ih

end Measurability

section Locality

variable {O : Set X} (hO : ∀ x ∈ O, ∀ i s, A.step i s x ∈ O)

include hO in
private theorem mate_mem_of_mem {p : X → Fin n → Bool} {x : X} (hx : x ∈ O)
    (i : Fin n) (b : Bool) : A.phaseMate p i b x ∈ O := hO x hx _ _

private theorem phaseMate_congr {p p' : X → Fin n → Bool}
    (hp : EqOn p p' O) {x : X} (hx : x ∈ O) (i : Fin n) (b : Bool) :
    A.phaseMate p i b x = A.phaseMate p' i b x := by
  rw [phaseMate, phaseMate, hp hx]

include hO in
private theorem pairedBlocks_congr {p p' : X → Fin n → Bool}
    (hp : EqOn p p' O) {x : X} (hx : x ∈ O) (i j : Fin n) (S : Set X) :
    x ∈ A.pairedBlocks p i j S ↔ x ∈ A.pairedBlocks p' i j S := by
  unfold pairedBlocks
  have hi := A.phaseMate_congr hp hx i true
  have hj := A.phaseMate_congr hp hx j false
  have hij := A.phaseMate_congr hp (A.mate_mem_of_mem (p := p) hO hx j false) i true
  simp only [mem_setOf_eq]
  rw [hij, hi, hj]

include hO in
private theorem shellToggle_congr {p p' q q' : X → Fin n → Bool}
    (hp : EqOn p p' O) (hq : EqOn q q' O) (i j : Fin n) (S : Set X) :
    EqOn (A.shellToggle p q i j S) (A.shellToggle p' q' i j S) O := by
  intro x hx
  unfold shellToggle
  rw [A.pairedBlocks_congr hO hp hx i j, hp hx, hq hx]

include hO in
private theorem switchedColor_congr {p p' : X → Fin n → Bool} (hp : EqOn p p' O)
    {τ τ' : X → Bool} (hτ : EqOn τ τ' O) (i j : Fin n) :
    EqOn (A.switchedColor p i j τ) (A.switchedColor p' i j τ') O := by
  intro x hx
  have hmate := A.phaseMate_congr hp hx i false
  have hτmate := (hτ (A.mate_mem_of_mem (p := p) hO hx i false)).trans (congrArg τ' hmate)
  funext e
  simp only [switchedColor, phaseColor, toggledPhase, portBit, flipAt, hτmate, hp hx, hτ hx]
  rfl

include hO in
theorem interpolate_congr (hn : 2 ≤ n) (S : Set X) {p p' q q' : X → Fin n → Bool}
    (hp : EqOn p p' O) (hq : EqOn q q' O) (m : ℕ) :
    EqOn (A.interpolate hn S p q m) (A.interpolate hn S p' q' m) O := by
  induction m with
  | zero =>
    intro x hx
    funext e
    exact congrArg (fun z : Fin n → Bool => phaseColor (fun _ : Unit => z) () e) (hp hx)
  | succ m ih =>
    intro x hx
    by_cases hm : m < n
    · by_cases hmem : x ∈ A.vicinity (5*m) S
      · simpa only [interpolate,dif_pos hm,if_pos hmem] using ih hx
      · have hprefix : EqOn (prefixPhase p q m) (prefixPhase p' q' m) O := by
          intro y hy
          funext k
          simp only [prefixPhase, hp hy, hq hy]
        simp only [interpolate,dif_pos hm,if_neg hmem, switchShell]
        apply A.switchedColor_congr hO hprefix
          (A.shellToggle_congr hO hprefix hq _ _ _) _ _ hx
    · simpa only [interpolate,dif_neg hm] using ih hx

end Locality

end BorelGraphMission.FreeBorelIntegerAction
end

/- From BorelGraphMission.EdgeGridPhase. -/

section
/-! Coordinate parity relative to a chosen point in a free integer orbit. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] {n : ℕ} (A : FreeBorelIntegerAction n X)

def orbitRelation (x y : X) : Prop :=
  ∃ a : Fin n → ℤ, A.act a x = y

theorem orbitRelation_refl (x : X) : A.orbitRelation x x := ⟨0,A.zero_act x⟩

theorem orbitRelation_symm {x y : X} (h : A.orbitRelation x y) : A.orbitRelation y x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨-a,A.act_neg_left a x⟩

theorem orbitRelation_trans {x y z : X} (hx : A.orbitRelation x y) (hy : A.orbitRelation y z) :
    A.orbitRelation x z := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨b+a,A.add_act b a x⟩

def orbitSetoid : Setoid X where
  r := A.orbitRelation
  iseqv := ⟨A.orbitRelation_refl, A.orbitRelation_symm,A.orbitRelation_trans⟩

noncomputable def position (base x : X) : Fin n → ℤ :=
  if h : A.orbitRelation base x then h.choose else 0

theorem act_position {base x : X} (h : A.orbitRelation base x) :
    A.act (A.position base x) base = x := by
  unfold position
  rw [dif_pos h]
  exact h.choose_spec

theorem position_eq {base x : X} {a : Fin n → ℤ} (h : A.act a base = x) :
    A.position base x = a :=
  A.act_free_injective base ((A.act_position ⟨a,h⟩).trans h.symm)

theorem position_step {base x : X} (h : A.orbitRelation base x) (i : Fin n) (s : Bool) :
    A.position base (A.step i s x) = signedBasis i s + A.position base x := by
  apply A.position_eq
  rw [A.add_act, A.act_position h]
  rfl

theorem orbitClosed {base x : X} (hx : A.orbitRelation base x) (i : Fin n) (s : Bool) :
    A.orbitRelation base (A.step i s x) :=
  A.orbitRelation_trans hx ⟨_,rfl⟩

noncomputable def localPhase (base x : X) (j : Fin n) : Bool :=
  decide (((A.position base x) j) % 2 = 1)

private theorem parity_increment (a : ℤ) (h : Int.natAbs a = 1) (b : ℤ) :
    decide ((a+b) % 2 = 1) = !(decide (b % 2 = 1)) := by
  by_cases hb : b % 2 = 1
  · have hm : (a+b) % 2 ≠ 1 := by omega
    simp [hb,hm]
  · have hm : (a+b) % 2 = 1 := by omega
    simp [hb,hm]

theorem localPhase_step {base x : X} (hx : A.orbitRelation base x) (i : Fin n) (s : Bool)
    (k : Fin n) : A.localPhase base (A.step i s x) k =
      if k = i then !A.localPhase base x k else A.localPhase base x k := by
  unfold localPhase
  rw [A.position_step hx]
  change decide ((signedBasis i s k + A.position base x k) % 2 = 1) = _
  by_cases h : k = i
  · rw [if_pos h]
    apply parity_increment
    subst k
    cases s <;> simp [signedBasis,integerBasisVector]
  · rw [if_neg h]
    have hz : signedBasis i s k = 0 := by cases s <;> simp [signedBasis,integerBasisVector,h]
    rw [hz,zero_add]

private noncomputable def reference (base x : X) : X :=
  if A.orbitRelation base x then base else (Quotient.mk A.orbitSetoid x).out

private theorem reference_orbit (base x : X) : A.orbitRelation (A.reference base x) x := by
  unfold reference
  split_ifs with h
  · exact h
  · exact Quotient.exact (Quotient.out_eq (Quotient.mk A.orbitSetoid x))

private theorem reference_step (base x : X) (i : Fin n) (s : Bool) :
    A.reference base (A.step i s x) = A.reference base x := by
  have he : A.orbitRelation base (A.step i s x) ↔ A.orbitRelation base x :=
    ⟨fun h => A.orbitRelation_trans h (A.orbitRelation_symm ⟨_,rfl⟩),
      fun h => A.orbitClosed h _ _⟩
  have hm : Quotient.mk A.orbitSetoid (A.step i s x) = Quotient.mk A.orbitSetoid x :=
    Quotient.sound (A.orbitRelation_symm ⟨_,rfl⟩)
  simp [reference,he,hm]

noncomputable def globalPhase (base : X) (x : X) : Fin n → Bool :=
  A.localPhase (A.reference base x) x

theorem globalPhase_alternating (base : X) : A.IsAlternatingPhase (A.globalPhase base) := by
  intro x i s k
  unfold globalPhase
  rw [A.reference_step]
  exact A.localPhase_step (A.reference_orbit base x) i s k

theorem globalPhase_eq_local {base x : X} (hx : A.orbitRelation base x) :
    A.globalPhase base x = A.localPhase base x := by
  rw [globalPhase,reference,if_pos hx]

variable [StandardBorelSpace X]

theorem orbitRelation_measurable :
    MeasurableSet {p : X × X | A.orbitRelation p.1 p.2} := by
  change MeasurableSet {p : X × X | ∃ a : Fin n → ℤ, A.act a p.1 = p.2}
  simpa only [Set.setOf_exists] using MeasurableSet.iUnion fun a =>
    measurableSet_eq_fun ((A.measurable_act a).comp measurable_fst) measurable_snd

theorem position_measurable : Measurable (fun p : X × X => A.position p.1 p.2) := by
  apply measurable_to_countable'
  intro z
  have he :
      (fun p : X × X => A.position p.1 p.2) ⁻¹' {z} =
      {p : X × X | A.act z p.1 = p.2} ∪
        ({p : X × X | A.orbitRelation p.1 p.2}ᶜ ∩ {p : X × X | (0 : Fin n → ℤ) = z}) := by
    ext p
    constructor
    · intro h
      change A.position p.1 p.2 = z at h
      by_cases hp : A.orbitRelation p.1 p.2
      · exact .inl (h ▸ A.act_position hp)
      · exact .inr ⟨hp,(dif_neg hp).symm.trans h⟩
    · rintro (h | ⟨hn,hz⟩)
      · exact A.position_eq h
      · exact (dif_neg hn).trans hz
  rw [he]
  exact (measurableSet_eq_fun ((A.measurable_act z).comp measurable_fst) measurable_snd).union
    (A.orbitRelation_measurable.compl.inter (MeasurableSet.const _))

theorem localPhase_measurable : Measurable (fun p : X × X => A.localPhase p.1 p.2) :=
  (measurable_of_countable (fun a : Fin n → ℤ => fun j => decide (a j % 2 = 1))).comp
    A.position_measurable

end BorelGraphMission.FreeBorelIntegerAction
end

/- From BorelGraphMission.EdgeWeilacher. -/

section
/-! The standard-generator case of Weilacher's edge-coloring theorem. -/

namespace BorelGraphMission.FreeBorelIntegerAction

open Function Set
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {n : ℕ} (A : FreeBorelIntegerAction n X)

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem prefixPhase_full (p q : X → Fin n → Bool) : prefixPhase p q n = q := by
  funext x i
  exact if_pos i.isLt

theorem exists_measurable_portColoring (hn : 2 ≤ n) :
    ∃ c : X → Port n → Port n, Measurable c ∧ A.ValidPortColoring c := by
  let N := 5*n+2
  let R := 2*N+1
  obtain ⟨S,hSm,hS,hT⟩ := A.grid_asymptotic_separation R
  let T : Set X := Sᶜ
  let U := A.vicinity 1 S
  have hUm : MeasurableSet U := A.vicinity_measurable 1 hSm
  let inner := A.anchor (show 2*N ≤ R by dsimp [R]; omega) hS
  let outer := A.anchor (N := 0) (show 2*0 ≤ R by omega) hT
  have him : Measurable inner := A.anchor_measurable _ hSm hS
  have hom : Measurable outer := A.anchor_measurable _ hSm.compl hT
  have hiOrb (x : X) : A.orbitRelation (inner x) x := A.anchor_orbit _ hS x
  have hoOrb (x : X) : A.orbitRelation (outer x) x := A.anchor_orbit _ hT x
  let c (x : X) := A.interpolate hn U (A.globalPhase (inner x)) (A.globalPhase (outer x)) n x
  have phaseProperties (a b : X) :=
    A.interpolate_properties hn U (A.globalPhase_alternating a) (A.globalPhase_alternating b) n le_rfl
  have hcm : Measurable c := by
    let localColor (x : X) := A.interpolate hn U (A.localPhase (inner x)) (A.localPhase (outer x)) n x
    have hc : c = localColor := by
      funext x
      let O : Set X := {y | A.orbitRelation x y}
      have hO : ∀ y ∈ O, ∀ i s, A.step i s y ∈ O := fun _ hy i s => A.orbitClosed hy i s
      have hp : EqOn (A.globalPhase (inner x)) (A.localPhase (inner x)) O :=
        fun _ hy => A.globalPhase_eq_local (A.orbitRelation_trans (hiOrb x) hy)
      have hq : EqOn (A.globalPhase (outer x)) (A.localPhase (outer x)) O :=
        fun _ hy => A.globalPhase_eq_local (A.orbitRelation_trans (hoOrb x) hy)
      exact A.interpolate_congr hO hn U hp hq n (A.orbitRelation_refl x)
    rw [hc]
    have hp : Measurable (fun z : (X × X) × X => A.localPhase z.1.1 z.2) :=
      A.localPhase_measurable.comp (measurable_fst.fst.prodMk measurable_snd)
    have hq : Measurable (fun z : (X × X) × X => A.localPhase z.1.2 z.2) :=
      A.localPhase_measurable.comp (measurable_fst.snd.prodMk measurable_snd)
    have hm := A.interpolate_measurable_param (p := fun z : X × X => A.localPhase z.1)
      (q := fun z : X × X => A.localPhase z.2) hn hUm hp hq n
    exact hm.comp ((him.prodMk hom).prodMk measurable_id)
  refine ⟨c,hcm,fun x => (phaseProperties (inner x) (outer x)).1.1 x,?_⟩
  intro x i s
  let y := A.step i s x
  have hxy : A.Within 1 x y := A.step_within _ _ _
  change c x (i,s) = c y (i,!s)
  have hip {x y : X} (hx : x ∈ A.vicinity N S) (hy : y ∈ A.vicinity N S)
      (hxy : A.Within 1 x y) : inner x = inner y :=
    A.anchor_congr_near _ (by rfl) hS hx hy hxy
  have hop {x y : X} (hx : x ∈ T) (hy : y ∈ T) (hxy : A.Within 1 x y) :
      outer x = outer y :=
    A.anchor_congr_near _ (by dsimp [R]; omega) hT
      (A.subset_vicinity 0 T hx) (A.subset_vicinity 0 T hy) hxy
  have hInner x (hx : x ∈ U) : c x = phaseColor (A.globalPhase (inner x)) x :=
    (phaseProperties (inner x) (outer x)).2.1 x hx
  have hOuter x (hx : x ∉ A.vicinity (5*n) U) :
      c x = phaseColor (A.globalPhase (outer x)) x := by
    simpa only [prefixPhase_full] using (phaseProperties (inner x) (outer x)).2.2 x hx
  have hUsub : U ⊆ A.vicinity N S := A.vicinity_mono (by dsimp [N]; omega) Subset.rfl
  have hNearOuter {x y : X} (hx : x ∉ A.vicinity N S) (hxy : A.Within 1 x y) :
      y ∉ A.vicinity (5*n) U := by
    intro hy
    obtain ⟨z,hz,hzy⟩ := A.vicinity_vicinity_subset 1 (5*n) S hy
    exact hx ⟨z,hz,A.within_mono (by dsimp [N]; omega)
      (A.within_add hzy (A.within_symm hxy))⟩
  by_cases hs : x ∈ S ∨ y ∈ S
  · have hUx : x ∈ U := hs.elim (fun hx => A.subset_vicinity 1 S hx) fun hy =>
      ⟨y,hy,A.within_symm hxy⟩
    have hUy : y ∈ U := hs.elim (fun hx => ⟨x,hx,hxy⟩) (fun hy => A.subset_vicinity 1 S hy)
    rw [hInner x hUx,hInner y hUy, ← hip (hUsub hUx) (hUsub hUy) hxy]
    exact (A.phaseColor_valid (A.globalPhase_alternating (inner x))).2 x i s
  · have htX : x ∈ T := fun h => hs (.inl h)
    have htY : y ∈ T := fun h => hs (.inr h)
    have ho := hop htX htY hxy
    by_cases h : x ∈ A.vicinity N S ∧ y ∈ A.vicinity N S
    · have hi := hip h.1 h.2 hxy
      change A.interpolate hn U (A.globalPhase (inner x)) (A.globalPhase (outer x)) n x (i,s) =
        A.interpolate hn U (A.globalPhase (inner y)) (A.globalPhase (outer y)) n y (i,!s)
      rw [← hi, ← ho]
      exact (phaseProperties (inner x) (outer x)).1.2 x i s
    · have hxny : x ∉ A.vicinity (5*n) U ∧ y ∉ A.vicinity (5*n) U := by
        by_cases hx : x ∈ A.vicinity N S
        · have hy : y ∉ A.vicinity N S := fun hy => h ⟨hx,hy⟩
          exact ⟨hNearOuter hy (A.within_symm hxy), hNearOuter hy (A.within_refl 1 y)⟩
        · exact ⟨hNearOuter hx (A.within_refl 1 x), hNearOuter hx hxy⟩
      rw [hOuter x hxny.1, hOuter y hxny.2, ← ho]
      exact (A.phaseColor_valid (A.globalPhase_alternating (outer x))).2 x i s

private theorem signedBasis_inj :
    Injective (fun e : Port n => signedBasis e.1 e.2) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have hi : i = j := by
    by_contra hn
    have he := congrFun h i
    change signedBasis i s i = signedBasis j t i at he
    cases s <;> cases t <;> simp [signedBasis,integerBasisVector,hn] at he
  subst j
  have he := congrFun h i
  change signedBasis i s i = signedBasis i t i at he
  cases s <;> cases t
  · rfl
  · simp [signedBasis,integerBasisVector] at he
  · simp [signedBasis,integerBasisVector] at he
  · rfl

private abbrev GridDigraph := mapDigraph (fun j : Fin n => A.act (integerBasisVector j))

omit [StandardBorelSpace X] in
private theorem hasPort (e : OrderedEdge A.GridDigraph) :
    ∃ p : Port n, A.step p.1 p.2 e.val.1 = e.val.2 := by
  rcases e.property with ⟨_,i,hi⟩ | ⟨_,i,hi⟩
  · exact ⟨(i,true),hi⟩
  · refine ⟨(i,false), ?_⟩
    change A.act (-integerBasisVector i) e.val.1 = e.val.2
    rw [← hi,A.act_neg_left]

private noncomputable def edgePort (e : OrderedEdge A.GridDigraph) : Port n :=
  (A.hasPort e).choose

omit [StandardBorelSpace X] in
private theorem edgePort_spec (e : OrderedEdge A.GridDigraph) :
    A.step (A.edgePort e).1 (A.edgePort e).2 e.val.1 = e.val.2 :=
  (A.hasPort e).choose_spec

private theorem edgePort_unique (e : OrderedEdge A.GridDigraph) (p : Port n)
    (hp : A.step p.1 p.2 e.val.1 = e.val.2) : A.edgePort e = p :=
  signedBasis_inj (A.act_free_injective e.val.1 ((A.edgePort_spec e).trans hp.symm))

private theorem edgePort_measurable : Measurable A.edgePort := by
  apply measurable_to_countable'
  intro p
  have he : A.edgePort ⁻¹' {p} = {e | A.step p.1 p.2 e.val.1 = e.val.2} := by
    ext e
    change A.edgePort e = p ↔ A.step p.1 p.2 e.val.1 = e.val.2
    exact ⟨fun h => h ▸ A.edgePort_spec e, A.edgePort_unique e p⟩
  rw [he]
  have hm : Measurable (Subtype.val : OrderedEdge A.GridDigraph → X × X) := measurable_subtype_coe
  exact measurableSet_eq_fun ((A.measurable_act (signedBasis p.1 p.2)).comp hm.fst) hm.snd

theorem hasBorelEdgeColoring_of_portColoring (c : X → Port n → Port n)
    (hm : Measurable c) (hc : A.ValidPortColoring c) : HasBorelEdgeColoring A.GridDigraph (2*n) := by
  let g (e : OrderedEdge A.GridDigraph) := c e.val.1 (A.edgePort e)
  have hme : Measurable (Subtype.val : OrderedEdge A.GridDigraph → X × X) := measurable_subtype_coe
  have hgm : Measurable g :=
    (measurable_of_countable (fun f : (Port n → Port n) × Port n => f.1 f.2)).comp
      ((hm.comp hme.fst).prodMk A.edgePort_measurable)
  let toFin : Port n ≃ Fin (2*n) := Fintype.equivFinOfCardEq (by simp [Port,Nat.mul_comm])
  refine ⟨toFin ∘ g, (measurable_of_countable toFin).comp hgm, ?_, ?_⟩
  · intro e
    apply congrArg toFin
    let p := A.edgePort e
    have hp := A.edgePort_spec e
    have hswap : A.edgePort (orderedEdgeSwap A.GridDigraph e) = (p.1,!p.2) := by
      apply A.edgePort_unique
      change A.step p.1 (!p.2) e.val.2 = e.val.1
      rw [← hp,A.step_step_not]
    change c e.val.2 (A.edgePort (orderedEdgeSwap A.GridDigraph e)) = c e.val.1 p
    rw [hswap, ← hp]
    exact (hc.2 e.val.1 p.1 p.2).symm
  · intro x y z hxy hxz hyz he
    let e : OrderedEdge A.GridDigraph := ⟨(x,y),hxy⟩
    let e' : OrderedEdge A.GridDigraph := ⟨(x,z),hxz⟩
    have hh : c x (A.edgePort e) = c x (A.edgePort e') := toFin.injective he
    have hp := hc.1 x hh
    have h₁ := A.edgePort_spec e
    rw [hp] at h₁
    exact hyz (h₁.symm.trans (A.edgePort_spec e'))

end FreeBorelIntegerAction

universe u

end BorelGraphMission
end

open BorelGraphMission

universe u

theorem solution {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (n : ℕ) (hn : 2 ≤ n) (A : FreeBorelIntegerAction n X) :
    HasBorelEdgeColoring (mapDigraph (fun i : Fin n => A.act (integerBasisVector i))) (2 * n) := by
  obtain ⟨c, hm, hc⟩ := A.exists_measurable_portColoring hn
  exact A.hasBorelEdgeColoring_of_portColoring c hm hc

#print axioms solution

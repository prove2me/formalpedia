-- Prove2me | solution 1 for HypersmoothCounterexamples.Comparisons.missingPlaneReduction
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-11-27T16:24:00.524101+00:00
-- url     : https://prove2.me/submissions/4e55abf9-45ee-4b15-9789-8cb6774de8f3

import Definitions.hex_10.hex_77.Def_Hypersmooth20261125
import Definitions.hex_4c.hex_b3.Def_QuadrantResidual20261127
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Int.LeastGreatest
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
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

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsHyperplane
section
                                       
                                                   
                                                  

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

def integralNormalMap {d : ℕ} (L : Fin d → ℤ) : (Fin d → ℤ) →ₗ[ℤ] ℤ where
  toFun := NormalValue L
  map_add' := normalValue_add L
  map_smul' k x := normalValue_mul L x k

theorem integralNormalMap_single {d : ℕ} (L : Fin d → ℤ) (i : Fin d) :
    integralNormalMap L (Pi.single i 1) = L i := by
  classical
  change ∑ j, L j * (Pi.single i (1 : ℤ) : Fin d → ℤ) j = L i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem integralNormal_ker_finrank {d : ℕ} {L : Fin d → ℤ} (hL : TwoSidedNormal L) :
    Module.finrank ℤ (integralNormalMap L).ker = d - 1 := by
  let f := integralNormalMap L
  letI : Module.Finite ℤ (Fin d → ℤ) := Module.Finite.of_basis (Pi.basisFun ℤ (Fin d))
  letI : Module.Finite ℤ f.ker := Module.Finite.of_fg (IsNoetherian.noetherian f.ker)
  letI : Module.Finite ℤ f.range := Module.Finite.of_surjective f.rangeRestrict (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  have hnontr : f.range ≠ ⊥ := by
    obtain ⟨i, hi⟩ := hL.1
    intro h
    have hmem : f (Pi.single i 1) ∈ f.range := ⟨_, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    rw [show f (Pi.single i 1) = L i from integralNormalMap_single L i] at hmem
    omega
  letI : Nontrivial f.range := Submodule.nontrivial_iff_ne_bot.mpr hnontr
  have hrPos : 0 < Module.finrank ℤ f.range := Module.finrank_pos
  have hrLe : Module.finrank ℤ f.range ≤ 1 := by
    rw [← Module.finrank_self ℤ]
    exact LinearMap.finrank_le_finrank_of_injective (f := f.range.subtype) Subtype.val_injective
  have eq := congrArg Cardinal.toNat f.rank_range_add_rank_ker
  rw [Cardinal.toNat_add (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _)] at eq
  change Module.finrank ℤ f.range + Module.finrank ℤ f.ker =
    Module.finrank ℤ (Fin d → ℤ) at eq
  rw [Module.finrank_fin_fun] at eq
  change Module.finrank ℤ f.ker = d - 1
  omega

theorem additiveMap_integralSite_sum {r : ℕ} {G : Type*} [AddCommMonoid G]
    (e : (Fin r → ℤ) →+ G) (q : Quadrant r) :
    e (integralSite q) = ∑ j, q j • e (Pi.single j 1) := by
  classical
  have he : integralSite q = ∑ j : Fin r, q j • Pi.single j (1 : ℤ) := by
    conv_lhs => rw [← Finset.univ_sum_single (integralSite q)]
    congr 1
    funext j v
    by_cases hv : v = j
    · subst v
      simp [integralSite]
    · simp [hv]
  conv_lhs => rw [he]
  rw [map_sum]
  simp only [map_nsmul]

/-- The positive orthant in the kernel of a mixed-sign form contains a full integral basis. -/
theorem exists_positive_hyperplane_basis {d : ℕ} {L : Fin d → ℤ} (hL : TwoSidedNormal L) :
    ∃ e : (Fin (d - 1) → ℤ) ≃+ (integralNormalMap L).ker,
      ∀ j i, 0 < (e (Pi.single j 1)).val i := by
  classical
  let K := (integralNormalMap L).ker
  obtain ⟨r, b⟩ := K.basisOfPid (Pi.basisFun ℤ (Fin d))
  have hr : r = d - 1 := by
    have h := Module.finrank_eq_card_basis b
    change Module.finrank ℤ (integralNormalMap L).ker = Fintype.card (Fin r) at h
    rw [integralNormal_ker_finrank hL, Fintype.card_fin] at h
    exact h.symm
  subst r
  let b₀ : (Fin (d - 1) → ℤ) ≃+ K := b.equivFun.symm.toAddEquiv
  obtain ⟨p, hp, hpKer⟩ := twoSidedNormal_positive_ray hL
  let w : K := ⟨integralSite p, hpKer⟩
  have hw : b₀.symm w ≠ 0 := by
    intro h
    have hwzero : w = 0 := b₀.symm.injective (h.trans b₀.symm.map_zero.symm)
    obtain ⟨i, _⟩ := hL.1
    have hi := congrArg (fun z : K => z.val i) hwzero
    change (p i : ℤ) = 0 at hi
    have := hp i
    omega
  obtain ⟨e, j₀, k, hk, he⟩ := exists_lattice_basis_axis (b₀.symm w) hw
  let e₀ := e.trans b₀
  have hew : w = k • e₀ (Pi.single j₀ 1) := by
    have h := congrArg b₀ he
    simpa only [AddEquiv.apply_symm_apply, map_nsmul, e₀, AddEquiv.trans_apply] using h
  have hpos (i : Fin d) : 0 < (e₀ (Pi.single j₀ 1)).val i := by
    have h := congrArg (fun z : K => z.val i) hew
    change (p i : ℤ) = (k : ℤ) * (e₀ (Pi.single j₀ 1)).val i at h
    have hpi : (0 : ℤ) < (p i : ℤ) := by exact_mod_cast hp i
    have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    by_contra! hi
    have := mul_nonpos_of_nonneg_of_nonpos hk'.le hi
    omega
  let sizes (ji : Fin (d - 1) × Fin d) : ℕ := ((e₀ (Pi.single ji.1 1)).val ji.2).natAbs
  let C := Finset.univ.sup sizes + 1
  let f := (latticeShearEquiv j₀ C).trans e₀
  refine ⟨f, ?_⟩
  intro j i
  by_cases h : j = j₀
  · subst j
    simpa only [f, AddEquiv.trans_apply, latticeShearEquiv_single_same] using hpos i
  · change 0 < (e₀ (latticeShearEquiv j₀ C (Pi.single j 1))).val i
    rw [latticeShearEquiv_single_other _ _ _ h, map_add, map_zsmul]
    change 0 < (e₀ (Pi.single j 1)).val i + (C : ℤ) * (e₀ (Pi.single j₀ 1)).val i
    have hsize : sizes (j, i) ≤ (Finset.univ : Finset (Fin (d - 1) × Fin d)).sup sizes :=
      Finset.le_sup (f := sizes) (Finset.mem_univ (j, i))
    have ha : ((e₀ (Pi.single j 1)).val i).natAbs < C := Nat.lt_succ_of_le hsize
    have hterm : (C : ℤ) ≤ (C : ℤ) * (e₀ (Pi.single j₀ 1)).val i := by
      have hi := hpos i
      calc
        (C : ℤ) = (C : ℤ) * 1 := (mul_one _).symm
        _ ≤ (C : ℤ) * (e₀ (Pi.single j₀ 1)).val i :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsHyperplane

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMarkedSelection
section
                                       
                                        

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- The marks of two matching states agree at all sufficiently deep matching sites. -/
def LateMarkCorrespondence {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (S : Set X) (M : X → Quadrant d → Prop) : Prop :=
  ∀ (x y : S) (a b : Quadrant d), a +ᵥ x.val = b +ᵥ y.val →
    ∃ n : ℕ, ∀ u : Quadrant d, (∀ i, n ≤ u i) → (M x.val (a + u) ↔ M y.val (b + u))

theorem lex_site_add_lt_iff {d : ℕ} (a u v : Quadrant d) :
    toLex (a + u) < toLex (a + v) ↔ toLex u < toLex v := by
  change (∃ i, (∀ j, j < i → a j + u j = a j + v j) ∧ a i + u i < a i + v i) ↔
    (∃ i, (∀ j, j < i → u j = v j) ∧ u i < v i)
  constructor
  · rintro ⟨i, h, hi⟩
    exact ⟨i, fun j hj => Nat.add_left_cancel (h j hj), Nat.add_lt_add_iff_left.mp hi⟩
  · rintro ⟨i, h, hi⟩
    exact ⟨i, fun j hj => congrArg (a j + ·) (h j hj), Nat.add_lt_add_iff_left.mpr hi⟩

theorem lex_site_add_le_iff {d : ℕ} (a u v : Quadrant d) :
    toLex (a + u) ≤ toLex (a + v) ↔ toLex u ≤ toLex v := by
  simp only [← not_lt]
  exact not_congr (lex_site_add_lt_iff a v u)

theorem markedThresholds_match {d r : ℕ} (Q : (Fin d → ℤ) →+ (Fin r → ℤ))
    (a b : Quadrant d) (α β : Quadrant r)
    (h : cropDifference α β = Q (cropDifference a b))
    (q : Quadrant r) (u : Quadrant d) :
    integralSite (q + α) ≤ Q (integralSite (a + u)) ↔
      integralSite (q + β) ≤ Q (integralSite (b + u)) := by
  rw [signedCrop_eq_sub, signedCrop_eq_sub, map_sub] at h
  simp only [integralSite_add, map_add]
  constructor <;> intro hle i
  all_goals
    have hi := congrFun h i
    have hp := hle i
    simp only [Pi.sub_apply] at hi
    simp only [Pi.add_apply] at hp ⊢
    omega

/-- The least candidate at each threshold gives a Borel common-future reduction. -/
theorem markedSelection_reduces {d r : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant d → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (Q : (Fin d → ℤ) →+ (Fin r → ℤ))
    (hEnough : ∀ (x : S) (q : Quadrant r), ∃ u : Quadrant d,
      M x.val u ∧ integralSite q ≤ Q (integralSite u))
    (hDepth : ∀ (x : S) (n : ℕ), ∃ m : ℕ, ∀ u : Quadrant d,
      M x.val u → (∀ j, (m : ℤ) ≤ Q (integralSite u) j) → ∀ i, n ≤ u i) :
    BorelReducible (fun x y : S => ActionRel (d := d) x.val y.val) (ShiftRel r Cantor) := by
  classical
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let candidate (x : S) (q : Quadrant r) (u : Quadrant d) :=
    M x.val u ∧ integralSite q ≤ Q (integralSite u)
  have candMeas (q : Quadrant r) (u : Quadrant d) :
      MeasurableSet {x : S | candidate x q u} :=
    ((hM u).preimage measurable_subtype_coe).inter (MeasurableSet.const _)
  let candidates (x : S) (q : Quadrant r) : Set (Lex (Quadrant d)) := {u | candidate x q (ofLex u)}
  have hnz (x : S) (q : Quadrant r) : (candidates x q).Nonempty := hEnough x q
  let selected (x : S) (q : Quadrant r) : Quadrant d :=
    ofLex (wellFounded_lt.min (candidates x q) (hnz x q))
  have selected_mem (x : S) (q : Quadrant r) : candidate x q (selected x q) :=
    wellFounded_lt.min_mem (candidates x q) (hnz x q)
  have selected_le (x : S) (q : Quadrant r) (u : Quadrant d) (hu : candidate x q u) :
      toLex (selected x q) ≤ toLex u := by
    apply le_of_not_gt
    exact wellFounded_lt.not_lt_min (candidates x q)
      (show toLex u ∈ candidates x q from hu)
  have selected_iff (x : S) (q : Quadrant r) (u : Quadrant d) :
      selected x q = u ↔ candidate x q u ∧
        ∀ v : Quadrant d, toLex v < toLex u → ¬ candidate x q v := by
    constructor
    · rintro rfl
      exact ⟨selected_mem x q, fun v hv hvc => not_lt_of_ge (selected_le x q v hvc) hv⟩
    · rintro ⟨hu, hv⟩
      apply le_antisymm (α := Lex (Quadrant d)) (selected_le x q u hu)
        (le_of_not_gt fun hs => hv (selected x q) hs (selected_mem x q))
  have selected_measure (q : Quadrant r) (u : Quadrant d) :
      MeasurableSet {x : S | selected x q = u} := by
    rw [show {x : S | selected x q = u} =
        {x | candidate x q u} ∩
          ⋂ v : Quadrant d, {x | toLex v < toLex u → ¬ candidate x q v} by
      ext x
      simpa only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter] using selected_iff x q u]
    refine (candMeas q u).inter (MeasurableSet.iInter fun v => ?_)
    by_cases hv : toLex v < toLex u
    · simpa only [hv, true_implies] using (candMeas q v).compl
    · simpa only [hv, false_implies] using (MeasurableSet.univ : MeasurableSet (Set.univ : Set S))
  let name (x : S) (q : Quadrant r) := code (selected x q +ᵥ x.val)
  have hname : Measurable name := by
    apply measurable_pi_lambda
    intro q B hB
    rw [show (fun x : S => name x q) ⁻¹' B =
        ⋃ u : Quadrant d, {x | selected x q = u} ∩
          (fun x : S => code (u +ᵥ x.val)) ⁻¹' B by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hx
        exact ⟨selected x q, rfl, hx⟩
      · rintro ⟨u, hu, hx⟩
        simpa only [name, hu] using hx]
    exact MeasurableSet.iUnion fun u =>
      (selected_measure q u).inter
        ((hcode.comp ((hT u).comp measurable_subtype_coe)) hB)
  refine ⟨name, hname, ?_⟩
  intro x y
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨n, hlate⟩ := hAgree x y a b hab
    obtain ⟨Na, hNa⟩ := exists_diagonal_bound a
    obtain ⟨Nb, hNb⟩ := exists_diagonal_bound b
    obtain ⟨ma, hma⟩ := hDepth x (Na + n)
    obtain ⟨mb, hmb⟩ := hDepth y (Nb + n)
    let z := Q (cropDifference a b)
    let k := periodDiagonal r (max ma mb)
    let α := periodPositivePart z + k
    let β := periodNegativePart z + k
    have hz : cropDifference α β = z := by
      simp [α, β, signedCrop_add, signedCrop_positive_negative]
    refine ⟨α, β, ?_⟩
    funext q
    have matchCand (w : Quadrant d) (hw : ∀ i, n ≤ w i) :
        candidate x (q + α) (a + w) ↔ candidate y (q + β) (b + w) :=
      and_congr (hlate w hw) (markedThresholds_match Q a b α β hz q w)
    have ux := selected_mem x (q + α)
    have uy := selected_mem y (q + β)
    have hux := hma _ ux.1 (fun j => by
      have hp := ux.2 j
      change ((q j + ((periodPositivePart z) j + max ma mb) : ℕ) : ℤ) ≤
        Q (integralSite (selected x (q + α))) j at hp
      omega)
    have huy := hmb _ uy.1 (fun j => by
      have hp := uy.2 j
      change ((q j + ((periodNegativePart z) j + max ma mb) : ℕ) : ℤ) ≤
        Q (integralSite (selected y (q + β))) j at hp
      omega)
    let u := selected x (q + α) - a
    let v := selected y (q + β) - b
    have hu (i : Fin d) : n ≤ u i := by
      change n ≤ selected x (q + α) i - a i
      have := hux i
      have := hNa i
      omega
    have hv (i : Fin d) : n ≤ v i := by
      change n ≤ selected y (q + β) i - b i
      have := huy i
      have := hNb i
      omega
    have hxu : a + u = selected x (q + α) := quadrant_add_sub_of_le (fun i =>
      (hNa i).trans (Nat.le_trans (Nat.le_add_right _ _) (hux i)))
    have hyv : b + v = selected y (q + β) := quadrant_add_sub_of_le (fun i =>
      (hNb i).trans (Nat.le_trans (Nat.le_add_right _ _) (huy i)))
    have hyu : candidate y (q + β) (b + u) := (matchCand u hu).mp (hxu.symm ▸ ux)
    have hxv : candidate x (q + α) (a + v) := (matchCand v hv).mpr (hyv.symm ▸ uy)
    have h₁ := selected_le x (q + α) (a + v) hxv
    have h₂ := selected_le y (q + β) (b + u) hyu
    rw [← hxu] at h₁
    rw [← hyv] at h₂
    have hvuLex : toLex v = toLex u :=
      le_antisymm ((lex_site_add_le_iff b v u).mp h₂) ((lex_site_add_le_iff a u v).mp h₁)
    have hvu : v = u := congrArg ofLex hvuLex
    change name x (q + α) = name y (q + β)
    apply congrArg code
    rw [← hxu, ← hyv, hvu, add_comm a u, add_comm b u, add_vadd, add_vadd, hab]
  · rintro ⟨a, b, hab⟩
    have he : name x a = name y b := by
      simpa only [forward, zero_add] using congrFun hab 0
    exact ⟨selected x a, selected y b, hinj he⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMarkedSelection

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

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMarkedBounds
section
                                             
                                     
                                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def siteNormal {d : ℕ} (L : Fin d → ℤ) (a : Quadrant d) : ℤ :=
  NormalValue L (integralSite a)

@[simp] theorem siteNormal_add {d : ℕ} (L : Fin d → ℤ) (a b : Quadrant d) :
    siteNormal L (a + b) = siteNormal L a + siteNormal L b := by
  rw [siteNormal, integralSite_add, normalValue_add]
  rfl

theorem isCofinal_late_congr {d : ℕ} {A B : Quadrant d → Prop}
    (a b : Quadrant d) (n : ℕ)
    (h : ∀ u : Quadrant d, (∀ i, n ≤ u i) → (A (a + u) ↔ B (b + u))) :
    IsCofinal A ↔ IsCofinal B := by
  refine (isCofinal_add_iff a A).symm.trans ((?_ : (IsCofinal fun u => A (a + u)) ↔ (IsCofinal fun u => B (b + u))).trans (isCofinal_add_iff b B))
  constructor <;> intro hc m
  · obtain ⟨u, hu, hA⟩ := hc (max n m)
    exact ⟨u, fun i => (le_max_right n m).trans (hu i),
      (h u fun i => (le_max_left n m).trans (hu i)).mp hA⟩
  · obtain ⟨u, hu, hB⟩ := hc (max n m)
    exact ⟨u, fun i => (le_max_right n m).trans (hu i),
      (h u fun i => (le_max_left n m).trans (hu i)).mpr hB⟩

theorem isCofinal_mono {d : ℕ} {A B : Quadrant d → Prop} (hA : IsCofinal A)
    (h : ∀ u, A u → B u) : IsCofinal B := by
  intro n
  obtain ⟨u, hu, hAu⟩ := hA n
  exact ⟨u, hu, h u hAu⟩

theorem not_isCofinal_iff {d : ℕ} (P : Quadrant d → Prop) :
    ¬ IsCofinal P ↔ ∃ n, ∀ u, (∀ i, n ≤ u i) → ¬ P u := by
  classical
  unfold IsCofinal
  simp only [not_forall, not_exists, not_and]

def MarksAbove {d : ℕ} {X : Type u} (M : X → Quadrant d → Prop)
    (L : Fin d → ℤ) (x : X) (m : ℤ) : Prop :=
  IsCofinal fun u => M x u ∧ m ≤ siteNormal L u

theorem marksAbove_down {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} {m n : ℤ} (hmn : m ≤ n) (h : MarksAbove M L x n) :
    MarksAbove M L x m :=
  isCofinal_mono h fun _ h => ⟨h.1, hmn.trans h.2⟩

theorem measurableSet_marksAbove {d : ℕ} {X : Type u} [MeasurableSpace X]
    {M : X → Quadrant d → Prop} (hM : ∀ u, MeasurableSet {x : X | M x u})
    (L : Fin d → ℤ) (m : ℤ) : MeasurableSet {x : X | MarksAbove M L x m} :=
  measurableSet_isCofinal fun u => (hM u).inter (MeasurableSet.const _)

theorem marksAbove_congr {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S : Set X} {M : X → Quadrant d → Prop} (hm : LateMarkCorrespondence S M)
    (L : Fin d → ℤ) (x y : S) (a b : Quadrant d) (he : a +ᵥ x.val = b +ᵥ y.val) (m : ℤ) :
    MarksAbove M L x.val m ↔ MarksAbove M L y.val (m - (siteNormal L a - siteNormal L b)) := by
  obtain ⟨n, hn⟩ := hm x y a b he
  apply isCofinal_late_congr a b n
  intro u hu
  refine and_congr (hn u hu) ?_
  rw [siteNormal_add, siteNormal_add]
  omega

def FiniteMarksLevel {d : ℕ} {X : Type u} (M : X → Quadrant d → Prop)
    (L : Fin d → ℤ) (x : X) (m : ℤ) : Prop :=
  MarksAbove M L x m ∧ ¬ MarksAbove M L x (m + 1)

theorem finiteMarksLevel_unique {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} {a b : ℤ}
    (ha : FiniteMarksLevel M L x a) (hb : FiniteMarksLevel M L x b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ha.2 (marksAbove_down (by omega) hb.1)
  · exact hb.2 (marksAbove_down (by omega) ha.1)

theorem finiteMarksLevel_exists {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} (habove : ∃ m, MarksAbove M L x m)
    (hbounded : ¬ ∀ m, MarksAbove M L x m) :
    ∃ m, FiniteMarksLevel M L x m := by
  classical
  obtain ⟨c, hc⟩ := not_forall.mp hbounded
  have bound (m : ℤ) (hm : MarksAbove M L x m) : m ≤ c := by
    by_contra! h
    exact hc (marksAbove_down h.le hm)
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd ⟨c, bound⟩ habove
  exact ⟨m, hm, fun h => by have := hmax _ h; omega⟩

theorem finiteMarksLevel_attains {d : ℕ} {X : Type u} {M : X → Quadrant d → Prop}
    {L : Fin d → ℤ} {x : X} {m : ℤ} (hm : FiniteMarksLevel M L x m) :
    ∃ u : Quadrant d, M x u ∧ siteNormal L u = m := by
  obtain ⟨n, hn⟩ := (not_isCofinal_iff _).mp hm.2
  obtain ⟨u, hu, hM, hLo⟩ := hm.1 n
  have hHi : ¬ m + 1 ≤ siteNormal L u := fun h => hn u hu ⟨hM, h⟩
  exact ⟨u, hM, by omega⟩

theorem finiteMarksLevel_congr {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S : Set X} {M : X → Quadrant d → Prop} (hm : LateMarkCorrespondence S M)
    (L : Fin d → ℤ) (x y : S) (a b : Quadrant d) (he : a +ᵥ x.val = b +ᵥ y.val) (m : ℤ) :
    FiniteMarksLevel M L x.val m ↔
      FiniteMarksLevel M L y.val (m - (siteNormal L a - siteNormal L b)) := by
  unfold FiniteMarksLevel
  rw [marksAbove_congr hm L x y a b he m, marksAbove_congr hm L x y a b he (m + 1)]
  rw [show (m + 1) - (siteNormal L a - siteNormal L b) = m - (siteNormal L a - siteNormal L b) + 1 by omega]

theorem lateMark_mono {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S T : Set X} (hTS : T ⊆ S) {M : X → Quadrant d → Prop}
    (h : LateMarkCorrespondence S M) : LateMarkCorrespondence T M :=
  fun x y a b he => h ⟨x.val, hTS x.property⟩ ⟨y.val, hTS y.property⟩ a b he

theorem lateMark_eventual_filter {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {S : Set X} {M : X → Quadrant d → Prop} (h : LateMarkCorrespondence S M)
    {P : Quadrant d → Prop}
    (hP : ∀ x : S, ∃ n, ∀ u : Quadrant d, (∀ i, n ≤ u i) → M x.val u → P u) :
    LateMarkCorrespondence S (fun x u => M x u ∧ P u) := by
  intro x y a b he
  obtain ⟨n, hn⟩ := h x y a b he
  obtain ⟨nx, hnx⟩ := hP x
  obtain ⟨ny, hny⟩ := hP y
  refine ⟨max (max n nx) ny, ?_⟩
  intro u hu
  have heq := hn u (fun i => by have := hu i; omega)
  have hx : ∀ i, nx ≤ (a + u) i := fun i => by
    have := hu i
    change nx ≤ a i + u i
    omega
  have hy : ∀ i, ny ≤ (b + u) i := fun i => by
    have := hu i
    change ny ≤ b i + u i
    omega
  exact ⟨fun h => ⟨heq.mp h.1, hny _ hy (heq.mp h.1)⟩,
    fun h => ⟨heq.mpr h.1, hnx _ hx (heq.mpr h.1)⟩⟩

theorem cofinal_eventual_filter {d : ℕ} {M P : Quadrant d → Prop} (h : IsCofinal M)
    (hP : ∃ n, ∀ u : Quadrant d, (∀ i, n ≤ u i) → M u → P u) :
    IsCofinal (fun u => M u ∧ P u) := by
  obtain ⟨n, hn⟩ := hP
  intro m
  obtain ⟨u, hu, hM⟩ := h (max n m)
  exact ⟨u, fun i => (le_max_right n m).trans (hu i), hM,
    hn u (fun i => (le_max_left n m).trans (hu i)) hM⟩

/-- Glue two invariant pieces into one shift using a constant binary tag in each letter. -/
theorem borelReducible_invariant_split {X : Type u} [MeasurableSpace X]
    (E : X → X → Prop) (S T : Set X) (hT : MeasurableSet T) (r : ℕ)
    (hInv : ∀ (x y : S), E x.val y.val → (x.val ∈ T ↔ y.val ∈ T))
    (hLeft : BorelReducible (fun x y : ↥(S ∩ T) => E x.val y.val) (ShiftRel r Cantor))
    (hRight : BorelReducible (fun x y : ↥(S ∩ Tᶜ) => E x.val y.val) (ShiftRel r Cantor)) :
    BorelReducible (fun x y : S => E x.val y.val) (ShiftRel r Cantor) := by
  classical
  obtain ⟨f, hf, hrel⟩ := hLeft
  obtain ⟨g, hg, hger⟩ := hRight
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated
      (Bool × Cantor × Quadrant r)
  let lhs := fun x : ↥(S ∩ T) => periodPad le_rfl code true (f x)
  let rhs := fun x : ↥(S ∩ Tᶜ) => periodPad le_rfl code false (g x)
  let h (x : S) := if p : x.val ∈ T then lhs ⟨x.val, x.property, p⟩
    else rhs ⟨x.val, x.property, p⟩
  have hL : Measurable lhs := (measurable_periodPad hcode true).comp hf
  have hR : Measurable rhs := (measurable_periodPad hcode false).comp hg
  refine ⟨h, ?_, ?_⟩
  · let T' : Set S := Subtype.val ⁻¹' T
    let f' (x : T') := lhs ⟨x.val.val, x.val.property, x.property⟩
    let g' (x : ↥(T'ᶜ)) := rhs ⟨x.val.val, x.val.property, x.property⟩
    have hf' : Measurable f' :=
      hL.comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hg' : Measurable g' :=
      hR.comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hT' : MeasurableSet T' := hT.preimage measurable_subtype_coe
    exact Measurable.dite hf' hg' hT'
  · intro x y
    by_cases hx : x.val ∈ T <;> by_cases hy : y.val ∈ T
    · simp only [h, dif_pos hx, dif_pos hy, lhs]
      exact (hrel ⟨x.val, x.property, hx⟩ ⟨y.val, y.property, hy⟩).trans
        (commonFuture_periodPad_same (hrs := le_rfl) hinj true _ _)
    · simp only [h, dif_pos hx, dif_neg hy, lhs, rhs]
      exact ⟨fun he => False.elim (hy ((hInv x y he).mp hx)),
        fun he => Bool.noConfusion (periodPad_tags_of_commonFuture hinj he)⟩
    · simp only [h, dif_neg hx, dif_pos hy, lhs, rhs]
      exact ⟨fun he => False.elim (hx ((hInv x y he).mpr hy)),
        fun he => Bool.noConfusion (periodPad_tags_of_commonFuture hinj he)⟩
    · simp only [h, dif_neg hx, dif_neg hy, rhs]
      exact (hger ⟨x.val, x.property, hx⟩ ⟨y.val, y.property, hy⟩).trans
        (commonFuture_periodPad_same (hrs := le_rfl) hinj false _ _)

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMarkedBounds

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMarkedFinite
section
                                        
                                          

set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

/-- Equal lags and enough physical depth let a short witness be padded. -/
theorem action_equal_of_signedCrop {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    {x y : X} {a b c e : Quadrant d} (h : a +ᵥ x = b +ᵥ y) (hac : a ≤ c)
    (hc : cropDifference c e = cropDifference a b) : c +ᵥ x = e +ᵥ y := by
  let v := c - a
  have hcv : a + v = c := quadrant_add_sub_of_le hac
  have he : b + v = e := by
    have hlag := (signedCrop_eq_iff_add _ _ _ _).mp hc
    apply add_left_cancel (a := a)
    calc
      a + (b + v) = a + v + b := by abel
      _ = c + b := by rw [hcv]
      _ = a + e := hlag
  rw [← hcv, ← he, add_comm a v, add_comm b v, add_vadd, add_vadd, h]

theorem positiveIntegralMap_natural {d r : ℕ}
    (V : (Fin r → ℤ) →+ (Fin d → ℤ))
    (hV : ∀ j i, 0 ≤ V (Pi.single j 1) i) :
    ∃ v : Quadrant r →+ Quadrant d, ∀ q, integralSite (v q) = V (integralSite q) := by
  have hpos (q : Quadrant r) : ∀ i, 0 ≤ V (integralSite q) i := by
    intro i
    rw [additiveMap_integralSite_sum, Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => nsmul_nonneg (hV j i) _
  let v (q : Quadrant r) := periodPositivePart (V (integralSite q))
  have he (q : Quadrant r) : integralSite (v q) = V (integralSite q) :=
    integralSite_positivePart_of_nonneg (hpos q)
  refine ⟨{ toFun := v, map_zero' := ?_, map_add' := ?_ }, he⟩
  · apply integralSite_injective d
    simp only [integralSite_zero, he, map_zero]
  · intro a b
    apply integralSite_injective d
    simp only [integralSite_add, he, map_add]

/-- A finite upper boundary yields a Borel affine origin for the positive kernel basis. -/
theorem finiteMarkedLevel_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant d) X]
    (hd : 2 ≤ d) (hT : ∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant d → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hm : LateMarkCorrespondence S M)
    (L : Fin d → ℤ) (hL : TwoSidedNormal L)
    (hFinite : ∀ x : S, ∃ m, FiniteMarksLevel M L x.val m) :
    BorelReducible (fun x y : S => ActionRel (d := d) x.val y.val) (ShiftRel (d - 1) Cantor) := by
  classical
  obtain ⟨e, he⟩ := exists_positive_hyperplane_basis hL
  let K := (integralNormalMap L).ker
  let V : (Fin (d - 1) → ℤ) →+ (Fin d → ℤ) := K.subtype.toAddMonoidHom.comp e.toAddMonoidHom
  obtain ⟨v, hv⟩ := positiveIntegralMap_natural V (fun j i => (he j i).le)
  let j₀ : Fin (d - 1) := ⟨0, by omega⟩
  let one : Quadrant (d - 1) := Pi.single j₀ (1 : ℕ)
  have hpos (i : Fin d) : 0 < v one i := by
    have h := congrFun (hv one) i
    change (v one i : ℤ) = (e (integralSite one)).val i at h
    rw [show integralSite one = Pi.single j₀ 1 from integralSite_single j₀] at h
    have hp : (0 : ℤ) < (v one i : ℤ) := by rw [h]; exact he j₀ i
    exact_mod_cast hp
  obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat (Quadrant d)
  let good (n : ℕ) (x : S) := M x.val (enumerate n) ∧
      FiniteMarksLevel M L x.val (siteNormal L (enumerate n))
  have hex (x : S) : ∃ n, good n x := by
    obtain ⟨m, hm⟩ := hFinite x
    obtain ⟨a, ha, hm'⟩ := finiteMarksLevel_attains hm
    obtain ⟨n, rfl⟩ := henumerate a
    exact ⟨n, ha, by simpa only [hm'] using hm⟩
  let anchor (x : S) := enumerate (Nat.find (hex x))
  have anchor_spec (x : S) : FiniteMarksLevel M L x.val (siteNormal L (anchor x)) :=
    (Nat.find_spec (hex x)).2
  have hgood (n : ℕ) : MeasurableSet {x : S | good n x} :=
    ((hM _).inter ((measurableSet_marksAbove hM L _).inter
      (measurableSet_marksAbove hM L _).compl)).preimage measurable_subtype_coe
  obtain ⟨code, hcode, hinj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let name (x : S) (q : Quadrant (d - 1)) := code ((anchor x + v q) +ᵥ x.val)
  have hname : Measurable name := by
    apply measurable_pi_lambda
    intro q
    refine Measurable.find
      (f := fun n (x : S) => code ((enumerate n + v q) +ᵥ x.val)) (p := good) ?_ hgood hex
    intro n
    exact hcode.comp ((hT (enumerate n + v q)).comp measurable_subtype_coe)
  refine ⟨name, hname, ?_⟩
  intro x y
  constructor
  · rintro ⟨a, b, hab⟩
    have levels : siteNormal L (anchor y) =
        siteNormal L (anchor x) - (siteNormal L a - siteNormal L b) :=
      finiteMarksLevel_unique (anchor_spec y)
        ((finiteMarksLevel_congr hm L x y a b hab _).mp (anchor_spec x))
    let diff := cropDifference a b - cropDifference (anchor x) (anchor y)
    have hdiff : diff ∈ K := by
      apply LinearMap.mem_ker.mpr
      change integralNormalMap L (cropDifference a b - cropDifference (anchor x) (anchor y)) = 0
      rw [signedCrop_eq_sub, signedCrop_eq_sub, map_sub, map_sub, map_sub]
      change (siteNormal L a - siteNormal L b) -
        (siteNormal L (anchor x) - siteNormal L (anchor y)) = 0
      omega
    let z := e.symm ⟨diff, hdiff⟩
    have hz : V z = diff := by
      change (e (e.symm ⟨diff, hdiff⟩)).val = diff
      rw [AddEquiv.apply_symm_apply]
    obtain ⟨n, hn⟩ := exists_diagonal_bound a
    let pad := n • one
    let α := periodPositivePart z + pad
    let β := periodNegativePart z + pad
    have hlag : cropDifference α β = z := by
      simp [α, β, signedCrop_add, signedCrop_positive_negative]
    have height (i : Fin d) : n ≤ v pad i := by
      change n ≤ v (n • one) i
      rw [map_nsmul]
      change n ≤ n * v one i
      exact Nat.le_mul_of_pos_right _ (hpos i)
    refine ⟨α, β, ?_⟩
    funext q
    change name x (q + α) = name y (q + β)
    apply congrArg code
    apply action_equal_of_signedCrop hab
    · intro i
      change a i ≤ (anchor x + v (q + α)) i
      rw [show q + α = q + periodPositivePart z + pad by rw [add_assoc], map_add]
      simp only [Pi.add_apply]
      have := hn i
      have := height i
      omega
    · rw [signedCrop_add]
      have hV (x y : Quadrant (d - 1)) :
          cropDifference (v x) (v y) = V (cropDifference x y) := by
        simp [signedCrop_eq_sub, hv, map_sub]
      rw [hV, signedCrop_add, signedCrop_same, zero_add, hlag, hz]
      change cropDifference (anchor x) (anchor y) +
        (cropDifference a b - cropDifference (anchor x) (anchor y)) = cropDifference a b
      abel
  · rintro ⟨a, b, hab⟩
    have hab' : name x a = name y b := by
      simpa only [forward, zero_add] using congrFun hab 0
    exact ⟨anchor x + v a, anchor y + v b, hinj hab'⟩

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMarkedFinite

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMarkedArithmetic
section
                                          

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

def normalDrop {d : ℕ} (i : Fin (d + 1)) :
    (Fin (d + 1) → ℤ) →+ (Fin d → ℤ) where
  toFun v t := v (i.succAbove t)
  map_zero' := rfl
  map_add' _ _ := rfl

def normalReplace {d : ℕ} (i j : Fin (d + 1)) (L : Fin (d + 1) → ℤ) :
    (Fin (d + 1) → ℤ) →+ (Fin d → ℤ) where
  toFun v t := if i.succAbove t = j then NormalValue L v else v (i.succAbove t)
  map_zero' := by
    funext t
    simp [NormalValue]
  map_add' a b := by
    funext t
    change (if i.succAbove t = j then NormalValue L (a + b) else (a + b) (i.succAbove t)) = _
    by_cases h : i.succAbove t = j
    · simp [h, normalValue_add, Pi.add_apply]
    · simp [h, Pi.add_apply]

theorem siteNormal_le_coordinate {d : ℕ} (L : Fin d → ℤ) (u : Quadrant d) (i : Fin d)
    (h : ∀ j, j ≠ i → L j ≤ 0) :
    siteNormal L u ≤ L i * (u i : ℤ) := by
  classical
  unfold siteNormal NormalValue
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have H : ∑ j ∈ Finset.univ.erase i, L j * integralSite u j ≤ 0 :=
    Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonpos_of_nonneg (h j (Finset.mem_erase.mp hj).1) (show (0 : ℤ) ≤ (u j : ℤ) from Int.natCast_nonneg _)
  change _ + L i * (u i : ℤ) ≤ _
  linarith

theorem siteNormal_neg {d : ℕ} (L : Fin d → ℤ) (u : Quadrant d) :
    siteNormal (-L) u = -siteNormal L u := by
  unfold siteNormal NormalValue
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem siteNormal_add_forms {d : ℕ} (L K : Fin d → ℤ) (u : Quadrant d) :
    siteNormal (L + K) u = siteNormal L u + siteNormal K u := by
  unfold siteNormal NormalValue
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem siteNormal_mul_depth {c : ℤ} (hc : 0 < c) {n u : ℕ}
    (hm : ((c.toNat * n : ℕ) : ℤ) ≤ c * (u : ℤ)) : n ≤ u := by
  push_cast at hm
  rw [Int.toNat_of_nonneg hc.le] at hm
  exact_mod_cast (le_of_mul_le_mul_left hm hc)

def lowerNormal {d : ℕ} (L : Fin d → ℤ) (i j : Fin d) (p : Fin d) : ℤ :=
  if p = j then -L j else if p ≠ i ∧ 0 < L p then -L p else 0

theorem lowerNormal_le_coordinate {d : ℕ} (L : Fin d → ℤ) (i j : Fin d) (u : Quadrant d) :
    siteNormal (lowerNormal L i j) u ≤ (-L j) * (u j : ℤ) := by
  have h := siteNormal_le_coordinate (lowerNormal L i j) u j (fun k hk => by
    simp only [lowerNormal, if_neg hk]
    split <;> omega)
  simpa only [lowerNormal, if_pos rfl] using h

theorem lowerNormal_lt_coordinate {d : ℕ} (L : Fin d → ℤ) (i j : Fin d)
    (hij : i ≠ j) (u : Quadrant d) (hu : 0 < siteNormal L u) :
    siteNormal (lowerNormal L i j) u < L i * (u i : ℤ) := by
  have h := siteNormal_le_coordinate (lowerNormal L i j + L) u i (fun k hk => by
    change lowerNormal L i j k + L k ≤ 0
    by_cases e : k = j
    · subst k
      simp [lowerNormal]
    · simp only [lowerNormal, if_neg e, hk, true_and]
      split <;> omega)
  rw [siteNormal_add_forms] at h
  change _ ≤ (lowerNormal L i j i + L i) * (u i : ℤ) at h
  simp only [lowerNormal, if_neg hij, ne_eq, not_true_eq_false, false_and, if_false,
    zero_add] at h
  omega

theorem positiveNormal_single_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant (d + 1)) X]
    (hT : ∀ a : Quadrant (d + 1), Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant (d + 1) → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (L : Fin (d + 1) → ℤ) (i j : Fin (d + 1)) (hi : 0 < L i) (hj : L j < 0)
    (hOne : ∀ k, k ≠ i → L k ≤ 0) (hCof : ∀ x : S, IsCofinal (M x.val))
    (hPos : ∀ (x : S) u, M x.val u → 0 < siteNormal L u) :
    BorelReducible (fun x y : S => ActionRel (d := d + 1) x.val y.val) (ShiftRel d Cantor) := by
  have hji : j ≠ i := fun e => by rw [e] at hj; omega
  apply markedSelection_reduces hT S M hM hAgree (normalDrop i)
  · intro x q
    obtain ⟨K, hK⟩ := exists_diagonal_bound q
    obtain ⟨u, hu, hm⟩ := hCof x K
    exact ⟨u, hm, fun t => by
      change (q t : ℤ) ≤ (u (i.succAbove t) : ℤ)
      exact_mod_cast (hK t).trans (hu (i.succAbove t))⟩
  · intro x n
    let m := max n ((L i).toNat * n)
    refine ⟨m, fun u hm hbound k => ?_⟩
    by_cases hki : k = i
    · subst k
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hji
      have hJ := hbound t
      change (m : ℤ) ≤ (u (i.succAbove t) : ℤ) at hJ
      rw [ht] at hJ
      have hProd : (u j : ℤ) ≤ (-L j) * (u j : ℤ) := by
        conv_lhs => rw [← one_mul (u j : ℤ)]
        exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
      have hRest : ∑ p ∈ Finset.univ.erase i, L p * (u p : ℤ) ≤ L j * (u j : ℤ) := by
        classical
        rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        have hsum : ∑ p ∈ (Finset.univ.erase i).erase j, L p * (u p : ℤ) ≤ 0 :=
          Finset.sum_nonpos fun p hp => mul_nonpos_of_nonpos_of_nonneg
            (hOne p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1) (by positivity)
        linarith
      have hpos := hPos x u hm
      change 0 < ∑ p, L p * (u p : ℤ) at hpos
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hpos
      have hI : (-L j) * (u j : ℤ) < L i * (u i : ℤ) := by
        simp only [neg_mul]
        omega
      apply siteNormal_mul_depth hi
      have hlow : (((L i).toNat * n : ℕ) : ℤ) ≤ (m : ℤ) := by
        exact_mod_cast (le_max_right n ((L i).toNat * n))
      omega
    · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hki
      have hK := hbound t
      change (m : ℤ) ≤ (u (i.succAbove t) : ℤ) at hK
      rw [ht] at hK
      have hmn : n ≤ m := le_max_left _ _
      omega

theorem positiveNormal_unbounded_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant (d + 1)) X]
    (hT : ∀ a : Quadrant (d + 1), Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant (d + 1) → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (L : Fin (d + 1) → ℤ) (i j : Fin (d + 1)) (hi : 0 < L i) (hj : L j < 0)
    (hPos : ∀ (x : S) u, M x.val u → 0 < siteNormal L u)
    (hUnbounded : ∀ (x : S) n, MarksAbove M (lowerNormal L i j) x.val n) :
    BorelReducible (fun x y : S => ActionRel (d := d + 1) x.val y.val) (ShiftRel d Cantor) := by
  have hij : i ≠ j := fun e => by rw [e] at hi; omega
  have hji := Ne.symm hij
  apply markedSelection_reduces hT S M hM hAgree (normalReplace i j (lowerNormal L i j))
  · intro x q
    obtain ⟨B, hB⟩ := exists_diagonal_bound q
    obtain ⟨u, hu, hm, hn⟩ := hUnbounded x (B : ℤ) B
    refine ⟨u, hm, fun t => ?_⟩
    change (q t : ℤ) ≤
      (if i.succAbove t = j then siteNormal (lowerNormal L i j) u else (u (i.succAbove t) : ℤ))
    have hcast : (q t : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB t
    split
    · exact hcast.trans hn
    · exact hcast.trans (by exact_mod_cast hu (i.succAbove t))
  · intro x n
    let m := max n (max ((L i).toNat * n) ((-L j).toNat * n))
    refine ⟨m, fun u hm hb k => ?_⟩
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hji
    have hq (s : Fin d) :
        (m : ℤ) ≤ (if i.succAbove s = j then siteNormal (lowerNormal L i j) u
          else (u (i.succAbove s) : ℤ)) := hb s
    have hnormal : (m : ℤ) ≤ siteNormal (lowerNormal L i j) u := by
      simpa only [ht, if_pos rfl] using hq t
    by_cases hki : k = i
    · subst k
      apply siteNormal_mul_depth hi
      have hlow : (((L i).toNat * n : ℕ) : ℤ) ≤ (m : ℤ) := by
        exact_mod_cast (le_max_left _ _).trans (le_max_right n _)
      exact hlow.trans (hnormal.trans (lowerNormal_lt_coordinate L i j hij u (hPos x u hm)).le)
    · by_cases hkj : k = j
      · subst k
        apply siteNormal_mul_depth (neg_pos.mpr hj)
        have hlow : (((-L j).toNat * n : ℕ) : ℤ) ≤ (m : ℤ) := by
          exact_mod_cast (le_max_right _ _).trans (le_max_right n _)
        exact hlow.trans (hnormal.trans (lowerNormal_le_coordinate L i j u))
      · obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hki
        have hOrd : (m : ℤ) ≤ (u k : ℤ) := by simpa only [hs, if_neg hkj] using hq s
        have hmn : n ≤ m := le_max_left _ _
        omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMarkedArithmetic

-- BEGIN COMPLETE MODULE ComparisonProof.PeriodsMissing
section
                                              

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons

universe u

def positiveNormalSupport {d : ℕ} (L : Fin d → ℤ) : Finset (Fin d) :=
  Finset.univ.filter fun i => 0 < L i

@[simp] theorem mem_positiveNormalSupport {d : ℕ} {L : Fin d → ℤ} {i : Fin d} :
    i ∈ positiveNormalSupport L ↔ 0 < L i := by
  simp [positiveNormalSupport]

/-- A mixed-sign positive marking admits a reduction after eliminating one coordinate. -/
theorem positiveNormal_reduces {d : ℕ} {X : Type u}
    [MeasurableSpace X] [StandardBorelSpace X] [AddAction (Quadrant (d + 1)) X]
    (hd : 2 ≤ d + 1)
    (hT : ∀ a : Quadrant (d + 1), Measurable (fun x : X => a +ᵥ x))
    (S : Set X) (M : X → Quadrant (d + 1) → Prop)
    (hM : ∀ u, MeasurableSet {x : X | M x u}) (hAgree : LateMarkCorrespondence S M)
    (L : Fin (d + 1) → ℤ) (hL : TwoSidedNormal L)
    (hCof : ∀ x : S, IsCofinal (M x.val))
    (hPos : ∀ (x : S) u, M x.val u → 0 < siteNormal L u) :
    BorelReducible (fun x y : S => ActionRel (d := d + 1) x.val y.val) (ShiftRel d Cantor) := by
  classical
  let E := ActionRel (d := d + 1) (X := X)
  generalize hr : (positiveNormalSupport L).card = r
  induction r using Nat.strong_induction_on generalizing S M L with
  | h r ih =>
    obtain ⟨i, hi⟩ := hL.1
    obtain ⟨j, hj⟩ := hL.2
    have hij : i ≠ j := fun e => by rw [e] at hi; omega
    by_cases hOne : ∀ k, k ≠ i → L k ≤ 0
    · exact positiveNormal_single_reduces hT S M hM hAgree L i j hi hj hOne hCof hPos
    · push Not at hOne
      obtain ⟨k, hki, hk⟩ := hOne
      have hkj : k ≠ j := fun e => by rw [e] at hk; omega
      let K := lowerNormal L i j
      have hKj : 0 < K j := by simpa [K, lowerNormal] using hj
      have hKk : K k < 0 := by simp [K, lowerNormal, hkj, hki, hk]
      have hK : TwoSidedNormal K := ⟨⟨j, hKj⟩, ⟨k, hKk⟩⟩
      let U : Set X := {x | ∀ m : ℤ, MarksAbove M K x m}
      let B : Set X := {x | ∃ m : ℤ, MarksAbove M K x m}
      have hU : MeasurableSet U := by
        rw [show U = (⋂ m : ℤ, {x : X | MarksAbove M K x m}) by ext x; simp [U]]
        exact MeasurableSet.iInter (measurableSet_marksAbove hM K)
      have hB : MeasurableSet B := by
        rw [show B = (⋃ m : ℤ, {x : X | MarksAbove M K x m}) by ext x; simp [B]]
        exact MeasurableSet.iUnion (measurableSet_marksAbove hM K)
      have hU_inv (x y : S) (he : E x.val y.val) : x.val ∈ U ↔ y.val ∈ U := by
        obtain ⟨a, b, he⟩ := he
        change (∀ m, MarksAbove M K x.val m) ↔ (∀ m, MarksAbove M K y.val m)
        constructor
        · intro hx m
          have h := (marksAbove_congr hAgree K x y a b he
            (m + (siteNormal K a - siteNormal K b))).mp (hx _)
          simpa only [add_sub_cancel_right] using h
        · intro hy m
          exact (marksAbove_congr hAgree K x y a b he m).mpr (hy _)
      have hB_inv (x y : S) (he : E x.val y.val) : x.val ∈ B ↔ y.val ∈ B := by
        obtain ⟨a, b, he⟩ := he
        change (∃ m, MarksAbove M K x.val m) ↔ (∃ m, MarksAbove M K y.val m)
        constructor
        · rintro ⟨m, hx⟩
          exact ⟨_, (marksAbove_congr hAgree K x y a b he m).mp hx⟩
        · rintro ⟨m, hy⟩
          refine ⟨m + (siteNormal K a - siteNormal K b), (marksAbove_congr hAgree K x y a b he _).mpr ?_⟩
          simpa only [add_sub_cancel_right] using hy
      apply borelReducible_invariant_split E S U hU d hU_inv
      · exact positiveNormal_unbounded_reduces hT (S ∩ U) M hM
          (lateMark_mono Set.inter_subset_left hAgree) L i j hi hj
          (fun x => hPos ⟨x.val, x.property.1⟩) (fun x => x.property.2)
      let R := S ∩ Uᶜ
      have subR : R ⊆ S := Set.inter_subset_left
      apply borelReducible_invariant_split E R B hB d
        (fun x y => hB_inv ⟨x.val, subR x.property⟩ ⟨y.val, subR y.property⟩)
      · have hfin : ∀ x : ↥(R ∩ B), ∃ m, FiniteMarksLevel M K x.val m :=
          fun x => finiteMarksLevel_exists x.property.2 x.property.1.2
        simpa only [Nat.add_sub_cancel] using
          finiteMarkedLevel_reduces hd hT (R ∩ B) M hM
            (lateMark_mono (Set.inter_subset_left.trans subR) hAgree) K hK hfin
      let T := R ∩ Bᶜ
      let N := -K
      let marks (x : X) (v : Quadrant (d + 1)) := M x v ∧ 0 < siteNormal N v
      have hN : TwoSidedNormal N :=
        ⟨⟨k, neg_pos.mpr hKk⟩, ⟨j, neg_neg_of_pos hKj⟩⟩
      have hSub : positiveNormalSupport N ⊂ positiveNormalSupport L := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro t ht
          simp only [mem_positiveNormalSupport] at ht ⊢
          change 0 < -(K t) at ht
          by_cases htj : t = j
          · subst t
            omega
          · simp only [K, lowerNormal, if_neg htj] at ht
            split at ht <;> omega
        · intro eq
          have hi' : i ∈ positiveNormalSupport L := mem_positiveNormalSupport.mpr hi
          rw [← eq, mem_positiveNormalSupport] at hi'
          change 0 < -(K i) at hi'
          simp [K, lowerNormal, hij] at hi'
      have eventually (x : T) : ∃ n, ∀ v : Quadrant (d + 1), (∀ i, n ≤ v i) →
          M x.val v → 0 < siteNormal N v := by
        have hn : ¬ MarksAbove M K x.val 0 := fun h => x.property.2 ⟨0, h⟩
        obtain ⟨n, h⟩ := (not_isCofinal_iff _).mp hn
        refine ⟨n, fun v hv hm => ?_⟩
        rw [show N = -K from rfl, siteNormal_neg]
        have h' : ¬ 0 ≤ siteNormal K v := fun h' => h v hv ⟨hm, h'⟩
        omega
      have hTS : T ⊆ S := Set.inter_subset_left.trans subR
      have hLt : (positiveNormalSupport N).card < r := hr ▸ Finset.card_lt_card hSub
      exact ih _ hLt T marks
        (fun v => (hM v).inter (MeasurableSet.const _))
        (lateMark_eventual_filter (lateMark_mono hTS hAgree) eventually)
        N hN (fun x => cofinal_eventual_filter (hCof ⟨x.val, hTS x.property⟩) (eventually x))
        (fun _ _ hm => hm.2) rfl

theorem cofinal_avoids_finite_levels {d : ℕ} {M : Quadrant d → Prop}
    {L : Fin d → ℤ} (hNo : ∀ m : ℤ, ¬ IsCofinal (fun v => M v ∧ siteNormal L v = m))
    (I : Finset ℤ) :
    ∃ n, ∀ u : Quadrant d, (∀ i, n ≤ u i) → (M u → siteNormal L u ∉ I) := by
  classical
  choose cutoff hcutoff using fun m => (not_isCofinal_iff _).mp (hNo m)
  refine ⟨I.sup cutoff, fun u hu hm hmem => ?_⟩
  exact hcutoff _ u (fun i => (Finset.le_sup hmem).trans (hu i)) ⟨hm, rfl⟩

/-- When no level is cofinal, the sign of a mark eventually agrees under matching shifts. -/
theorem lateMark_signFilter {d : ℕ} {X : Type u} [AddAction (Quadrant d) X]
    (S : Set X) (M : X → Quadrant d → Prop) (L : Fin d → ℤ)
    (hAgree : LateMarkCorrespondence S M)
    (hNo : ∀ (x : S) (m : ℤ), ¬ IsCofinal (fun v => M x.val v ∧ siteNormal L v = m)) :
    LateMarkCorrespondence S (fun x u => M x u ∧ 0 < siteNormal L u) := by
  intro x y a b he
  obtain ⟨n, hn⟩ := hAgree x y a b he
  let δ := siteNormal L a - siteNormal L b
  let I : Finset ℤ := Finset.Icc (min 0 δ) (max 0 δ)
  obtain ⟨m, hm⟩ := cofinal_avoids_finite_levels (hNo x) I
  refine ⟨max n m, fun u hu => ?_⟩
  have hagree := hn u (fun i => (le_max_left n m).trans (hu i))
  have hdepth : ∀ i, m ≤ (a + u) i := fun i => by
    have := (le_max_right n m).trans (hu i)
    change m ≤ a i + u i
    omega
  have hsign (hA : M x.val (a + u)) : 0 < siteNormal L (a + u) ↔ 0 < siteNormal L (b + u) := by
    have hnot := hm _ hdepth hA
    change siteNormal L (a + u) ∉ Finset.Icc (min 0 δ) (max 0 δ) at hnot
    simp only [Finset.mem_Icc, not_and] at hnot
    have hz : siteNormal L (a + u) - siteNormal L (b + u) = δ := by
      simp only [siteNormal_add, δ]
      omega
    constructor <;> intro hp <;> by_contra! hnp
    · exact hnot (by omega) (by omega)
    · exact hnot (by omega) (by omega)
  exact ⟨fun h => ⟨hagree.mp h.1, (hsign h.1).mp h.2⟩,
    fun h => ⟨hagree.mpr h.1, (hsign (hagree.mpr h.1)).mpr h.2⟩⟩

theorem missingPlaneReduction_proof
    (D : ℕ) (hD : 2 ≤ D) (X : Type u) [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Quadrant D) X] (hT : ∀ a : Quadrant D, Measurable (fun x : X => a +ᵥ x))
    (_hfree : ∀ x : X, Function.Injective (fun a : Quadrant D => a +ᵥ x))
    (M : X → Set (Quadrant D)) (hBorel : ∀ u, MeasurableSet {x | u ∈ M x})
    (hCov : ∀ (a : Quadrant D) x, M (a +ᵥ x) = {u | a + u ∈ M x})
    (L : Fin D → ℤ) (hL : TwoSidedNormal L) :
    BorelReducible
      (fun x y : {x : X // IsCofinal (M x) ∧
        ∀ m : ℤ, ¬ IsCofinal {u ∈ M x | NormalValue L (fun i => (u i : ℤ)) = m}} =>
        ActionRel (d := D) x.val y.val)
      (ShiftRel (D - 1) Cantor) := by
  classical
  cases D with
  | zero => omega
  | succ d =>
    let S : Set X := {x | IsCofinal (M x) ∧
      ∀ m : ℤ, ¬ IsCofinal (fun v => M x v ∧ siteNormal L v = m)}
    let pos (x : X) (u : Quadrant (d + 1)) := M x u ∧ 0 < siteNormal L u
    let neg (x : X) (u : Quadrant (d + 1)) := M x u ∧ 0 < siteNormal (-L) u
    let T : Set X := {x | IsCofinal (pos x)}
    let E := ActionRel (d := d + 1) (X := X)
    change BorelReducible (fun x y : S => E x.val y.val) (ShiftRel d Cantor)
    have hAgree : LateMarkCorrespondence S M := by
      intro x y a b he
      refine ⟨0, fun u _ => ?_⟩
      have h := congrArg M he
      rw [hCov a x.val, hCov b y.val] at h
      exact Iff.of_eq (congrFun h u)
    have posMeas (u : Quadrant (d + 1)) : MeasurableSet {x : X | pos x u} :=
      (hBorel u).inter (MeasurableSet.const _)
    have negMeas (u : Quadrant (d + 1)) : MeasurableSet {x : X | neg x u} :=
      (hBorel u).inter (MeasurableSet.const _)
    have posAgree : LateMarkCorrespondence S pos :=
      lateMark_signFilter S M L hAgree (fun x => x.property.2)
    have negAgree : LateMarkCorrespondence S neg := by
      apply lateMark_signFilter S M (-L) hAgree
      intro x m
      exact fun h => x.property.2 (-m) (isCofinal_mono h fun u hu => by
        refine ⟨hu.1, ?_⟩
        have hp := hu.2
        rw [siteNormal_neg] at hp
        omega)
    have hInv (x y : S) (he : E x.val y.val) : x.val ∈ T ↔ y.val ∈ T := by
      obtain ⟨a, b, he⟩ := he
      obtain ⟨n, hn⟩ := posAgree x y a b he
      exact isCofinal_late_congr a b n hn
    apply borelReducible_invariant_split E S T (measurableSet_isCofinal posMeas) d hInv
    · exact positiveNormal_reduces hD hT (S ∩ T) pos posMeas
        (lateMark_mono Set.inter_subset_left posAgree) L hL
        (fun x => x.property.2) (fun _ _ h => h.2)
    · have hNeg : TwoSidedNormal (-L) := by
        obtain ⟨i, hi⟩ := hL.1
        obtain ⟨j, hj⟩ := hL.2
        exact ⟨⟨j, neg_pos.mpr hj⟩, ⟨i, neg_neg_of_pos hi⟩⟩
      apply positiveNormal_reduces hD hT (S ∩ Tᶜ) neg negMeas
        (lateMark_mono Set.inter_subset_left negAgree) (-L) hNeg _ (fun _ _ h => h.2)
      intro x
      obtain ⟨n, hn⟩ := (not_isCofinal_iff (pos x.val)).mp x.property.2
      obtain ⟨m, hm⟩ := (not_isCofinal_iff _).mp (x.property.1.2 0)
      apply cofinal_eventual_filter (x.property.1.1 : IsCofinal (M x.val))
      refine ⟨max n m, fun u hu hmem => ?_⟩
      have ha : ¬ 0 < siteNormal L u := fun h => hn u
        (fun i => (le_max_left n m).trans (hu i)) ⟨hmem, h⟩
      have hb : ¬ siteNormal L u = 0 := fun h => hm u
        (fun i => (le_max_right n m).trans (hu i)) ⟨hmem, h⟩
      rw [siteNormal_neg]
      omega

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE ComparisonProof.PeriodsMissing

-- BEGIN COMPLETE MODULE Solutions.ComparisonMissingPlane
section
                                     

set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem missingPlaneReduction
    (D : ℕ) (hD : 2 ≤ D) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Quadrant D) X] (hT : ∀ a : Quadrant D, Measurable (fun x : X => a +ᵥ x))
    (hfree : ∀ x : X, Function.Injective (fun a : Quadrant D => a +ᵥ x))
    (M : X → Set (Quadrant D)) (hBorel : ∀ u, MeasurableSet {x | u ∈ M x})
    (hCov : ∀ (a : Quadrant D) x, M (a +ᵥ x) = {u | a + u ∈ M x})
    (L : Fin D → ℤ) (hL : TwoSidedNormal L) :
    BorelReducible
      (fun x y : {x : X // IsCofinal (M x) ∧
        ∀ m : ℤ, ¬ IsCofinal {u ∈ M x | NormalValue L (fun i => (u i : ℤ)) = m}} =>
        ActionRel (d := D) x.val y.val)
      (ShiftRel (D - 1) Cantor) :=
  missingPlaneReduction_proof D hD X hT hfree M hBorel hCov L hL

end HypersmoothCounterexamples.Comparisons

end
-- END COMPLETE MODULE Solutions.ComparisonMissingPlane

set_option autoImplicit false
set_option autoImplicit false
open HypersmoothCounterexamples
open HypersmoothCounterexamples.Comparisons
open Filter

open HypersmoothCounterexamples in
theorem solution
    (D : ℕ) (hD : 2 ≤ D) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    [AddAction (Quadrant D) X] (hT : ∀ a : Quadrant D, Measurable (fun x : X => a +ᵥ x))
    (hfree : ∀ x : X, Function.Injective (fun a : Quadrant D => a +ᵥ x))
    (M : X → Set (Quadrant D)) (hBorel : ∀ u, MeasurableSet {x | u ∈ M x})
    (hCov : ∀ (a : Quadrant D) x, M (a +ᵥ x) = {u | a + u ∈ M x})
    (L : Fin D → ℤ) (hL : TwoSidedNormal L) :
    BorelReducible
      (fun x y : {x : X // HypersmoothCounterexamples.Comparisons.IsCofinal (M x) ∧
        ∀ m : ℤ, ¬ HypersmoothCounterexamples.Comparisons.IsCofinal {u ∈ M x | NormalValue L (fun i => (u i : ℤ)) = m}} =>
        ActionRel (d := D) x.val y.val)
      (ShiftRel (D - 1) Cantor) := by
  first
  | exact @HypersmoothCounterexamples.Comparisons.missingPlaneReduction
  | apply @HypersmoothCounterexamples.Comparisons.missingPlaneReduction <;> assumption

#print axioms solution

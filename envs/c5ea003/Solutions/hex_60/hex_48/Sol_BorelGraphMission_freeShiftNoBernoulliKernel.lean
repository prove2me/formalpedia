-- Prove2me | solution 1 for BorelGraphMission.freeShiftNoBernoulliKernel
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-07T09:51:31.165709+00:00
-- url     : https://prove2.me/submissions/37561ace-93c6-4839-9867-02c51cae4088

import Definitions.hex_96.hex_5b.Def_BorelGraphMissionBernoulli
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Order.SymmDiff
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic
import Mathlib.Tactic.Linarith

section

/- From BorelGraphMission.BernoulliShift. -/

namespace BorelGraphMission

theorem binaryRightShift_mul {n : ℕ} (g h : FreeGroup (Fin n)) (x : BinaryShift n) :
    binaryRightShift g (binaryRightShift h x) = binaryRightShift (g * h) x := by
  funext a
  exact congrArg x (mul_assoc a g h)

theorem binaryRightShift_one {n : ℕ} (x : BinaryShift n) :
    binaryRightShift 1 x = x := by
  funext g
  simp [binaryRightShift]

theorem binaryRightShift_continuous {n : ℕ} (g : FreeGroup (Fin n)) :
    Continuous (binaryRightShift g) :=
  continuous_pi fun h => continuous_apply (h * g)

theorem binaryRightShift_mem_freePart {n : ℕ} (g : FreeGroup (Fin n))
    {x : BinaryShift n} (hx : x ∈ binaryFreePart n) :
    binaryRightShift g x ∈ binaryFreePart n := by
  intro h hne hfixed
  have hconj : g⁻¹ * h * g ≠ 1 := by
    intro heq
    apply hne
    have := congrArg (fun a => g * a * g⁻¹) heq
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one, one_mul] using this
  apply hx _ hconj
  have := congrArg (binaryRightShift g⁻¹) hfixed
  simpa only [binaryRightShift_mul, ← mul_assoc, inv_mul_cancel, binaryRightShift_one] using this

def freeShift {n : ℕ} (g : FreeGroup (Fin n)) (x : binaryFreePart n) :
    binaryFreePart n :=
  ⟨binaryRightShift g x, binaryRightShift_mem_freePart g x.property⟩

theorem freeShift_mul {n : ℕ} (g h : FreeGroup (Fin n)) (x : binaryFreePart n) :
    freeShift g (freeShift h x) = freeShift (g * h) x :=
  Subtype.ext (binaryRightShift_mul g h x)

theorem freeShift_one {n : ℕ} (x : binaryFreePart n) : freeShift 1 x = x :=
  Subtype.ext (binaryRightShift_one x.val)

def freeShiftHomeomorph {n : ℕ} (g : FreeGroup (Fin n)) :
    binaryFreePart n ≃ₜ binaryFreePart n where
  toFun := freeShift g
  invFun := freeShift g⁻¹
  left_inv x := by rw [freeShift_mul, inv_mul_cancel, freeShift_one]
  right_inv x := by rw [freeShift_mul, mul_inv_cancel, freeShift_one]
  continuous_toFun := ((binaryRightShift_continuous g).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((binaryRightShift_continuous g⁻¹).comp continuous_subtype_val).subtype_mk _

end BorelGraphMission

end

section

/- From BorelGraphMission.BernoulliMeasure. -/

/-! Finite-coordinate approximation and independence for the binary product measure. -/

namespace BorelGraphMission
namespace BernoulliMeasure

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal symmDiff

variable {n : ℕ} (base : Measure Bool) [IsProbabilityMeasure base]

instance probability : IsProbabilityMeasure (binaryBernoulli n base) := by
  unfold binaryBernoulli
  infer_instance

theorem shift_preserving (g : FreeGroup (Fin n)) :
    MeasurePreserving (binaryRightShift g) (binaryBernoulli n base) (binaryBernoulli n base) := by
  refine ⟨measurable_pi_lambda _ fun i => measurable_pi_apply (i * g), ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (mul_left_injective g)

theorem cylinder_approximation {K : Set (BinaryShift n)}
    (hK : NullMeasurableSet K (binaryBernoulli n base)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (I : Finset (FreeGroup (Fin n))) (S : Set (I → Bool)), MeasurableSet S ∧
      binaryBernoulli n base (cylinder I S ∆ K) < ε := by
  obtain ⟨K', hKm, hEq⟩ := hK
  have huniv : (univ : Set (BinaryShift n)) ∈ measurableCylinders (fun _ => Bool) := by
    rw [mem_measurableCylinders]
    exact ⟨∅, univ, MeasurableSet.univ, (cylinder_univ _).symm⟩
  have hcover : ∃ D : Set (Set (BinaryShift n)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ => Bool) ∧ binaryBernoulli n base (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr huniv, by simp⟩
  obtain ⟨C, hC, hError⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hKm hε
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
  refine ⟨I, S, hS, ?_⟩
  have he : cylinder I S ∆ K =ᵐ[binaryBernoulli n base] cylinder I S ∆ K' := by
    filter_upwards [hEq] with x hx
    change (x ∈ K) = (x ∈ K') at hx
    exact congrArg (fun p : Prop => (x ∈ cylinder I S ∧ ¬ p) ∨ (p ∧ x ∉ cylinder I S)) hx
  exact (measure_congr he).trans_lt hError

theorem probability_inter_cylinders {I J : Finset (FreeGroup (Fin n))} (hIJ : Disjoint I J)
    {S : Set (I → Bool)} {T : Set (J → Bool)} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    binaryBernoulli n base (cylinder I S ∩ cylinder J T) =
      binaryBernoulli n base (cylinder I S) * binaryBernoulli n base (cylinder J T) := by
  have hCoord : iIndepFun (fun (i : FreeGroup (Fin n)) (x : BinaryShift n) => x i)
      (binaryBernoulli n base) :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := hCoord.indepFun_finset I J hIJ fun i => measurable_pi_apply i
  exact ((indepFun_iff_indepSet_preimage (by fun_prop) (by fun_prop)).mp h S T hS hT).measure_inter_eq_mul

theorem shift_cylinder {I : Finset (FreeGroup (Fin n))} (S : Set (I → Bool))
    (hS : MeasurableSet S) (g : FreeGroup (Fin n)) :
    ∃ T : Set ((I.map ⟨fun i => i * g, mul_left_injective g⟩) → Bool),
      MeasurableSet T ∧
      binaryRightShift g ⁻¹' cylinder I S = cylinder (I.map ⟨fun i => i * g, mul_left_injective g⟩) T := by
  let e : FreeGroup (Fin n) ↪ FreeGroup (Fin n) := ⟨fun i => i * g, mul_left_injective g⟩
  let j (i : I) : I.map e := ⟨e i, Finset.mem_map.mpr ⟨i, i.property, rfl⟩⟩
  refine ⟨(fun x i => x (j i)) ⁻¹' S, (measurable_pi_lambda _ fun i =>
    measurable_pi_apply (j i)) hS, ?_⟩
  rfl

end BernoulliMeasure
end BorelGraphMission

end

section

/- From BorelGraphMission.BernoulliFreeMeasure. -/

/-! A binary Bernoulli shift of a nontrivial free group is essentially free. -/

namespace BorelGraphMission
namespace BernoulliMeasure

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal symmDiff

variable {n : ℕ} (base : Measure Bool) [IsProbabilityMeasure base]
local notation "μ" => binaryBernoulli n base

theorem freeGroup_countable (n : ℕ) : Countable (FreeGroup (Fin n)) :=
  (show Function.Surjective (@FreeGroup.mk (Fin n)) from Quot.mk_surjective).countable

theorem freeGroup_infinite (hn : 0 < n) : Infinite (FreeGroup (Fin n)) := by
  let i : Fin n := ⟨0, hn⟩
  let T : FreeGroup (Fin n) →* Multiplicative ℤ := FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)
  have hT : T (FreeGroup.of i) = Multiplicative.ofAdd (1 : ℤ) := by simp [T]
  apply Infinite.of_injective (fun k : ℕ => (FreeGroup.of i : FreeGroup (Fin n)) ^ k)
  intro a b he
  have h := congrArg (fun g => (T g).toAdd) he
  simp only [map_pow, hT, Int.toAdd_pow] at h
  change (1 : ℤ) * (a : ℤ) = 1 * (b : ℤ) at h
  omega

theorem cylinder_approximation_real {K : Set (BinaryShift n)}
    (hK : NullMeasurableSet K μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (FreeGroup (Fin n))) (S : Set (I → Bool)), MeasurableSet S ∧
      (μ).real (cylinder I S ∆ K) < ε := by
  obtain ⟨I, S, hm, hdist⟩ := cylinder_approximation base hK (ENNReal.ofReal_pos.mpr hε)
  refine ⟨I, S, hm, ?_⟩
  rw [measureReal_def, ← ENNReal.toReal_ofReal hε.le]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hdist

theorem real_le_add_symmDiff {W : Type*} [MeasurableSpace W] (P : Measure W) [IsFiniteMeasure P]
    (s t : Set W) : P.real s ≤ P.real t + P.real (t ∆ s) := by
  refine (measureReal_mono (s₂ := t ∪ (t ∆ s)) ?_).trans (measureReal_union_le _ _)
  intro x hs
  by_cases ht : x ∈ t
  · exact Or.inl ht
  · exact Or.inr (Or.inr ⟨hs, ht⟩)

theorem real_inter_cylinders {I J : Finset (FreeGroup (Fin n))} (hIJ : Disjoint I J)
    {S : Set (I → Bool)} {T : Set (J → Bool)} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (μ).real (cylinder I S ∩ cylinder J T) =
      (μ).real (cylinder I S) * (μ).real (cylinder J T) := by
  simp only [measureReal_def, probability_inter_cylinders base hIJ hS hT, ENNReal.toReal_mul]

private theorem measure_disagreement (a b : FreeGroup (Fin n)) (hab : a ≠ b) :
    μ {x | x a = true ∧ x b = false} = base {true} * base {false} := by
  have hCoord : iIndepFun (fun (i : FreeGroup (Fin n)) (x : BinaryShift n) => x i) μ :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (indepFun_iff_indepSet_preimage (measurable_pi_apply a) (measurable_pi_apply b)).mp
    (hCoord.indepFun hab) {true} {false} (MeasurableSet.singleton _) (MeasurableSet.singleton _)
  have hEval (i : FreeGroup (Fin n)) (z : Bool) : μ ((fun x => x i) ⁻¹' {z}) = base {z} := by
    have he := Measure.infinitePi_map_eval (fun _ : FreeGroup (Fin n) => base) i
    calc
      μ ((fun x => x i) ⁻¹' {z}) = ((μ).map (fun x => x i)) {z} :=
        (Measure.map_apply (measurable_pi_apply i) (MeasurableSet.singleton _)).symm
      _ = base {z} := congrArg (fun m : Measure Bool => m {z}) he
  change μ ((fun x => x a) ⁻¹' {true} ∩ (fun x => x b) ⁻¹' {false}) = _
  rw [h.measure_inter_eq_mul, hEval, hEval]

private theorem agreement_null (hn : 0 < n)
    (hPos : 0 < base {true}) (hLtOne : base {true} < 1)
    (g : FreeGroup (Fin n)) (hg : g ≠ 1) :
    μ {x | binaryRightShift g x = x} = 0 := by
  classical
  let F : Set (BinaryShift n) := {x | binaryRightShift g x = x}
  have hm : MeasurableSet F := by
    letI := freeGroup_countable n
    have he : F = ⋂ i : FreeGroup (Fin n), {x : BinaryShift n | x (i * g) = x i} := by
      ext x
      simp [F, binaryRightShift, funext_iff]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_eq_fun (measurable_pi_apply (i * g)) (measurable_pi_apply i)
  let p : ℝ := (μ).real F
  let q : ℝ := (base {true} * base {false}).toReal
  have hFalse : 0 < base {false} := by
    have he : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> decide
    rw [he, prob_compl_eq_one_sub (MeasurableSet.singleton true)]
    exact tsub_pos_of_lt hLtOne
  have hq : 0 < q := ENNReal.toReal_pos (mul_ne_zero hPos.ne' hFalse.ne')
    (ENNReal.mul_ne_top (measure_ne_top base _) (measure_ne_top base _))
  by_contra hNonzero
  have hp : 0 < p := ENNReal.toReal_pos hNonzero (measure_ne_top μ F)
  let ε := p * q / 4
  have hε : 0 < ε := div_pos (mul_pos hp hq) (by norm_num)
  obtain ⟨I, S, hSm, hdist⟩ := cylinder_approximation_real base hm.nullMeasurableSet hε
  let C : Set (BinaryShift n) := cylinder I S
  letI : Infinite (FreeGroup (Fin n)) := freeGroup_infinite hn
  obtain ⟨a, ha⟩ := (I ∪ I.image (fun i => i * g⁻¹)).exists_notMem
  have haI : a ∉ I := fun hi => ha (Finset.mem_union_left _ hi)
  have hagI : a * g ∉ I := by
    intro hi
    apply ha
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hi, by simp⟩)
  have hne : a ≠ a * g := fun hh => hg (mul_left_cancel (by simpa only [mul_one] using hh.symm))
  let J : Finset (FreeGroup (Fin n)) := {a, a * g}
  let E : Set (BinaryShift n) := {x | x a = true ∧ x (a * g) = false}
  have hJ : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro b hb hbj
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hbj
    rcases hbj with rfl | rfl
    · exact haI hb
    · exact hagI hb
  let a₁ : J := ⟨a, by simp [J]⟩
  let a₂ : J := ⟨a * g, by simp [J]⟩
  let T : Set (J → Bool) := {x | x a₁ = true ∧ x a₂ = false}
  have hTm : MeasurableSet T := by
    change MeasurableSet ((fun x : J → Bool => x a₁) ⁻¹' {true} ∩
      (fun x : J → Bool => x a₂) ⁻¹' {false})
    exact (measurable_pi_apply a₁ (MeasurableSet.singleton true)).inter
      (measurable_pi_apply a₂ (MeasurableSet.singleton false))
  have hE : μ E = base {true} * base {false} := measure_disagreement base a (a * g) hne
  have hqE : (μ).real E = q := by simp only [measureReal_def, hE, q]
  have hq₁ : q ≤ 1 := by rw [← hqE]; exact measureReal_le_one
  have hnotF : E ⊆ Fᶜ := by
    intro x ⟨h₁, h₂⟩ hx
    have h := congrFun hx a
    change x (a * g) = x a at h
    rw [h₁, h₂] at h
    contradiction
  have hCE : C ∩ E ⊆ C ∆ F := fun _ hx => Or.inl ⟨hx.1, hnotF hx.2⟩
  have hprod : (μ).real (C ∩ E) = (μ).real C * q := by
    rw [← hqE]
    exact real_inter_cylinders base hJ hSm hTm
  have hdist' : (μ).real (C ∆ F) < ε := hdist
  have hsmall : (μ).real C * q < ε := hprod ▸ (measureReal_mono hCE).trans_lt hdist'
  have hlarge : p < (μ).real C + ε :=
    by linarith [real_le_add_symmDiff μ F C]
  have hlarge' := mul_lt_mul_of_pos_right hlarge hq
  have hεq : ε * q ≤ ε := mul_le_of_le_one_right hε.le hq₁
  change p * q < ((μ).real C + ε) * q at hlarge'
  rw [add_mul] at hlarge'
  have hHalf : p * q < ε + ε := by linarith
  have he : ε + ε = (p * q) / 2 := by
    dsimp [ε]
    ring
  rw [he] at hHalf
  exact (not_lt_of_ge (div_le_self (mul_pos hp hq).le (by norm_num))) hHalf

theorem ae_freePart (hn : 0 < n) (hPos : 0 < base {true}) (hLtOne : base {true} < 1) :
    ∀ᵐ x ∂μ, x ∈ binaryFreePart n := by
  letI := freeGroup_countable n
  have h (g : {g : FreeGroup (Fin n) // g ≠ 1}) : ∀ᵐ x ∂μ, binaryRightShift g.val x ≠ x := by
    rw [ae_iff]
    convert agreement_null base hn hPos hLtOne g.val g.property using 2
    ext x
    simp
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact fun g hg => hx ⟨g,hg⟩

end BernoulliMeasure
end BorelGraphMission

end

section

/- From BorelGraphMission.BernoulliRankOneMeasure. -/

/-! The rank-one measure obstruction follows from independence of separated cylinders. -/

namespace BorelGraphMission
namespace BernoulliMeasure

open MeasureTheory Set
open scoped symmDiff

variable (base : Measure Bool) [IsProbabilityMeasure base]
local notation "μ" => binaryBernoulli 1 base

private def gen : FreeGroup (Fin 1) := FreeGroup.of 0

private theorem odd_pow_injective : Function.Injective (fun k : ℕ => gen ^ (2 * k + 1)) := by
  have hgen : FreeGroup.mulEquivIntOfUnique gen = Multiplicative.ofAdd (1 : ℤ) := by
    simp [gen, FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
  intro a b h
  have h' := congrArg (fun g : FreeGroup (Fin 1) =>
    (FreeGroup.mulEquivIntOfUnique g).toAdd) h
  simp only [map_pow, hgen, Int.toAdd_pow] at h'
  change (1 : ℤ) * ((2 * a + 1 : ℕ) : ℤ) = 1 * ((2 * b + 1 : ℕ) : ℤ) at h'
  omega

private theorem exists_disjoint_odd (I : Finset (FreeGroup (Fin 1))) :
    ∃ k : ℕ, Disjoint I (I.map ⟨fun i => i * gen ^ (2 * k + 1), mul_left_injective _⟩) := by
  classical
  let D := ((I : Set (FreeGroup (Fin 1))) ×ˢ (I : Set (FreeGroup (Fin 1)))).image
      (fun ij => ij.1⁻¹ * ij.2)
  have hD : D.Finite := (I.finite_toSet.prod I.finite_toSet).image _
  obtain ⟨g, ⟨k, rfl⟩, hg⟩ := (infinite_range_of_injective odd_pow_injective).exists_notMem_finite hD
  refine ⟨k, ?_⟩
  rw [Finset.disjoint_left]
  intro j hj hj'
  obtain ⟨i, hi, hiEq⟩ := Finset.mem_map.mp hj'
  apply hg
  refine ⟨(i, j), ⟨hi, hj⟩, ?_⟩
  change i * gen ^ (2 * k + 1) = j at hiEq
  change i⁻¹ * j = gen ^ (2 * k + 1)
  rw [← hiEq, inv_mul_cancel_left]

theorem rankOne_no_bernoulli_kernel (hPos : 0 < base {true}) (hLtOne : base {true} < 1) :
    ¬ HasBernoulliKernelAE 1 base := by
  classical
  rintro ⟨K, _, hK, hLaw⟩
  have hFlip : ∀ᵐ x ∂μ, x ∈ K ↔ binaryRightShift gen x ∉ K := by
    filter_upwards [ae_freePart base (by decide : 0 < 1) hPos hLtOne, hLaw] with x hx hRule
    refine ⟨fun h => ((hRule hx).mp h) 0, fun h => (hRule hx).mpr fun i => ?_⟩
    have hi : i = 0 := Subsingleton.elim _ _
    simpa [hi, gen] using h
  have hTwice : ∀ᵐ x ∂μ, binaryRightShift (gen ^ 2) x ∈ K ↔ x ∈ K := by
    filter_upwards [hFlip, (shift_preserving base gen).quasiMeasurePreserving.ae hFlip]
      with x hx hxx
    rw [pow_two, ← binaryRightShift_mul]
    tauto
  have hEven (k : ℕ) : ∀ᵐ x ∂μ, binaryRightShift (gen ^ (2 * k)) x ∈ K ↔ x ∈ K := by
    induction k with
    | zero => simp [binaryRightShift_one]
    | succ k ih =>
      filter_upwards [ih, (shift_preserving base (gen ^ (2 * k))).quasiMeasurePreserving.ae hTwice]
        with x hx hxx
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, ← binaryRightShift_mul]
      exact hxx.trans hx
  have hOdd (k : ℕ) : ∀ᵐ x ∂μ, binaryRightShift (gen ^ (2 * k + 1)) x ∈ K ↔ x ∉ K := by
    filter_upwards [hFlip, (shift_preserving base gen).quasiMeasurePreserving.ae (hEven k)]
      with x hx hxx
    rw [pow_add, pow_one, ← binaryRightShift_mul]
    exact hxx.trans (by tauto)
  have hComp : binaryRightShift gen ⁻¹' K =ᵐ[μ] Kᶜ := by
    filter_upwards [hOdd 0] with x hx
    apply propext
    simpa using hx
  have hHalf : (μ).real K = (1 / 2 : ℝ) := by
    have hOne := measureReal_add_measureReal_compl₀ hK
    have hSame := measureReal_congr hComp
    rw [(shift_preserving base gen).measureReal_preimage hK] at hSame
    rw [probReal_univ] at hOne
    calc
      (μ).real K = ((μ).real K + (μ).real K) / 2 := by ring
      _ = ((μ).real K + (μ).real Kᶜ) / 2 :=
        congrArg (fun x : ℝ => ((μ).real K + x) / 2) hSame
      _ = 1 / 2 := congrArg (fun x : ℝ => x / 2) hOne
  obtain ⟨I, S, hS, hdist⟩ :=
    cylinder_approximation_real base hK (show (0 : ℝ) < 1 / 16 by norm_num)
  let C : Set (BinaryShift 1) := cylinder I S
  have hCm : MeasurableSet C := hS.cylinder I
  have hBig : (7 / 16 : ℝ) < (μ).real C := by
    linarith [real_le_add_symmDiff μ K C]
  obtain ⟨k, hk⟩ := exists_disjoint_odd I
  let g := gen ^ (2 * k + 1)
  let T := binaryRightShift g
  obtain ⟨S', hS', hshift⟩ := shift_cylinder S hS g
  have hProd : (μ).real (C ∩ T ⁻¹' C) = (μ).real C * (μ).real C := by
    have hProb : (μ).real (C ∩ T ⁻¹' C) = (μ).real C * (μ).real (T ⁻¹' C) := by
      change (μ).real (C ∩ binaryRightShift g ⁻¹' cylinder I S) = _
      rw [hshift, show C = cylinder I S from rfl]
      exact real_inter_cylinders base hk hS hS'
    rw [hProb, (shift_preserving base g).measureReal_preimage hCm.nullMeasurableSet]
  have hNull : (μ).real (K ∩ T ⁻¹' K) = 0 := by
    have hzero : μ (K ∩ T ⁻¹' K) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hOdd k] with x hx
      exact fun ⟨h₁,h₂⟩ => hx.mp h₂ h₁
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  have hSubset : C ∩ T ⁻¹' C ⊆ ((C ∆ K) ∪ T ⁻¹' (C ∆ K)) ∪ (K ∩ T ⁻¹' K) := by
    intro x ⟨hx, htx⟩
    by_cases h₁ : x ∈ K
    · by_cases h₂ : T x ∈ K
      · exact Or.inr ⟨h₁,h₂⟩
      · exact Or.inl (Or.inr (Or.inl ⟨htx,h₂⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hx,h₁⟩))
  have hBound : (μ).real (C ∩ T ⁻¹' C) ≤
      (μ).real (C ∆ K) + (μ).real (T ⁻¹' (C ∆ K)) + (μ).real (K ∩ T ⁻¹' K) :=
    (measureReal_mono hSubset).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  rw [hNull, add_zero, hProd,
    (shift_preserving base g).measureReal_preimage (hCm.nullMeasurableSet.symmDiff hK)] at hBound
  have hdist' : (μ).real (C ∆ K) < 1 / 16 := hdist
  nlinarith

end BernoulliMeasure
end BorelGraphMission

end

section

/- From BorelGraphMission.BernoulliLocalApproximants. -/

/-! Finite-coordinate labels approximate an almost-everywhere Bernoulli kernel. -/

namespace BorelGraphMission
namespace BernoulliMeasure

open MeasureTheory Set
open scoped BigOperators symmDiff

variable {n : ℕ} (base : Measure Bool) [IsProbabilityMeasure base]
local notation "ν" => binaryBernoulli n base

def violation (A : Set (BinaryShift n)) : Set (BinaryShift n) :=
  {x | ¬ (x ∈ A ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ A)}

theorem violation_measurable {A : Set (BinaryShift n)} (hA : MeasurableSet A) :
    MeasurableSet (violation A) := by
  have he : violation A =
      A ∆ (⋂ i : Fin n, binaryRightShift (FreeGroup.of i) ⁻¹' Aᶜ) := by
    ext x
    simp only [violation, mem_setOf_eq, mem_symmDiff, mem_iInter, mem_preimage, mem_compl_iff]
    tauto
  rw [he]
  exact hA.symmDiff (MeasurableSet.iInter fun i =>
    (measurable_pi_lambda _ fun j => measurable_pi_apply (j * FreeGroup.of i)) hA.compl)

theorem law_of_ae_kernel (hn : 0 < n) (hPos : 0 < base {true}) (hLtOne : base {true} < 1)
    (h : HasBernoulliKernelAE n base) :
    ∃ K : Set (BinaryShift n), NullMeasurableSet K ν ∧
      ∀ᵐ x ∂ν, x ∈ K ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K := by
  obtain ⟨K, _, hm, hLaw⟩ := h
  refine ⟨K, hm, ?_⟩
  filter_upwards [ae_freePart base hn hPos hLtOne, hLaw] with x hf hRule
  exact hRule hf

theorem kernel_density {K : Set (BinaryShift n)} (hn : 0 < n)
    (hK : NullMeasurableSet K ν)
    (hLaw : ∀ᵐ x ∂ν, x ∈ K ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K) :
    0 < (ν).real K ∧ (ν).real K < 1 := by
  have hZero : ν K ≠ 0 := by
    intro hK0
    have hOut := measure_eq_zero_iff_ae_notMem.mp hK0
    have hall : ∀ᵐ x ∂ν, ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K :=
      ae_all_iff.mpr fun i =>
        (shift_preserving base (FreeGroup.of i)).quasiMeasurePreserving.ae hOut
    have hf : ∀ᵐ _ ∂ν, False := by
      filter_upwards [hOut, hall, hLaw] with x hx hAll hEq
      exact hx (hEq.mpr hAll)
    have h0 : ν = 0 := by simpa using hf
    have h1 := congrArg (fun m : Measure (BinaryShift n) => m univ) h0
    simpa using h1
  have hComp : ν Kᶜ ≠ 0 := by
    intro hK0
    have hIn : ∀ᵐ x ∂ν, x ∈ K := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hK0] with x hx
      simpa using hx
    let i : Fin n := ⟨0,hn⟩
    have hShift := (shift_preserving base (FreeGroup.of i)).quasiMeasurePreserving.ae hIn
    have hf : ∀ᵐ _ ∂ν, False := by
      filter_upwards [hIn, hShift, hLaw] with x hx hs hEq
      exact (hEq.mp hx i) hs
    have h0 : ν = 0 := by simpa using hf
    have h1 := congrArg (fun m : Measure (BinaryShift n) => m univ) h0
    simpa using h1
  have hp : 0 < (ν).real K := ENNReal.toReal_pos hZero (measure_ne_top _ _)
  have hq : 0 < (ν).real Kᶜ := ENNReal.toReal_pos hComp (measure_ne_top _ _)
  have hSum := measureReal_add_measureReal_compl₀ hK
  rw [probReal_univ] at hSum
  exact ⟨hp, by linarith only [hSum, hq]⟩

theorem approximate_law {K A : Set (BinaryShift n)} (hK : NullMeasurableSet K ν)
    (hA : MeasurableSet A)
    (hLaw : ∀ᵐ x ∂ν, x ∈ K ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K) :
    (ν).real (violation A) ≤ (n + 1 : ℝ) * (ν).real (A ∆ K) := by
  classical
  let E := A ∆ K
  let E' (i : Fin n) := binaryRightShift (FreeGroup.of i) ⁻¹' E
  have hSubset : violation A ⊆ (E ∪ (⋃ i, E' i)) ∪ violation K := by
    intro x hx
    by_contra h
    simp only [mem_union, not_or, mem_iUnion, not_exists] at h
    have h0 : x ∈ A ↔ x ∈ K := by
      have hn := h.1.1
      change x ∉ A ∆ K at hn
      simp only [mem_symmDiff, not_or] at hn
      tauto
    have hN (i : Fin n) : binaryRightShift (FreeGroup.of i) x ∈ A ↔
        binaryRightShift (FreeGroup.of i) x ∈ K := by
      have hh := h.1.2 i
      change binaryRightShift (FreeGroup.of i) x ∉ A ∆ K at hh
      simp only [mem_symmDiff, not_or] at hh
      tauto
    have hGood : x ∈ K ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ K := by
      simpa [violation] using h.2
    apply hx
    exact h0.trans (hGood.trans (forall_congr' fun i => (hN i).not.symm))
  have hNull : (ν).real (violation K) = 0 := by
    have he : ν (violation K) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hLaw] with x hx
      exact fun h => h hx
    rw [measureReal_def, he, ENNReal.toReal_zero]
  have hEach (i : Fin n) : (ν).real (E' i) = (ν).real E :=
    (shift_preserving base (FreeGroup.of i)).measureReal_preimage (hA.nullMeasurableSet.symmDiff hK)
  calc
    (ν).real (violation A) ≤ (ν).real ((E ∪ ⋃ i, E' i) ∪ violation K) := measureReal_mono hSubset
    _ ≤ (ν).real (E ∪ ⋃ i, E' i) := by
      simpa only [hNull, add_zero] using (measureReal_union_le (μ := ν) (E ∪ ⋃ i, E' i) (violation K))
    _ ≤ (ν).real E + ∑ i, (ν).real (E' i) :=
      (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le E'))
    _ = _ := by simp [hEach, nsmul_eq_mul, E]; ring

/-- Markov's inequality for the number of events in a finite family. -/
theorem real_measure_large_count {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] (Q : I → Set Ω)
    (hQ : ∀ i, MeasurableSet (Q i)) (a : ℝ) (ha : 0 < a) :
    P.real {ω | a < (∑ i, (Q i).indicator (fun _ => (1:ℝ)) ω)} ≤
      (∑ i, P.real (Q i)) / a := by
  classical
  let f (i : I) (ω : Ω) := (Q i).indicator (fun _ => (1:ℝ)) ω
  let total (ω : Ω) := ∑ i, f i ω
  have hInt (i : I) : Integrable (f i) P :=
    (integrable_const (1 : ℝ)).indicator (hQ i)
  have hT : Integrable total P := integrable_finset_sum _ fun i _ => hInt i
  have hNonneg : 0 ≤ᵐ[P] total := Filter.Eventually.of_forall fun ω =>
    Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hAverage : (∫ ω, total ω ∂P) = ∑ i, P.real (Q i) := by
    simp only [total, integral_finset_sum _ (fun i _ => hInt i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f, integral_indicator_const, hQ]
  have hBound := mul_meas_ge_le_integral_of_nonneg hNonneg hT a
  rw [hAverage] at hBound
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) ha.le).trans hBound
  intro ω h
  change a ≤ total ω
  exact le_of_lt h

end BernoulliMeasure
end BorelGraphMission

end

section

/- From BorelGraphMission.PermutationKernels. -/

/-! Counting approximate kernels in finite permutation digraphs. -/

namespace BorelGraphMission
namespace PermutationKernels

open scoped symmDiff

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- The graph is specified by one permutation for each positive generator. -/
abbrev PermutationGraph (n : ℕ) (V : Type*) := Fin n → Equiv.Perm V

/-- The next application of the NOR equation to a tuple of vertex labels. -/
def nor (σ : PermutationGraph n V) (A : Finset V) : Finset V :=
  Finset.univ.filter fun x => ∀ i, σ i x ∉ A

abbrev ErrorSets (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) :=
  {E : Finset V // E.card ≤ r}

abbrev NearKernels (σ : PermutationGraph n V) (r : ℕ) :=
  {A : Finset V // (A ∆ nor σ A).card ≤ r}

private noncomputable def representative (V : Type*) [Fintype V] [DecidableEq V] (m : ℕ) :
    Finset V := by
  classical
  exact if h : ∃ A : Finset V, A.card = m then h.choose else ∅

private theorem card_representative (A : Finset V) : (representative V A.card).card = A.card := by
  classical
  have h : ∃ B : Finset V, B.card = A.card := ⟨A, rfl⟩
  simpa only [representative, dif_pos h] using h.choose_spec

private noncomputable def normalizeLabels (A : Finset V) : Equiv.Perm V :=
  (Equiv.Perm.exists_map_finset_eq A (representative V A.card) (card_representative A).symm).choose

private theorem normalized_membership (A : Finset V) (x : V) :
    normalizeLabels A x ∈ representative V A.card ↔ x ∈ A := by
  have h := (Equiv.Perm.exists_map_finset_eq A (representative V A.card)
    (card_representative A).symm).choose_spec
  change A.map (normalizeLabels A).toEmbedding = _ at h
  rw [← h, Finset.mem_map_equiv, Equiv.symm_apply_apply]

private noncomputable def normalizeGraph (σ : PermutationGraph n V) (A : Finset V) :
    PermutationGraph n V := fun i => (σ i).trans (normalizeLabels A)

private theorem nor_normalized (σ : PermutationGraph n V) (A : Finset V) :
    nor (normalizeGraph σ A) (representative V A.card) = nor σ A := by
  ext x
  simp only [nor, Finset.mem_filter, Finset.mem_univ, true_and, normalizeGraph,
    Equiv.trans_apply, normalized_membership]

/-- Postcompose every generator by a permutation sending the label set to a
fixed representative of its cardinality. The normalized graph preserves the
NOR output. Given it and the error set, recover the original labeling and
then the original graph. -/
theorem nearKernel_pair_count (r : ℕ) :
    Fintype.card (Σ σ : PermutationGraph n V, NearKernels σ r) ≤
      (Fintype.card V + 1) * (Fintype.card (PermutationGraph n V) * Fintype.card (ErrorSets V r)) := by
  classical
  let encode (p : Σ σ : PermutationGraph n V, NearKernels σ r) :
      Fin (Fintype.card V + 1) × (PermutationGraph n V × ErrorSets V r) :=
    (⟨p.2.val.card, Nat.lt_succ_of_le (Finset.card_le_univ p.2.val)⟩,
      normalizeGraph p.1 p.2.val, ⟨p.2.val ∆ nor p.1 p.2.val, p.2.property⟩)
  have hInject : Function.Injective encode := by
    rintro ⟨σ,A,hA⟩ ⟨τ,B,hB⟩ he
    have hCard : A.card = B.card := congrArg (fun p => p.1.val) he
    have hGraph : normalizeGraph σ A = normalizeGraph τ B := congrArg (fun p => p.2.1) he
    have hError : A ∆ nor σ A = B ∆ nor τ B := congrArg (fun p => p.2.2.val) he
    have hNor : nor σ A = nor τ B := by
      rw [← nor_normalized σ A, ← nor_normalized τ B, hGraph, hCard]
    rw [← hNor] at hError
    have heq : A = B := by
      simpa only [symmDiff_symmDiff_cancel_right] using
        congrArg (fun E : Finset V => E ∆ nor σ A) hError
    subst B
    have hστ : σ = τ := by
      funext i
      ext x
      apply (normalizeLabels A).injective
      exact congrArg (fun g : PermutationGraph n V => g i x) hGraph
    subst τ
    rfl
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective encode hInject

end PermutationKernels
end BorelGraphMission

end

section

/- From BorelGraphMission.ProbeConcentration. -/

/-! Concentration for disagreement with a fixed labeling on independent probes. -/

namespace BorelGraphMission.BernoulliMeasure

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

theorem measure_mismatch_le_exp {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : I → Ω → Bool}
    (hg : ∀ i, Measurable (g i)) (hi : iIndepFun g μ) (a : I → Bool)
    {δ : ℝ} (hδ : 0 ≤ δ) (hCard : 0 < Fintype.card I)
    (hMean : ∀ i, δ ≤ μ.real {ω | g i ω ≠ a i}) :
    μ.real {ω | (∑ i, if g i ω ≠ a i then (1 : ℝ) else 0) ≤ δ * Fintype.card I / 2}
      ≤ Real.exp (-(δ ^ 2 * Fintype.card I / 2)) := by
  classical
  let b (i : I) (value : Bool) : ℝ := if value ≠ a i then -1 else 0
  let Y (i : I) (ω : Ω) := b i (g i ω)
  let X (i : I) (ω : Ω) := Y i ω - ∫ z, Y i z ∂μ
  have hY (i : I) : Measurable (Y i) := (measurable_of_finite (b i)).comp (hg i)
  have hInd : iIndepFun X μ :=
    hi.comp (fun i value => b i value - ∫ z, Y i z ∂μ) (fun i => measurable_of_finite _)
  have hYbound (i : I) : ∀ᵐ ω ∂μ, Y i ω ∈ Icc (-1 : ℝ) 0 := by
    filter_upwards [] with ω
    by_cases h : g i ω = a i <;> simp [Y, b, h]
  have hConst : ((‖(0 : ℝ) - (-1)‖₊ / 2) ^ 2) = (1 / 4 : ℝ≥0) := by
    apply NNReal.eq
    push_cast
    norm_num
  have hSub (i : I) : HasSubgaussianMGF (X i) (1 / 4) μ := by
    rw [← hConst]
    exact hasSubgaussianMGF_of_mem_Icc (hY i).aemeasurable (hYbound i)
  have hInt (i : I) : (∫ z, Y i z ∂μ) = -μ.real {z | g i z ≠ a i} := by
    have hMeas : MeasurableSet {z | g i z ≠ a i} := (measurableSet_eq_fun (hg i) measurable_const).compl
    have hIndicat : Y i = {z | g i z ≠ a i}.indicator (fun _ => (-1 : ℝ)) := by
      funext ω
      simp [Y, b, Set.indicator]
    rw [hIndicat, integral_indicator_const _ hMeas]
    simp
  have hSum (ω : Ω) :
      ∑ i, X i ω =
        (∑ i, μ.real {z | g i z ≠ a i}) - ∑ i, if g i ω ≠ a i then (1 : ℝ) else 0 := by
    have hpt (i : I) :
        X i ω = μ.real {z | g i z ≠ a i} - if g i ω ≠ a i then (1 : ℝ) else 0 := by
      change Y i ω - (∫ z, Y i z ∂μ) = _
      rw [hInt]
      by_cases h : g i ω = a i <;> simp [Y, b, h]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib]
  have hMeanSum : δ * Fintype.card I ≤ ∑ i, μ.real {z | g i z ≠ a i} := by
    calc
      δ * Fintype.card I = ∑ _ : I, δ := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hMean i
  have hNonneg : 0 ≤ δ * Fintype.card I / 2 := by positivity
  have hHoeffding := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hInd
    (s := Finset.univ) (c := fun _ => (1 / 4 : ℝ≥0)) (fun i _ => hSub i) hNonneg
  have hDenom : (↑(∑ _ : I, (1 / 4 : ℝ≥0)) : ℝ) = Fintype.card I / 4 := by
    simp [nsmul_eq_mul, div_eq_mul_inv]
  have hExponent :
      -(δ * Fintype.card I / 2) ^ 2 / (2 * (Fintype.card I / 4 : ℝ))
        = -(δ ^ 2 * Fintype.card I / 2) := by
    have hCard' : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hCard.ne'
    field_simp; ring
  have hSubset :
      {ω | (∑ i, if g i ω ≠ a i then (1 : ℝ) else 0) ≤ δ * Fintype.card I / 2} ⊆
      {ω | δ * Fintype.card I / 2 ≤ ∑ i, X i ω} := by
    intro ω hω
    change (∑ i, if g i ω ≠ a i then (1 : ℝ) else 0) ≤ δ * Fintype.card I / 2 at hω
    change δ * Fintype.card I / 2 ≤ ∑ i, X i ω
    rw [hSum]
    linarith
  simp only [hDenom, hExponent] at hHoeffding
  exact (measureReal_mono (μ := μ) hSubset).trans hHoeffding

end BorelGraphMission.BernoulliMeasure

end

section

/- From BorelGraphMission.PermutationBernoulliEstimate. -/

/-! Few approximately legal labelings are inconsistent with locally generated random labels. -/

namespace BorelGraphMission
namespace BernoulliMeasure

open MeasureTheory ProbabilityTheory Set PermutationKernels
open scoped BigOperators symmDiff

theorem false_of_reliable_local_labels
    {Ω V P : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [Fintype P]
    {n r : ℕ} {δ : ℝ} {ν : Measure Ω} [IsProbabilityMeasure ν]
    (σ : PermutationGraph n V) (index : P → V)
    (coarse : P → Ω → Bool) (fine : Ω → Finset V)
    (hFine : ∀ x : V, MeasurableSet {s | x ∈ fine s})
    (hCoarse : ∀ i, Measurable (coarse i)) (hInd : iIndepFun coarse ν)
    (hr : 0 < r) (hδ : 0 < δ) (hP : 0 < Fintype.card P)
    (hError : ∑ x : V, ν.real {s | x ∈ fine s ∆ nor σ (fine s)} ≤ (r : ℝ) / 8)
    (hClose : ∀ i, ν.real {s | coarse i s ≠ decide (index i ∈ fine s)} ≤ δ / 16)
    (hMarginal : ∀ i (b : Bool), δ ≤ ν.real {s | coarse i s ≠ b})
    (hFew : (Fintype.card (NearKernels σ r) : ℝ) *
        Real.exp (-(δ ^ 2 * Fintype.card P / 2)) < 1 / 4) :
    False := by
  classical
  let err (s : Ω) := fine s ∆ nor σ (fine s)
  let tooManyErrors : Set Ω := {s | r < (err s).card}
  have hErrMeas (x : V) : MeasurableSet {s | x ∈ err s} := by
    have he : {s | x ∈ err s} =
        {s | x ∈ fine s} ∆ (⋂ i : Fin n, {s | σ i x ∈ fine s}ᶜ) := by
      ext s
      simp [err, nor, Finset.mem_symmDiff, mem_symmDiff]
    rw [he]
    exact (hFine x).symmDiff (MeasurableSet.iInter fun i => (hFine (σ i x)).compl)
  have hErrCount (s : Ω) : (∑ x : V, {t | x ∈ err t}.indicator (fun _ => (1:ℝ)) s) =
      ((err s).card : ℝ) := by
    have hu : Finset.univ.filter (fun x => x ∈ err s) = err s := by
      ext x
      simp
    simp only [Set.indicator, mem_setOf_eq]
    rw [← Finset.sum_filter, hu]
    simp
  have hErrProb : ν.real tooManyErrors ≤ 1 / 8 := by
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    have h := real_measure_large_count (P := ν) (fun x => {s | x ∈ err s}) hErrMeas r hr'
    have he : {s | (r : ℝ) <
        ∑ x : V, {t | x ∈ err t}.indicator (fun _ => (1:ℝ)) s} = tooManyErrors := by
      ext s
      simpa only [tooManyErrors, mem_setOf_eq, hErrCount, Nat.cast_lt]
    rw [he] at h
    apply h.trans
    apply (div_le_iff₀ hr').mpr
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hError
  let far (s : Ω) : ℝ := ∑ i : P, if coarse i s ≠ decide (index i ∈ fine s) then 1 else 0
  let a : ℝ := δ * Fintype.card P / 2
  let tooFar : Set Ω := {s | a < far s}
  have ha : 0 < a := by dsimp [a]; positivity
  have hFineBool (i : P) : Measurable (fun s => decide (index i ∈ fine s)) := by
    apply measurable_to_countable' 
    intro b
    cases b
    · convert (hFine (index i)).compl using 1
      ext s
      by_cases hs : index i ∈ fine s <;> simp [hs]
    · convert hFine (index i) using 1
      ext s
      simp
  have hFarMeas (i : P) : MeasurableSet {s | coarse i s ≠ decide (index i ∈ fine s)} :=
    (measurableSet_eq_fun (hCoarse i) (hFineBool i)).compl
  have hFarProb : ν.real tooFar ≤ 1 / 8 := by
    have h := real_measure_large_count (P := ν)
      (fun i => {s | coarse i s ≠ decide (index i ∈ fine s)}) hFarMeas a ha
    change ν.real tooFar ≤ _
    simp only [Set.indicator, mem_setOf_eq] at h
    refine h.trans ?_
    apply (div_le_iff₀ ha).mpr
    calc
      _ ≤ ∑ _ : P, δ / 16 := Finset.sum_le_sum fun i _ => hClose i
      _ = _ := by simp [a, nsmul_eq_mul]; ring
  let close (A : NearKernels σ r) : Set Ω :=
    {s | ∑ i : P, (if coarse i s ≠ decide (index i ∈ A.val) then (1:ℝ) else 0) ≤ a}
  have hCloseProb : ν.real (⋃ A, close A) < 1/4 := by
    have hA (A : NearKernels σ r) : ν.real (close A) ≤
        Real.exp (-(δ ^ 2 * Fintype.card P / 2)) :=
      measure_mismatch_le_exp hCoarse hInd
        (fun i => decide (index i ∈ A.val)) hδ.le hP (fun i => hMarginal i _)
    calc
      _ ≤ ∑ A, ν.real (close A) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : NearKernels σ r, Real.exp (-(δ ^ 2 * Fintype.card P / 2)) :=
        Finset.sum_le_sum fun A _ => hA A
      _ < _ := by simpa [nsmul_eq_mul] using hFew
  have hCover : (univ : Set Ω) ⊆ (tooManyErrors ∪ tooFar) ∪ ⋃ A, close A := by
    intro s _
    by_cases he : s ∈ tooManyErrors
    · exact Or.inl (Or.inl he)
    · by_cases hf : s ∈ tooFar
      · exact Or.inl (Or.inr hf)
      · have hValid : (err s).card ≤ r := le_of_not_gt he
        have hMatch : far s ≤ a := le_of_not_gt hf
        exact Or.inr (mem_iUnion.mpr ⟨⟨fine s, hValid⟩, hMatch⟩)
  have hOne : (1:ℝ) ≤ ν.real tooManyErrors + ν.real tooFar + ν.real (⋃ A, close A) := by
    have h := (measureReal_mono (μ := ν) hCover).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    simpa only [probReal_univ] using h
  linarith only [hOne, hErrProb, hFarProb, hCloseProb]

end BernoulliMeasure
end BorelGraphMission

end

section

/- From BorelGraphMission.PermutationWalk. -/

/-! Finite permutation digraphs in which most finite word neighborhoods are injective. -/

namespace BorelGraphMission
namespace PermutationKernels

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

abbrev SignedGenerator (n : ℕ) := Fin n × Bool

def signedPerm (σ : PermutationGraph n V) (a : SignedGenerator n) : Equiv.Perm V :=
  if a.2 then σ a.1 else (σ a.1).symm

def walk (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V) : ℕ → V
  | 0 => x
  | k + 1 => match w[k]? with
    | .none => walk σ w x k
    | .some a => signedPerm σ a (walk σ w x k)

@[simp] theorem walk_zero (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V) :
    walk σ w x 0 = x := rfl

theorem walk_succ (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V)
    {k : ℕ} (hk : k < w.length) :
    walk σ w x (k + 1) = signedPerm σ w[k] (walk σ w x k) := by
  simp only [walk, List.getElem?_eq_getElem hk]

def reduced (w : List (SignedGenerator n)) : Prop :=
  ∀ k (hk : k + 1 < w.length), w[k].1 = w[k+1].1 → w[k].2 = w[k+1].2

def rewire (σ : PermutationGraph n V) (a : SignedGenerator n) (v b : V) :
    PermutationGraph n V :=
  Function.update σ a.1
    (if a.2 then (σ a.1).trans (Equiv.swap v b) else (Equiv.swap v b).trans (σ a.1))

theorem signedPerm_rewire_self (σ : PermutationGraph n V) (a : SignedGenerator n) (v b x : V) :
    signedPerm (rewire σ a v b) a x = Equiv.swap v b (signedPerm σ a x) := by
  rcases a with ⟨i, pos⟩
  cases pos <;> simp [rewire, signedPerm, Equiv.symm_trans_apply]

theorem signedPerm_rewire_opposite (σ : PermutationGraph n V) (a c : SignedGenerator n)
    (h : a.1 = c.1) (h' : a.2 ≠ c.2) (v b x : V) :
    signedPerm (rewire σ a v b) c x = signedPerm σ c (Equiv.swap v b x) := by
  rcases a with ⟨i, pos⟩
  rcases c with ⟨j, sign⟩
  change i = j at h
  subst j
  cases pos <;> cases sign <;> simp_all [rewire, signedPerm, Equiv.symm_trans_apply]

theorem signedPerm_rewire_other (σ : PermutationGraph n V) (a c : SignedGenerator n)
    (h : a.1 ≠ c.1) (v b x : V) :
    signedPerm (rewire σ a v b) c x = signedPerm σ c x := by
  simp [rewire, signedPerm, Function.update_of_ne h.symm]

theorem signedPerm_opposite (σ : PermutationGraph n V) (a c : SignedGenerator n)
    (h : a.1 = c.1) (h' : a.2 ≠ c.2) (x : V) :
    signedPerm σ a (signedPerm σ c x) = x := by
  rcases a with ⟨i, pos⟩
  rcases c with ⟨j, sign⟩
  change i = j at h
  subst j
  cases pos <;> cases sign <;> simp_all [signedPerm]

theorem rewire_involutive (a : SignedGenerator n) (v b : V) :
    Function.Involutive (fun σ : PermutationGraph n V => rewire σ a v b) := by
  intro σ
  funext i
  by_cases hi : i = a.1
  · subst i
    cases h : a.2 <;> ext x <;> simp [rewire, h, Equiv.swap_apply_self]
  · simp [rewire, Function.update_of_ne hi]

theorem first_repeat_rewire (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V)
    {k j : ℕ} (hk : k < w.length) (hj : j ≤ k)
    (hReduced : reduced w)
    (hDistinct : ∀ p q : ℕ, p ≤ k → q ≤ k → walk σ w x p = walk σ w x q → p = q)
    (hRepeat : walk σ w x (k + 1) = walk σ w x j)
    (b : V) (hfresh : ∀ p ≤ k, walk σ w x p ≠ b) :
    let τ := rewire σ w[k] (walk σ w x j) b
    (∀ p ≤ k, walk τ w x p = walk σ w x p) ∧ walk τ w x (k + 1) = b := by
  let a := w[k]
  let z := walk σ w x j
  let τ := rewire σ a z b
  change (∀ p ≤ k, walk τ w x p = walk σ w x p) ∧ _
  have hStep : z = signedPerm σ a (walk σ w x k) := hRepeat.symm.trans (walk_succ σ w x hk)
  have hPrefix (p : ℕ) (hp : p ≤ k) : walk τ w x p = walk σ w x p := by
    induction p with
    | zero => rfl
    | succ p ih =>
      have hp' : p < w.length := by omega
      rw [walk_succ τ w x hp', walk_succ σ w x hp', ih (by omega)]
      let c := w[p]
      change signedPerm τ c (walk σ w x p) = signedPerm σ c (walk σ w x p)
      by_cases hLetter : a.1 = c.1
      · by_cases hSign : a.2 = c.2
        · have he : a = c := Prod.ext hLetter hSign
          rw [← he, signedPerm_rewire_self]
          apply Equiv.swap_apply_of_ne_of_ne
          · intro heq
            have hpEq : walk σ w x p = walk σ w x k :=
              (signedPerm σ a).injective (heq.trans hStep)
            have := hDistinct p k (by omega) le_rfl hpEq
            omega
          · have h := hfresh (p + 1) hp
            rw [walk_succ σ w x hp'] at h
            change signedPerm σ c (walk σ w x p) ≠ b at h
            simpa only [← he] using h
        · rw [signedPerm_rewire_opposite σ a c hLetter hSign]
          congr 1
          apply Equiv.swap_apply_of_ne_of_ne
          · intro heq
            have hAp : signedPerm σ a (walk σ w x (p + 1)) = walk σ w x p := by
              rw [walk_succ σ w x hp']
              exact signedPerm_opposite σ a c hLetter hSign _
            have hpEq : walk σ w x (p + 1) = walk σ w x k :=
              (signedPerm σ a).injective (hAp.trans (heq.trans hStep))
            have hSame := hDistinct (p + 1) k hp le_rfl hpEq
            apply hSign
            have heWord : w[p + 1]'(by omega) = a := by
              dsimp [a]
              congr
            have hs := hReduced p (by omega) (hLetter.symm.trans (congrArg Prod.fst heWord).symm)
            exact ((congrArg Prod.snd heWord).symm.trans hs.symm)
          · exact hfresh p (by omega)
      · exact signedPerm_rewire_other σ a c hLetter z b _
  refine ⟨hPrefix, ?_⟩
  change walk τ w x (k + 1) = b
  rw [walk_succ τ w x hk, hPrefix k le_rfl, signedPerm_rewire_self, ← hStep, Equiv.swap_apply_left]

end PermutationKernels
end BorelGraphMission

end

section

/- From BorelGraphMission.PermutationLocalModel. -/

namespace BorelGraphMission
namespace PermutationKernels

open Function

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

private theorem first_repeat (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V)
    (hw : 0 < w.length) (hFix : walk σ w x w.length = x) :
    ∃ (k j : ℕ), k < w.length ∧ j ≤ k ∧
      (∀ p q : ℕ, p ≤ k → q ≤ k → walk σ w x p = walk σ w x q → p = q) ∧
      walk σ w x (k + 1) = walk σ w x j := by
  classical
  have hExists : ∃ s : ℕ, ∃ j < s, walk σ w x s = walk σ w x j := ⟨_, 0, hw, hFix⟩
  let s := Nat.find hExists
  obtain ⟨j, hj, hEq⟩ := Nat.find_spec hExists
  have hLen : s ≤ w.length := Nat.find_min' hExists ⟨0, hw, hFix⟩
  have hPos : 0 < s := Nat.zero_lt_of_lt hj
  refine ⟨s-1, j, by omega, by omega, ?_, ?_⟩
  · intro p q hp hq hpq
    rcases lt_trichotomy p q with hlt | he | hgt
    · have hs : s ≤ q := Nat.find_min' hExists ⟨p, hlt, hpq.symm⟩
      omega
    · exact he
    · have hs : s ≤ p := Nat.find_min' hExists ⟨q, hgt, hpq⟩
      omega
  · rw [show s - 1 + 1 = s by omega]
    exact hEq

/-- The number of assignments of the generators for which traversing a
nonempty reduced word returns to a prescribed vertex is at most a constant
times the total number of assignments divided by the number of vertices
outside the word-length bound. -/
theorem fixed_walk_count (w : List (SignedGenerator n)) (x : V)
    (hw : 0 < w.length) (hred : reduced w) :
    Nat.card {σ : PermutationGraph n V // walk σ w x w.length = x} *
        (Fintype.card V - w.length) ≤
      Nat.card (PermutationGraph n V) * (w.length * w.length) := by
  classical
  let G := PermutationGraph n V
  let Bad := {σ : G // walk σ w x w.length = x}
  choose k j hk hj hD hR using fun σ : Bad => first_repeat σ.val w x hw σ.property
  have hFresh (σ : Bad) : ∃ e : Fin (Fintype.card V - w.length) ↪ V,
      ∀ b p, p ≤ k σ → walk σ.val w x p ≠ e b := by
    let U : Finset V := Finset.univ.image (fun p : Fin (k σ + 1) => walk σ.val w x p.val)
    have hUi : Injective (fun p : Fin (k σ + 1) => walk σ.val w x p.val) := by
      intro p q he
      exact Fin.ext (hD σ p.val q.val (by omega) (by omega) he)
    have hU : U.card = k σ + 1 := by
      rw [Finset.card_image_of_injective _ hUi, Finset.card_univ, Fintype.card_fin]
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin (Fintype.card V - w.length)) (s := Uᶜ) (by
        rw [Fintype.card_fin, Finset.card_compl, hU]
        have := hk σ
        omega)
    refine ⟨e, fun b p hp hf => ?_⟩
    have hOut : e b ∈ Uᶜ := he (Set.mem_range_self b)
    exact (Finset.mem_compl.mp hOut)
      (Finset.mem_image.mpr ⟨⟨p, by omega⟩, Finset.mem_univ _, hf⟩)
  choose e hE using hFresh
  let head (σ : Bad) := w.get ⟨k σ, hk σ⟩
  let out (σ : Bad) (b : Fin (Fintype.card V - w.length)) :=
    rewire σ.val (head σ) (walk σ.val w x (j σ)) (e σ b)
  have hOut (σ : Bad) (b : Fin (Fintype.card V - w.length)) :
      (∀ p ≤ k σ, walk (out σ b) w x p = walk σ.val w x p) ∧
      walk (out σ b) w x (k σ + 1) = e σ b :=
    first_repeat_rewire σ.val w x (hk σ) (hj σ) hred (hD σ) (hR σ) (e σ b) (hE σ b)
  let encode (p : Bad × Fin (Fintype.card V - w.length)) :
      G × (Fin w.length × Fin w.length) :=
    (out p.1 p.2, ⟨k p.1, hk p.1⟩, ⟨j p.1, by have := hk p.1; have := hj p.1; omega⟩)
  have hInject : Injective encode := by
    rintro ⟨σ,b⟩ ⟨τ,c⟩ he
    have ho : out σ b = out τ c := congrArg Prod.fst he
    have hK : k σ = k τ := congrArg (fun p => p.2.1.val) he
    have hJ : j σ = j τ := congrArg (fun p => p.2.2.val) he
    have hHead : head σ = head τ := congrArg w.get (Fin.ext hK)
    have hTarget : walk σ.val w x (j σ) = walk τ.val w x (j τ) := by
      rw [← (hOut σ b).1 _ (hj σ), ← (hOut τ c).1 _ (hj τ), ho, hJ]
    have hNew : e σ b = e τ c := by
      rw [← (hOut σ b).2, ← (hOut τ c).2, ho, hK]
    have hPerm : σ.val = τ.val := by
      have he' : rewire σ.val (head σ) (walk σ.val w x (j σ)) (e σ b) =
          rewire τ.val (head τ) (walk τ.val w x (j τ)) (e τ c) := ho
      rw [hHead, hTarget, hNew] at he'
      exact (rewire_involutive _ _ _).injective he'
    have hστ : σ = τ := Subtype.ext hPerm
    subst τ
    exact Prod.ext rfl ((e σ).injective hNew)
  letI : Fintype Bad := Fintype.ofFinite _
  have hcount := Fintype.card_le_of_injective encode hInject
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] using hcount

/-- The permutation action of the free group determined by the generator maps. -/
def eval (σ : PermutationGraph n V) : FreeGroup (Fin n) →* Equiv.Perm V :=
  FreeGroup.lift σ

@[simp] theorem eval_gen (σ : PermutationGraph n V) (i : Fin n) :
    eval σ (FreeGroup.of i) = σ i := FreeGroup.lift_apply_of

private theorem walk_eq_fold (σ : PermutationGraph n V) (w : List (SignedGenerator n)) (x : V)
    (k : ℕ) (hk : k ≤ w.length) :
    walk σ w x k = (w.take k).foldl (fun v a => signedPerm σ a v) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk_succ σ w x (by omega), ih (by omega), List.take_succ_eq_append_getElem (by omega)]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem prod_signed_eq_fold (σ : PermutationGraph n V) (w : List (SignedGenerator n))
    (x : V) : (w.map (signedPerm σ)).prod x =
      w.foldr (fun a v => signedPerm σ a v) x := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

theorem eval_eq_walk (σ : PermutationGraph n V) (g : FreeGroup (Fin n)) (x : V) :
    eval σ g x = walk σ g.toWord.reverse x g.toWord.length := by
  rw [walk_eq_fold σ g.toWord.reverse x _ (by simp),
    show g.toWord.reverse.take g.toWord.length = g.toWord.reverse by simp, List.foldl_reverse,
    ← prod_signed_eq_fold]
  have h := FreeGroup.lift_mk (f := σ) (L := g.toWord)
  rw [FreeGroup.mk_toWord] at h
  change eval σ g = _ at h
  rw [h]
  congr 2
  apply List.map_congr_left
  intro a _
  rcases a with ⟨i, b⟩
  cases b <;> rfl

theorem fixed_word_count (g : FreeGroup (Fin n)) (hg : g ≠ 1) (x : V) :
    Nat.card {σ : PermutationGraph n V // eval σ g x = x} *
        (Fintype.card V - g.toWord.length) ≤
      Nat.card (PermutationGraph n V) * (g.toWord.length * g.toWord.length) := by
  let w := g.toWord.reverse
  have hw : 0 < w.length := by
    have h : g.toWord ≠ [] := fun e => hg (FreeGroup.toWord_eq_nil_iff.mp e)
    simpa [w, List.length_pos_iff] using h
  have hReduced : reduced w := by
    have h := FreeGroup.isReduced_toWord (x := g)
    unfold FreeGroup.IsReduced at h
    have h' : w.IsChain (fun a b => a.1 = b.1 → a.2 = b.2) := by
      apply List.isChain_reverse.mpr
      exact h.imp fun _ _ hab e => (hab e.symm).symm
    exact List.isChain_iff_getElem.mp h'
  have hcount := fixed_walk_count w x hw hReduced
  simpa only [w, eval_eq_walk, List.length_reverse] using hcount

end PermutationKernels
end BorelGraphMission

end

section

/- From BorelGraphMission.PermutationProbes. -/

/-! Packing disjoint finite probes and evaluating independent product seeds on them. -/
set_option autoImplicit false

namespace BorelGraphMission.PermutationKernels

open Function Set
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

universe u

variable {V : Type u} [DecidableEq V] {n : ℕ}
variable (σ : PermutationGraph n V) (I : Finset (FreeGroup (Fin n)))

/-- The vertices read by the translations from a finite word support. -/
def probeSupport (x : V) : Finset V := I.image (fun g => eval σ g x)

private def conflicts (x : V) : Finset V :=
  (I ×ˢ I).image (fun p => (eval σ p.2).symm (eval σ p.1 x))

private theorem mem_conflicts_of_not_disjoint {x y : V}
    (h : ¬ Disjoint (probeSupport σ I x) (probeSupport σ I y)) :
    y ∈ conflicts σ I x := by
  obtain ⟨z, hz₁, hz₂⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨a, ha, he₁⟩ := Finset.mem_image.mp hz₁
  obtain ⟨b, hb, he₂⟩ := Finset.mem_image.mp hz₂
  refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
  simp [he₁, ← he₂]

private theorem card_closed_conflicts_le (x : V) :
    (insert x (conflicts σ I x)).card ≤ max 1 (I.card * I.card) := by
  by_cases hI : I.Nonempty
  · obtain ⟨g, hg⟩ := hI
    have hx : x ∈ conflicts σ I x :=
      Finset.mem_image.mpr ⟨(g, g), Finset.mem_product.mpr ⟨hg, hg⟩, by simp⟩
    rw [Finset.insert_eq_of_mem hx]
    exact (Finset.card_image_le.trans_eq (Finset.card_product I I)).trans (le_max_right _ _)
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    simp [conflicts, he]

/-- A greedy packing loses at most the square of the support size per selected
center, or one vertex per center when the support is empty. -/
theorem exists_disjoint_probe_packing (U : Finset V) :
    ∃ P : Finset V, P ⊆ U ∧
      (P : Set V).Pairwise (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)) ∧
      U.card ≤ max 1 (I.card * I.card) * P.card := by
  classical
  let K := max 1 (I.card * I.card)
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U.Nonempty
    · obtain ⟨x, hx⟩ := hu
      let C := insert x (conflicts σ I x)
      let R := U \ C
      have hRC : R ⊂ U :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h =>
          (Finset.mem_sdiff.mp (h.symm ▸ hx)).2 (Finset.mem_insert_self _ _)⟩
      obtain ⟨P, hP, hpair, hcount⟩ := ih R hRC
      have hxP : x ∉ P := fun h => (Finset.mem_sdiff.mp (hP h)).2 (Finset.mem_insert_self _ _)
      have hcD (y : V) (hy : y ∈ P) :
          Disjoint (probeSupport σ I x) (probeSupport σ I y) := by
        by_contra h
        exact (Finset.mem_sdiff.mp (hP hy)).2
          (Finset.mem_insert_of_mem (mem_conflicts_of_not_disjoint σ I h))
      refine ⟨insert x P, Finset.insert_subset_iff.mpr ⟨hx, hP.trans Finset.sdiff_subset⟩,
        ?_, ?_⟩
      · intro y hy z hz hne
        change y ∈ insert x P at hy
        change z ∈ insert x P at hz
        rcases Finset.mem_insert.mp hy with rfl | hyP <;>
          rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact (hne rfl).elim
        · exact hcD z hzP
        · exact (hcD y hyP).symm
        · exact hpair hyP hzP hne
      · calc
          U.card ≤ R.card + C.card := Finset.card_le_card_sdiff_add_card
          _ ≤ K * P.card + K := Nat.add_le_add hcount (card_closed_conflicts_le σ I x)
          _ = K * (insert x P).card := by rw [Finset.card_insert_of_notMem hxP, Nat.mul_succ]
    · have he : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
      subst U
      exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩

/-- Restrict a seed assignment on the vertex set to the translates of one center. -/
def probe (x : V) (s : V → Bool) (g : I) : Bool :=
  s (eval σ g.val x)

omit [DecidableEq V] in
theorem measurable_probe (x : V) : Measurable (probe σ I x) :=
  measurable_pi_lambda _ fun g => measurable_pi_apply (eval σ g.val x)

omit [DecidableEq V] in
/-- If all words in the probe reach distinct vertices, its law is the product
seed law on the word support. -/
theorem probe_map_infinitePi (base : Measure Bool) [IsProbabilityMeasure base] (x : V)
    (hinj : Injective (fun g : I => eval σ g.val x)) :
    (Measure.infinitePi (fun _ : V => base)).map (probe σ I x) =
      Measure.infinitePi (fun _ : I => base) :=
  Measure.map_infinitePi_infinitePi_of_inj hinj

/-- Disjoint probes with distinct coordinates have the joint law of independent
samples from the product seed law on the word support. -/
theorem probes_joint_map (P : Finset V) (base : Measure Bool) [IsProbabilityMeasure base]
    (hpair : (P : Set V).Pairwise
      (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)))
    (hinj : ∀ x ∈ P, Injective (fun g : I => eval σ g.val x)) :
    (Measure.infinitePi (fun _ : V => base)).map
        (fun s (x : P) => probe σ I x.val s) =
      Measure.infinitePi (fun _ : P => Measure.infinitePi (fun _ : I => base)) := by
  let loc (p : Sigma (fun _ : P => I)) : V := eval σ p.2.val p.1.val
  have hloc : Injective loc := by
    rintro ⟨x, g⟩ ⟨y, h⟩ he
    by_cases hxy : x = y
    · subst y
      exact congrArg (Sigma.mk x) (hinj x.val x.property he)
    · have hxy' : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
      have hd := hpair x.property y.property hxy'
      have hg' : eval σ g.val x.val ∈ probeSupport σ I x.val :=
        Finset.mem_image_of_mem _ g.property
      have hh' : eval σ g.val x.val ∈ probeSupport σ I y.val :=
        Finset.mem_image.mpr ⟨h.val, h.property, he.symm⟩
      exact (Finset.disjoint_left.mp hd hg' hh').elim
  let flat (s : V → Bool) : (Sigma (fun _ : P => I)) → Bool := fun p => s (loc p)
  have hflat : (Measure.infinitePi (fun _ : V => base)).map flat =
      Measure.infinitePi (fun _ : Sigma (fun _ : P => I) => base) :=
    Measure.map_infinitePi_infinitePi_of_inj hloc
  have hfm : Measurable flat := measurable_pi_lambda _ fun p => measurable_pi_apply (loc p)
  change (Measure.infinitePi (fun _ : V => base)).map
      (MeasurableEquiv.piCurry (fun (_ : P) (_ : I) => Bool) ∘ flat) = _
  rw [← Measure.map_map (MeasurableEquiv.piCurry (fun (_ : P) (_ : I) => Bool)).measurable hfm,
    hflat]
  exact Measure.infinitePi_map_piCurry (fun (_ : P) (_ : I) => base)

/-- Membership in any finite-probe event gives independent bits over a disjoint packing. -/
theorem probes_event_independent (P : Finset V) (base : Measure Bool) [IsProbabilityMeasure base]
    (hpair : (P : Set V).Pairwise
      (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)))
    (hinj : ∀ x ∈ P, Injective (fun g : I => eval σ g.val x))
    (S : Set (I → Bool)) :
    iIndepFun (fun (x : P) s => @decide _ (Classical.propDecidable (probe σ I x.val s ∈ S)))
      (Measure.infinitePi (fun _ : V => base)) := by
  classical
  have hprobe : iIndepFun (fun (x : P) s => probe σ I x.val s)
      (Measure.infinitePi (fun _ : V => base)) := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map (fun x : P => measurable_probe σ I x.val)).mpr ?_
    rw [probes_joint_map σ I P base hpair hinj]
    simp_rw [fun x : P => probe_map_infinitePi σ I base x.val (hinj x.val x.property)]
  exact hprobe.comp (fun _ v => decide (v ∈ S)) (fun _ => measurable_of_countable _)

/-- The event that each disjoint probe lies in its prescribed set factors as a product. -/
theorem probes_events_measure (P : Finset V) (base : Measure Bool) [IsProbabilityMeasure base]
    (hpair : (P : Set V).Pairwise
      (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)))
    (hinj : ∀ x ∈ P, Injective (fun g : I => eval σ g.val x))
    (S : P → Set (I → Bool)) :
    (Measure.infinitePi (fun _ : V => base)) {s | ∀ x : P, probe σ I x.val s ∈ S x} =
      ∏ x : P, Measure.infinitePi (fun _ : I => base) (S x) := by
  let μ := Measure.infinitePi (fun _ : V => base)
  let ν := Measure.infinitePi (fun _ : I => base)
  let F (s : V → Bool) (x : P) := probe σ I x.val s
  have hS (x : P) : MeasurableSet (S x) := (S x).to_countable.measurableSet
  have hFm : Measurable F := measurable_pi_lambda _ fun x => measurable_probe σ I x.val
  have hSm : MeasurableSet (Set.univ.pi S) :=
    MeasurableSet.pi Set.countable_univ fun x _ => hS x
  have hset : {s | ∀ x : P, probe σ I x.val s ∈ S x} = F ⁻¹' (Set.univ.pi S) := by
    ext s
    simp [F]
  rw [hset, ← Measure.map_apply hFm hSm]
  change μ.map F _ = _
  have hm : μ.map F = Measure.infinitePi (fun _ : P => ν) :=
    probes_joint_map σ I P base hpair hinj
  rw [hm]
  simpa using (Measure.infinitePi_pi (fun _ : P => ν) (s := Finset.univ)
    (t := S) (fun x _ => hS x))

/-- The event that every disjoint probe lies in the same set factors as a power. -/
theorem probes_all_events_measure (P : Finset V) (base : Measure Bool) [IsProbabilityMeasure base]
    (hpair : (P : Set V).Pairwise
      (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)))
    (hinj : ∀ x ∈ P, Injective (fun g : I => eval σ g.val x))
    (S : Set (I → Bool)) :
    (Measure.infinitePi (fun _ : V => base)) {s | ∀ x : P, probe σ I x.val s ∈ S} =
      (Measure.infinitePi (fun _ : I => base) S) ^ P.card := by
  simpa using probes_events_measure σ I P base hpair hinj (fun _ => S)

/-- If neither output label has probability exceeding q, then matching any given
pattern of output labels on the packed probes has probability at most q to the
power of the packing size. -/
theorem probes_label_pattern_measure_le (P : Finset V) (base : Measure Bool)
    [IsProbabilityMeasure base]
    (hpair : (P : Set V).Pairwise
      (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)))
    (hinj : ∀ x ∈ P, Injective (fun g : I => eval σ g.val x))
    (S : Set (I → Bool)) (a : P → Bool) (q : ℝ≥0∞)
    (hS : Measure.infinitePi (fun _ : I => base) S ≤ q)
    (hSc : Measure.infinitePi (fun _ : I => base) Sᶜ ≤ q) :
    (Measure.infinitePi (fun _ : V => base))
        {s | ∀ x : P, @decide _ (Classical.propDecidable (probe σ I x.val s ∈ S)) = a x} ≤
      q ^ P.card := by
  classical
  let T (x : P) := if a x then S else Sᶜ
  have hE : {s | ∀ x : P, decide (probe σ I x.val s ∈ S) = a x} =
      {s | ∀ x : P, probe σ I x.val s ∈ T x} := by
    ext s
    apply forall_congr'
    intro x
    cases h : a x <;> simp [T, h]
  rw [hE, probes_events_measure σ I P base hpair hinj]
  calc
    (∏ x : P, Measure.infinitePi (fun _ : I => base) (T x)) ≤ ∏ _x : P, q :=
      Finset.prod_le_prod' fun x _ => by
        cases h : a x
        · simpa [T, h] using hSc
        · simpa [T, h] using hS
    _ = q ^ P.card := by simp

end BorelGraphMission.PermutationKernels

end

section

/- From BorelGraphMission.PermutationLabels. -/

/-! Transferring cylinder event probabilities to finite permutation models. -/

set_option autoImplicit false

namespace BorelGraphMission.PermutationKernels

open Set Function MeasureTheory
open scoped ENNReal symmDiff

universe u

variable {n : ℕ} {V : Type u}

/-- Read the seeds at translates of a center as a configuration of the free shift. -/
def pullback (σ : PermutationGraph n V) (s : V → Bool) (x : V) : BinaryShift n :=
  fun g => s (eval σ g x)

theorem measurable_pullback (σ : PermutationGraph n V) (x : V) :
    Measurable (fun s => pullback σ s x) :=
  measurable_pi_lambda _ fun g => measurable_pi_apply (eval σ g x)

theorem pullback_mul (σ : PermutationGraph n V) (s : V → Bool) (x : V)
    (g : FreeGroup (Fin n)) :
    pullback σ s (eval σ g x) = binaryRightShift g (pullback σ s x) := by
  funext h
  simp only [pullback, binaryRightShift, map_mul]
  rfl

@[simp] theorem pullback_generator (σ : PermutationGraph n V) (s : V → Bool) (x : V)
    (i : Fin n) :
    pullback σ s (σ i x) = binaryRightShift (FreeGroup.of i) (pullback σ s x) := by
  simpa only [eval_gen] using pullback_mul σ s x (FreeGroup.of i)

/-- An event depends on a support if agreeing on the support preserves membership. -/
def DependsOn (I : Finset (FreeGroup (Fin n))) (E : Set (BinaryShift n)) : Prop :=
  ∀ x y : BinaryShift n, (∀ g ∈ I, x g = y g) → (x ∈ E ↔ y ∈ E)

theorem DependsOn.mono {I J : Finset (FreeGroup (Fin n))} {E : Set (BinaryShift n)}
    (hE : DependsOn I E) (hIJ : I ⊆ J) : DependsOn J E := by
  intro x y h
  exact hE x y (fun g hg => h g (hIJ hg))

theorem DependsOn.compl {I : Finset (FreeGroup (Fin n))} {E : Set (BinaryShift n)}
    (hE : DependsOn I E) : DependsOn I Eᶜ :=
  fun x y h => (hE x y h).not

theorem DependsOn.symmDiff {I J : Finset (FreeGroup (Fin n))}
    {E F : Set (BinaryShift n)} (hE : DependsOn I E) (hF : DependsOn J F) :
    DependsOn (I ∪ J) (E ∆ F) := by
  intro x y h
  have h₁ := hE x y (fun g hg => h g (Finset.mem_union_left J hg))
  have h₂ := hF x y (fun g hg => h g (Finset.mem_union_right I hg))
  simp only [Set.mem_symmDiff]
  tauto

def supportRestriction (I : Finset (FreeGroup (Fin n))) (x : BinaryShift n) : I → Bool :=
  fun g => x g.val

def extendByFalse (I : Finset (FreeGroup (Fin n))) (v : I → Bool) : BinaryShift n :=
  fun g => if hg : g ∈ I then v ⟨g, hg⟩ else false

/-- The finite event associated with a supported cylinder event. -/
def supportEvent (I : Finset (FreeGroup (Fin n))) (E : Set (BinaryShift n)) : Set (I → Bool) :=
  extendByFalse I ⁻¹' E

theorem measurable_supportRestriction (I : Finset (FreeGroup (Fin n))) :
    Measurable (supportRestriction I) :=
  measurable_pi_lambda _ fun g => measurable_pi_apply g.val

theorem measurable_supportEvent (I : Finset (FreeGroup (Fin n))) (E : Set (BinaryShift n)) :
    MeasurableSet (supportEvent I E) :=
  (supportEvent I E).to_countable.measurableSet

theorem mem_supportEvent_iff {I : Finset (FreeGroup (Fin n))} {E : Set (BinaryShift n)}
    (hE : DependsOn I E) (x : BinaryShift n) :
    supportRestriction I x ∈ supportEvent I E ↔ x ∈ E :=
  hE (extendByFalse I (supportRestriction I x)) x (fun g hg => by
    simp [extendByFalse, supportRestriction, hg])

theorem dependsOn_measurable {I : Finset (FreeGroup (Fin n))} {E : Set (BinaryShift n)}
    (hE : DependsOn I E) : MeasurableSet E := by
  have he : E = supportRestriction I ⁻¹' supportEvent I E := by
    ext x
    exact (mem_supportEvent_iff hE x).symm
  rw [he]
  exact measurable_supportRestriction I (measurable_supportEvent I E)

/-- Restricting a Bernoulli configuration to distinct coordinates gives the
product law on those coordinates. -/
theorem supportLaw (base : Measure Bool) [IsProbabilityMeasure base]
    (I : Finset (FreeGroup (Fin n))) :
    (binaryBernoulli n base).map (supportRestriction I) = Measure.infinitePi (fun _ : I => base) :=
  Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective

theorem probability_supportEvent (base : Measure Bool) [IsProbabilityMeasure base]
    {I : Finset (FreeGroup (Fin n))} {E : Set (BinaryShift n)} (hE : DependsOn I E) :
    Measure.infinitePi (fun _ : I => base) (supportEvent I E) = binaryBernoulli n base E := by
  rw [← supportLaw base I, Measure.map_apply (measurable_supportRestriction I)
    (measurable_supportEvent I E)]
  congr 1
  ext x
  exact mem_supportEvent_iff hE x

/-- At a center whose translates on the support are distinct, any supported
event has the same probability as in the Bernoulli shift. -/
theorem probability_event_pullback (σ : PermutationGraph n V) (base : Measure Bool)
    [IsProbabilityMeasure base] {I : Finset (FreeGroup (Fin n))} (x : V)
    {E : Set (BinaryShift n)} (hE : DependsOn I E)
    (hinj : Injective (fun g : I => eval σ g.val x)) :
    Measure.infinitePi (fun _ : V => base) {s | pullback σ s x ∈ E} =
      binaryBernoulli n base E := by
  have he : {s | pullback σ s x ∈ E} = probe σ I x ⁻¹' supportEvent I E := by
    ext s
    exact (mem_supportEvent_iff hE (pullback σ s x)).symm
  rw [he, ← Measure.map_apply (measurable_probe σ I x) (measurable_supportEvent I E),
    probe_map_infinitePi σ I base x hinj, probability_supportEvent base hE]

/-- Coordinates needed to evaluate the NOR equation for a supported event. -/
def norSupport (I : Finset (FreeGroup (Fin n))) : Finset (FreeGroup (Fin n)) :=
  I ∪ Finset.univ.biUnion (fun i : Fin n => I.image (fun g => g * FreeGroup.of i))

theorem subset_norSupport (I : Finset (FreeGroup (Fin n))) : I ⊆ norSupport I :=
  Finset.subset_union_left

theorem mem_norSupport_mul {I : Finset (FreeGroup (Fin n))} {g : FreeGroup (Fin n)}
    (hg : g ∈ I) (i : Fin n) : g * FreeGroup.of i ∈ norSupport I :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hg⟩)

/-- Agreement on the label support and its generator translates fixes whether
the kernel membership equation holds. -/
theorem dependsOn_nor_violation {I : Finset (FreeGroup (Fin n))} {E : Set (BinaryShift n)}
    (hE : DependsOn I E) : DependsOn (norSupport I)
      {x | ¬ (x ∈ E ↔ ∀ i : Fin n, binaryRightShift (FreeGroup.of i) x ∉ E)} := by
  intro x y hxy
  have h₀ := hE x y (fun g hg => hxy g (subset_norSupport I hg))
  have hᵢ (i : Fin n) : binaryRightShift (FreeGroup.of i) x ∈ E ↔
      binaryRightShift (FreeGroup.of i) y ∈ E :=
    hE _ _ (fun g hg => hxy _ (mem_norSupport_mul hg i))
  exact ((iff_congr h₀ (forall_congr' fun i => (hᵢ i).not))).not

/-- The finite label set obtained from a cylinder event. -/
noncomputable def eventLabeling [Fintype V] (σ : PermutationGraph n V)
    (E : Set (BinaryShift n)) (s : V → Bool) : Finset V := by
  classical
  exact Finset.univ.filter fun x => pullback σ s x ∈ E

@[simp] theorem mem_eventLabeling [Fintype V] (σ : PermutationGraph n V)
    (E : Set (BinaryShift n)) (s : V → Bool) (x : V) :
    x ∈ eventLabeling σ E s ↔ pullback σ s x ∈ E := by
  classical
  simp [eventLabeling]

/-- The failed NOR equations on the finite model are exactly pullbacks of
the shift violation event. -/
theorem mem_eventLabeling_error [Fintype V] [DecidableEq V] (σ : PermutationGraph n V)
    (E : Set (BinaryShift n)) (s : V → Bool) (x : V) :
    x ∈ eventLabeling σ E s ∆ nor σ (eventLabeling σ E s) ↔
      ¬ (pullback σ s x ∈ E ↔ ∀ i : Fin n,
        binaryRightShift (FreeGroup.of i) (pullback σ s x) ∉ E) := by
  have hn : x ∈ nor σ (eventLabeling σ E s) ↔
      ∀ i : Fin n, binaryRightShift (FreeGroup.of i) (pullback σ s x) ∉ E := by
    simp only [nor, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_eventLabeling, pullback_generator]
  rw [Finset.mem_symmDiff, mem_eventLabeling, hn]
  tauto

/-- Each fixed finite labeling has probability at most q to the packing size
when both label outcomes have Bernoulli probability at most q. -/
theorem eventLabeling_probability_le [Fintype V] [DecidableEq V] (σ : PermutationGraph n V)
    (base : Measure Bool) [IsProbabilityMeasure base] {I : Finset (FreeGroup (Fin n))}
    (P : Finset V) (E : Set (BinaryShift n)) (A : Finset V) (q : ℝ≥0∞)
    (hdep : DependsOn I E)
    (hpair : (P : Set V).Pairwise (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)))
    (hinj : ∀ x ∈ P, Injective (fun g : I => eval σ g.val x))
    (h₁ : binaryBernoulli n base E ≤ q) (h₀ : binaryBernoulli n base Eᶜ ≤ q) :
    Measure.infinitePi (fun _ : V => base) {s | eventLabeling σ E s = A} ≤ q ^ P.card := by
  classical
  let T := supportEvent I E
  have hT : Measure.infinitePi (fun _ : I => base) T ≤ q :=
    (probability_supportEvent base hdep).trans_le h₁
  have hTc : Measure.infinitePi (fun _ : I => base) Tᶜ ≤ q := by
    have hdep' : DependsOn I Eᶜ := fun x y h => (hdep x y h).not
    change Measure.infinitePi (fun _ : I => base) (supportEvent I Eᶜ) ≤ q
    exact (probability_supportEvent base hdep').trans_le h₀
  have hsub : {s | eventLabeling σ E s = A} ⊆
      {s | ∀ x : P, decide (probe σ I x.val s ∈ T) = decide (x.val ∈ A)} := by
    intro s hs x
    have hmem : probe σ I x.val s ∈ T ↔ x.val ∈ A := by
      rw [← hs]
      exact (mem_supportEvent_iff hdep (pullback σ s x.val)).trans
        (mem_eventLabeling σ E s x.val).symm
    by_cases hx : x.val ∈ A
    · simp [hx, hmem.mpr hx]
    · simp [hx, hmem.not.mpr hx]
  exact (measure_mono hsub).trans
    (probes_label_pattern_measure_le σ I P base hpair hinj T (fun x => decide (x.val ∈ A)) q hT hTc)

end BorelGraphMission.PermutationKernels

end

section

/- From BorelGraphMission.PermutationCoarseLabels. -/

/-! Measurable, independent bits from a supported coarse labeling. -/

set_option autoImplicit false

namespace BorelGraphMission.PermutationKernels

open Set Function MeasureTheory ProbabilityTheory
open scoped symmDiff

universe u

variable {n : ℕ} {V : Type u}

/-- The bit obtained by applying a shift event to the seeds around a center. -/
noncomputable def bit (σ : PermutationGraph n V) (E : Set (BinaryShift n))
    (x : V) (s : V → Bool) : Bool :=
  @decide _ (Classical.propDecidable (pullback σ s x ∈ E))

@[simp] theorem bit_eq_true (σ : PermutationGraph n V) (E : Set (BinaryShift n))
    (x : V) (s : V → Bool) : bit σ E x s = true ↔ pullback σ s x ∈ E := by
  simp [bit]

@[simp] theorem bit_eq_false (σ : PermutationGraph n V) (E : Set (BinaryShift n))
    (x : V) (s : V → Bool) : bit σ E x s = false ↔ pullback σ s x ∉ E := by
  simp [bit]

theorem measurable_bit (σ : PermutationGraph n V) (E : Set (BinaryShift n))
    (x : V) (hE : MeasurableSet E) : Measurable (bit σ E x) := by
  apply measurable_to_bool
  have he : (bit σ E x) ⁻¹' {true} = (fun s => pullback σ s x) ⁻¹' E := by
    ext s
    simp
  rw [he]
  exact measurable_pullback σ x hE

theorem measurable_eventLabeling_mem [Fintype V] (σ : PermutationGraph n V)
    (E : Set (BinaryShift n)) (x : V) (hE : MeasurableSet E) :
    MeasurableSet {s | x ∈ eventLabeling σ E s} := by
  simpa only [mem_eventLabeling] using measurable_pullback σ x hE

theorem bit_eq_decide_eventLabeling [Fintype V] [DecidableEq V] (σ : PermutationGraph n V)
    (E : Set (BinaryShift n)) (x : V) (s : V → Bool) :
    bit σ E x s = decide (x ∈ eventLabeling σ E s) := by
  by_cases h : pullback σ s x ∈ E <;> simp [h]

theorem bits_independent [DecidableEq V] (σ : PermutationGraph n V)
    (base : Measure Bool) [IsProbabilityMeasure base] {I : Finset (FreeGroup (Fin n))}
    (P : Finset V) (E : Set (BinaryShift n)) (hdep : DependsOn I E)
    (hpair : (P : Set V).Pairwise (fun x y => Disjoint (probeSupport σ I x) (probeSupport σ I y)))
    (hinj : ∀ x ∈ P, Injective (fun g : I => eval σ g.val x)) :
    iIndepFun (fun (x : P) => bit σ E x.val) (Measure.infinitePi (fun _ : V => base)) := by
  classical
  have he : (fun (x : P) => bit σ E x.val) =
      fun (x : P) s => decide (probe σ I x.val s ∈ supportEvent I E) := by
    funext x s
    have h := mem_supportEvent_iff hdep (pullback σ s x.val)
    change probe σ I x.val s ∈ supportEvent I E ↔ pullback σ s x.val ∈ E at h
    by_cases hs : pullback σ s x.val ∈ E
    · simp [hs, h.mpr hs]
    · simp [hs, h.not.mpr hs]
  rw [he]
  exact probes_event_independent σ I P base hpair hinj (supportEvent I E)

/-- At an injective local chart the probability of two bits disagreeing equals
the Bernoulli measure of the corresponding symmetric difference. -/
theorem probability_bits_disagree (σ : PermutationGraph n V) (base : Measure Bool)
    [IsProbabilityMeasure base] {I : Finset (FreeGroup (Fin n))}
    (x : V) {E F : Set (BinaryShift n)} (hE : DependsOn I E) (hF : DependsOn I F)
    (hinj : Injective (fun g : I => eval σ g.val x)) :
    (Measure.infinitePi (fun _ : V => base)).real {s | bit σ E x s ≠ bit σ F x s} =
      (binaryBernoulli n base).real (E ∆ F) := by
  have hdep : DependsOn I (E ∆ F) := (hE.symmDiff hF).mono (by simp)
  have he : {s | bit σ E x s ≠ bit σ F x s} = {s | pullback σ s x ∈ E ∆ F} := by
    ext s
    by_cases he : pullback σ s x ∈ E <;> by_cases hf : pullback σ s x ∈ F <;>
      simp [bit, Set.mem_symmDiff, he, hf]
  rw [he, measureReal_def, probability_event_pullback σ base x hdep hinj, measureReal_def]

/-- If both label outcomes have density at least δ, then a fixed bit has
mismatch probability at least δ at an injective local chart. -/
theorem bit_marginal_lower_bound (σ : PermutationGraph n V) (base : Measure Bool)
    [IsProbabilityMeasure base] {I : Finset (FreeGroup (Fin n))}
    (x : V) {E : Set (BinaryShift n)} (hE : DependsOn I E)
    (hinj : Injective (fun g : I => eval σ g.val x)) {δ : ℝ}
    (h₁ : δ ≤ (binaryBernoulli n base).real E)
    (h₀ : δ ≤ (binaryBernoulli n base).real Eᶜ) (a : Bool) :
    δ ≤ (Measure.infinitePi (fun _ : V => base)).real {s | bit σ E x s ≠ a} := by
  cases a
  · have he : {s | bit σ E x s ≠ false} = {s | pullback σ s x ∈ E} := by
      ext s
      simp
    rw [he, measureReal_def, probability_event_pullback σ base x hE hinj]
    exact h₁
  · have he : {s | bit σ E x s ≠ true} = {s | pullback σ s x ∈ Eᶜ} := by
      ext s
      simp
    rw [he, measureReal_def, probability_event_pullback σ base x hE.compl hinj]
    exact h₀

end BorelGraphMission.PermutationKernels

end

section

/- From BorelGraphMission.PermutationKernelBounds. -/

/-! Subexponential growth of small Hamming balls. -/

namespace BorelGraphMission.PermutationKernels

open scoped BigOperators

theorem card_errorSets_mul_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (Fintype.card (ErrorSets V r) : ℝ) * t ^ r ≤ (1 + t) ^ Fintype.card V := by
  let P := (Finset.univ : Finset V).powerset
  let B := P.filter (fun A : Finset V => A.card ≤ r)
  have hMem (A : Finset V) : A ∈ B ↔ A.card ≤ r := by simp [B, P]
  have hCard : B.card = Fintype.card (ErrorSets V r) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hMem)
  calc
    (Fintype.card (ErrorSets V r) : ℝ) * t ^ r = ∑ _ ∈ B, t ^ r := by
      simp only [Finset.sum_const, nsmul_eq_mul, hCard]
    _ ≤ ∑ E ∈ B, t ^ E.card := Finset.sum_le_sum fun E hE =>
      pow_le_pow_of_le_one ht ht₁ ((hMem E).mp hE)
    _ ≤ ∑ E ∈ P, t ^ E.card := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ => pow_nonneg ht _
    _ = (1 + t) ^ Fintype.card V := by
      simpa [P, add_comm] using (Finset.prod_add (fun _ : V => t) (fun _ => (1 : ℝ)) Finset.univ).symm

/-- For every positive exponential rate, sufficiently small relative error
sets have cardinality below that rate. The relative threshold works for all
finite vertex sets. -/
theorem exists_errorRate_for_exp_bound {α : ℝ} (hα : 0 < α) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ), (r : ℝ) ≤ ε * Fintype.card V →
        (Fintype.card (ErrorSets V r) : ℝ) ≤ Real.exp (α * Fintype.card V) := by
  let t := min (α / 2) (1 / 2 : ℝ)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht₁ : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have htα : t ≤ α / 2 := min_le_left _ _
  let ε := (α / 2) / (|Real.log t| + 1)
  have εpos : 0 < ε := div_pos (by positivity) (by positivity)
  have hεEq : ε * (|Real.log t| + 1) = α / 2 :=
    div_mul_cancel₀ _ (by positivity)
  have hεAbs : ε * |Real.log t| ≤ α / 2 := by nlinarith [εpos.le]
  refine ⟨ε, εpos, ?_⟩
  intro V _ _ r hr
  let N := Fintype.card V
  have hLog : Real.log (1 + t) ≤ α / 2 := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + t by positivity)
    linarith
  have hPenalty : -(r : ℝ) * Real.log t ≤ α / 2 * N := by
    calc
      -(r : ℝ) * Real.log t = (r : ℝ) * (-Real.log t) := by ring
      _ ≤ (r : ℝ) * |Real.log t| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
      _ ≤ (ε * N) * |Real.log t| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      _ = (ε * |Real.log t|) * N := by ring
      _ ≤ α / 2 * N := mul_le_mul_of_nonneg_right hεAbs (by positivity)
  change (Fintype.card (ErrorSets V r) : ℝ) ≤ Real.exp (α * N)
  calc
    (Fintype.card (ErrorSets V r) : ℝ) ≤ (1 + t) ^ N / t ^ r :=
      (le_div_iff₀ (pow_pos ht _)).mpr (card_errorSets_mul_pow_le r ht.le ht₁)
    _ = Real.exp (N * Real.log (1 + t) - r * Real.log t) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by positivity), Real.exp_log ht]
    _ ≤ Real.exp (α * N) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hLog (show 0 ≤ (N : ℝ) by positivity)
      linarith

open Filter
open scoped Topology

/-- The count of near-kernel labels times the probability of passing a
positive-density family of independent probes goes to zero. The floor error
budget still captures a fixed positive fraction of the vertices. -/
theorem eventually_nearKernel_probe_bound {δ C : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let r := ⌊ε * (N : ℝ)⌋₊
      0 < ε * (N : ℝ) / 2 ∧ ε * (N : ℝ) / 2 ≤ (r : ℝ) ∧
        (3 * ((N : ℝ) + 1) * (Fintype.card (ErrorSets (Fin N) r) : ℝ)) *
          Real.exp (-(δ ^ 2 * ((N : ℝ) / (2 * C)) / 2)) < 1 / 4 := by
  let α := δ ^ 2 / (8 * C)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨ε, hε, hBound⟩ := exists_errorRate_for_exp_bound hα
  have hNat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hOne : Tendsto (fun N : ℕ => (N : ℝ) * Real.exp (-α * (N : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 α hα).comp hNat
  have hZero : Tendsto (fun N : ℕ => Real.exp (-α * (N : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 α hα).comp hNat
  have hLimit : Tendsto (fun N : ℕ => 3 * ((N : ℝ) + 1) * Real.exp (-α * (N : ℝ)))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (3 : ℝ))).mul (hOne.add hZero)
    simp only [add_zero, mul_zero] at h
    refine h.congr fun N => ?_
    ring
  have hEvent : ∀ᶠ N : ℕ in atTop,
      3 * ((N : ℝ) + 1) * Real.exp (-α * (N : ℝ)) < 1 / 4 :=
    hLimit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨A, hA⟩ := eventually_atTop.mp hEvent
  refine ⟨ε, hε, max A ⌈2 / ε⌉₊, ?_⟩
  intro N hN
  let r := ⌊ε * (N : ℝ)⌋₊
  have hNceil : ⌈2 / ε⌉₊ ≤ N := (le_max_right _ _).trans hN
  have hLarge : 2 ≤ ε * (N : ℝ) := by
    have hCeil : 2 / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNceil)
    simpa [mul_comm] using (div_le_iff₀ hε).mp hCeil
  have hrfloor : ε * (N : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hrupper : (r : ℝ) ≤ ε * (N : ℝ) := Nat.floor_le (by positivity)
  have hrbound : (Fintype.card (ErrorSets (Fin N) r) : ℝ) ≤ Real.exp (α * (N : ℝ)) := by
    simpa only [Fintype.card_fin] using hBound (Fin N) r (by simpa only [Fintype.card_fin] using hrupper)
  refine ⟨by linarith, by linarith, ?_⟩
  have hExpEq :
      α * (N : ℝ) + -(δ ^ 2 * ((N : ℝ) / (2 * C)) / 2) = -α * (N : ℝ) := by
    dsimp [α]
    field_simp
    ring
  calc
    _ ≤ (3 * ((N : ℝ) + 1) * Real.exp (α * (N : ℝ))) *
        Real.exp (-(δ ^ 2 * ((N : ℝ) / (2 * C)) / 2)) := by
      gcongr
    _ = 3 * ((N : ℝ) + 1) * Real.exp (-α * (N : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add, hExpEq]
    _ < 1 / 4 := hA N ((le_max_left _ _).trans hN)
end BorelGraphMission.PermutationKernels

end

section

/- From BorelGraphMission.PermutationModel. -/

/-! A finite permutation model can have both few collisions and few approximate kernels. -/

namespace BorelGraphMission
namespace PermutationKernels

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Matched distinct words are the possible obstructions to injective local evaluation. -/
abbrev WordPairs (J : Finset (FreeGroup (Fin n))) :=
  {p : J × J // (p.1 : FreeGroup (Fin n)) ≠ p.2}

def difference {J : Finset (FreeGroup (Fin n))} (p : WordPairs J) : FreeGroup (Fin n) :=
  (p.val.1 : FreeGroup (Fin n))⁻¹ * p.val.2

theorem difference_ne_one {J : Finset (FreeGroup (Fin n))} (p : WordPairs J) :
    difference p ≠ 1 := by
  intro he
  exact p.property (inv_mul_eq_one.mp he)

def wordBound (J : Finset (FreeGroup (Fin n))) : ℕ :=
  Finset.univ.sup (fun p : WordPairs J => (difference p).toWord.length)

theorem word_length_le {J : Finset (FreeGroup (Fin n))} (p : WordPairs J) :
    (difference p).toWord.length ≤ wordBound J :=
  Finset.le_sup (f := fun p : WordPairs J => (difference p).toWord.length) (Finset.mem_univ p)

abbrev BadAt (J : Finset (FreeGroup (Fin n))) (σ : PermutationGraph n V) :=
  {x : V // ¬ Set.InjOn (fun g => eval σ g x) (J : Set (FreeGroup (Fin n)))}

private theorem collision_witness (J : Finset (FreeGroup (Fin n))) (σ : PermutationGraph n V)
    (x : BadAt J σ) :
    ∃ p : WordPairs J, eval σ (difference p) x.val = x.val := by
  classical
  have h := x.property
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨g,hg,h,hh,he,hn⟩ := h
  refine ⟨⟨(⟨g,hg⟩, ⟨h,hh⟩), hn⟩, ?_⟩
  change eval σ (g⁻¹ * h) x.val = x.val
  rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← he]
  exact (eval σ g).symm_apply_apply x.val

theorem bad_pair_count (J : Finset (FreeGroup (Fin n))) :
    Nat.card (Σ σ : PermutationGraph n V, BadAt J σ) * (Fintype.card V - wordBound J) ≤
      Nat.card (PermutationGraph n V) * (Fintype.card V * (J.card ^ 2 * wordBound J ^ 2)) := by
  classical
  let G := PermutationGraph n V
  let B := Σ σ : G, BadAt J σ
  let Cases := Σ x : V, Σ p : WordPairs J, {σ : G // eval σ (difference p) x = x}
  let pack (z : B) : Cases :=
    ⟨z.2.val, (collision_witness J z.1 z.2).choose, z.1, (collision_witness J z.1 z.2).choose_spec⟩
  have hInj : Function.Injective pack := by
    rintro ⟨σ,x,hx⟩ ⟨τ,y,hy⟩ he
    have hxy : x = y := congrArg (fun p : Cases => p.1) he
    have hστ : σ = τ := congrArg (fun p : Cases => p.2.2.val) he
    subst τ
    subst y
    rfl
  letI : Fintype B := Fintype.ofFinite _
  have hPairs : Fintype.card (WordPairs J) ≤ J.card ^ 2 := by
    simpa only [Fintype.card_prod, Fintype.card_coe, pow_two] using
      (Fintype.card_le_of_injective (fun p : WordPairs J => p.val) Subtype.val_injective)
  let L := wordBound J
  let fresh := Fintype.card V - L
  have hCase (x : V) (p : WordPairs J) :
      Fintype.card {σ : G // eval σ (difference p) x = x} * fresh ≤
        Fintype.card G * L ^ 2 := by
    have hc := fixed_word_count (difference p) (difference_ne_one p) x
    simp only [Nat.card_eq_fintype_card] at hc
    have hL := word_length_le p
    have hSub : fresh ≤ Fintype.card V - (difference p).toWord.length :=
      Nat.sub_le_sub_left hL _
    exact ((Nat.mul_le_mul_left _ hSub).trans hc).trans
      (Nat.mul_le_mul_left _ (by simpa only [pow_two] using Nat.mul_le_mul hL hL))
  have hs : Fintype.card Cases * fresh ≤
      Fintype.card V * (Fintype.card (WordPairs J) * (Fintype.card G * L ^ 2)) := by
    simp only [Cases, Fintype.card_sigma, Finset.sum_mul]
    calc
      _ ≤ ∑ _ : V, ∑ _ : WordPairs J, Fintype.card G * L ^ 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => hCase x p
      _ = _ := by simp [Nat.mul_comm]
  have hCrude := (Nat.mul_le_mul_right fresh (Fintype.card_le_of_injective pack hInj)).trans hs
  have hc : Fintype.card B * fresh ≤
      Fintype.card V * (J.card ^ 2 * (Fintype.card G * L ^ 2)) :=
    hCrude.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hPairs))
  simpa only [Nat.card_eq_fintype_card, L, fresh, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    using hc

/-- Three times the average bounds on collision count and near-kernel count
leave some graph satisfying both bounds at once. -/
theorem exists_model (J : Finset (FreeGroup (Fin n))) (r : ℕ) {η : ℝ}
    (hη : 0 < η) (hV : 0 < Fintype.card V)
    (hSize : (3 * (J.card : ℝ)^2 * (wordBound J : ℝ)^2) <
      η * ((Fintype.card V : ℝ) - (wordBound J : ℝ)))
    (hWord : wordBound J ≤ Fintype.card V) :
    ∃ σ : PermutationGraph n V,
      (Nat.card (BadAt J σ) : ℝ) ≤ η * Fintype.card V ∧
      Nat.card (NearKernels σ r) ≤ 3 * (Fintype.card V + 1) * Fintype.card (ErrorSets V r) := by
  classical
  let G := PermutationGraph n V
  let M := Fintype.card V
  let L := wordBound J
  let E := (M + 1) * Fintype.card (ErrorSets V r)
  letI (σ : G) : Fintype (BadAt J σ) := Fintype.ofFinite _
  have hM : (0 : ℝ) < M := by exact_mod_cast hV
  have hL : (0 : ℝ) < (M : ℝ) - L := pos_of_mul_pos_right
    (lt_of_le_of_lt (by positivity) hSize) hη.le
  have hG : (0 : ℝ) < Fintype.card G := by positivity
  have hp : (Fintype.card (Σ σ : G, BadAt J σ) : ℝ) * ((M : ℝ) - L) ≤
      Fintype.card G * (M * ((J.card : ℝ)^2 * (L : ℝ)^2)) := by
    have h := bad_pair_count (V := V) J
    simp only [Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  have hsum : ∑ σ : G, (Fintype.card (BadAt J σ) : ℝ) <
      Fintype.card G * (η * M / 3) := by
    rw [← Nat.cast_sum, ← Fintype.card_sigma]
    apply (lt_of_mul_lt_mul_right ?_ hL.le)
    calc
      _ ≤ Fintype.card G * (M * ((J.card : ℝ)^2 * (L : ℝ)^2)) := hp
      _ < _ := by
        have h := mul_lt_mul_of_pos_left hSize (mul_pos hG hM)
        linarith only [show ((Fintype.card G : ℝ) * M) *
            (3 * (J.card : ℝ)^2 * (L : ℝ)^2) <
            ((Fintype.card G : ℝ) * M) * (η * ((M : ℝ) - L)) from h]
  have hApprox : ∑ σ : G, Fintype.card (NearKernels σ r) ≤ Fintype.card G * E := by
    rw [← Fintype.card_sigma]
    simpa only [E, M, G, Nat.mul_left_comm] using nearKernel_pair_count (V := V) (n := n) r
  have hE : 0 < E := by
    letI : Nonempty (ErrorSets V r) := ⟨⟨∅, by simp⟩⟩
    dsimp [E]
    positivity
  by_contra! hNone
  let score (σ : G) : ℝ :=
    Fintype.card (BadAt J σ) / (η * M) + Fintype.card (NearKernels σ r) / (3 * E)
  have hBigger (σ : G) : 1 ≤ score σ := by
    have hb := hNone σ
    simp only [Nat.card_eq_fintype_card] at hb
    by_cases hc : (Fintype.card (BadAt J σ) : ℝ) ≤ η * M
    · have ht := hb hc
      have hReal : (3 : ℝ) * E < Fintype.card (NearKernels σ r) := by
        dsimp [E, M]
        exact_mod_cast (by simpa only [E, M, Nat.mul_assoc] using ht)
      have h : (1:ℝ) < Fintype.card (NearKernels σ r) / (3 * E) :=
        (lt_div_iff₀ (by positivity : (0:ℝ) < 3 * E)).mpr (by simpa only [one_mul] using hReal)
      exact le_trans h.le (le_add_of_nonneg_left (by positivity))
    · have h : (1:ℝ) < Fintype.card (BadAt J σ) / (η * M) :=
        (lt_div_iff₀ (mul_pos hη hM)).mpr (by simpa only [one_mul] using lt_of_not_ge hc)
      exact le_trans h.le (le_add_of_nonneg_right (by positivity))
  have hLarge : (Fintype.card G : ℝ) ≤ ∑ σ : G, score σ := by
    simpa using Finset.sum_le_sum (fun σ _ => hBigger σ)
  have hApproxReal : ∑ σ : G, (Fintype.card (NearKernels σ r) : ℝ) ≤
      Fintype.card G * E := by exact_mod_cast hApprox
  unfold score at hLarge
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at hLarge
  have hOne : (∑ σ : G, (Fintype.card (BadAt J σ) : ℝ)) / (η * M) <
      Fintype.card G / 3 := (div_lt_iff₀ (mul_pos hη hM)).mpr (by
    convert hsum using 1
    ring)
  have hTwo : (∑ σ : G, (Fintype.card (NearKernels σ r) : ℝ)) / (3 * E) ≤
      Fintype.card G / 3 := (div_le_iff₀ (by positivity)).mpr (by
    convert hApproxReal using 1
    ring)
  linarith only [hLarge, hOne, hTwo, hG]

end PermutationKernels
end BorelGraphMission

end

section

/- From BorelGraphMission.BernoulliNoKernel. -/

/-! The almost-everywhere kernel equation cannot be satisfied on a nondegenerate
binary Bernoulli shift of a positive-rank free group. -/

namespace BorelGraphMission

open Function MeasureTheory ProbabilityTheory Set PermutationKernels BernoulliMeasure
open scoped BigOperators symmDiff

private theorem cylinder_depends {n : ℕ} (I : Finset (FreeGroup (Fin n)))
    (S : Set (I → Bool)) : DependsOn I (cylinder I S) := by
  intro x y hxy
  have he : I.restrict x = I.restrict y := funext fun g => hxy g g.property
  simp only [mem_cylinder, he]

private theorem no_kernel_via_permutation_models {n : ℕ} (hn : 0 < n)
    (base : Measure Bool) [IsProbabilityMeasure base] (hPos : 0 < base {true})
    (hLtOne : base {true} < 1) : ¬ HasBernoulliKernelAE n base := by
  classical
  intro h
  let μ := binaryBernoulli n base
  obtain ⟨K, hK, hLaw⟩ := law_of_ae_kernel base hn hPos hLtOne h
  obtain ⟨hp, hq⟩ := kernel_density base hn hK hLaw
  change 0 < μ.real K at hp
  change μ.real K < 1 at hq
  let δ := min (μ.real K) (1 - μ.real K) / 2
  have hδ : 0 < δ := div_pos (lt_min hp (sub_pos.mpr hq)) (by norm_num)
  have hδp : 2 * δ ≤ μ.real K := by
    dsimp [δ]
    linarith only [min_le_left (μ.real K) (1 - μ.real K)]
  have hδq : 2 * δ ≤ 1 - μ.real K := by
    dsimp [δ]
    linarith only [min_le_right (μ.real K) (1 - μ.real K)]
  obtain ⟨I₀,S₀,hS₀,hCoarse⟩ := cylinder_approximation_real base hK
    (show 0 < δ / 32 from div_pos hδ (by norm_num))
  let A₀ : Set (BinaryShift n) := cylinder I₀ S₀
  have hA₀ : MeasurableSet A₀ := hS₀.cylinder I₀
  have hDep₀ : DependsOn I₀ A₀ := cylinder_depends I₀ S₀
  have hCoarse' : μ.real (A₀ ∆ K) < δ / 32 := hCoarse
  have hDensity₁ : δ ≤ μ.real A₀ := by
    linarith only [hδ, hδp, hCoarse', real_le_add_symmDiff μ K A₀]
  have hDensity₀ : δ ≤ μ.real A₀ᶜ := by
    have hOne := measureReal_add_measureReal_compl hA₀ (μ := μ)
    rw [probReal_univ] at hOne
    have hBound := real_le_add_symmDiff μ A₀ K
    rw [symmDiff_comm K A₀] at hBound
    linarith only [hδ, hδq, hCoarse', hOne, hBound]
  let C : ℕ := max 1 (I₀.card * I₀.card)
  have hC : (1:ℝ) ≤ C := by
    exact_mod_cast (le_max_left 1 (I₀.card * I₀.card))
  obtain ⟨ε,hε,N₀,hN₀⟩ := eventually_nearKernel_probe_bound hδ hC
  let e := min (δ / 32) (ε / (32 * (n + 1)))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  obtain ⟨I₁,S₁,hS₁,hFine⟩ := cylinder_approximation_real base hK he
  let A₁ : Set (BinaryShift n) := cylinder I₁ S₁
  have hA₁ : MeasurableSet A₁ := hS₁.cylinder I₁
  have hDep₁ : DependsOn I₁ A₁ := cylinder_depends I₁ S₁
  have hFine' : μ.real (A₁ ∆ K) < e := hFine
  have hLawBound : μ.real (violation A₁) ≤ ε / 32 := by
    have hSmall : μ.real (A₁ ∆ K) < ε / (32 * (n+1)) :=
      hFine'.trans_le (min_le_right _ _)
    have hSimple : (n + 1 : ℝ) * μ.real (A₁ ∆ K) ≤ ε / 32 := by
      apply le_of_lt
      have hs := (lt_div_iff₀ (by positivity : 0 < (32 * (n+1) : ℝ))).mp hSmall
      linarith only [show 32 * ((n+1 : ℝ) * μ.real (A₁ ∆ K)) < ε by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hs]
    exact (approximate_law base hK hA₁ hLaw).trans hSimple
  have hDifference : μ.real (A₀ ∆ A₁) ≤ δ / 16 := by
    have hBound : μ.real (A₀ ∆ A₁) ≤ μ.real (A₀ ∆ K) + μ.real (K ∆ A₁) :=
      measureReal_symmDiff_le A₁
    rw [symmDiff_comm K A₁] at hBound
    linarith only [hBound,hCoarse',hFine'.trans_le (min_le_left _ _)]
  let J := I₀ ∪ norSupport I₁
  have h₀J : I₀ ⊆ J := Finset.subset_union_left
  have h₁J : I₁ ⊆ J := (subset_norSupport I₁).trans Finset.subset_union_right
  have hVJ : DependsOn J (violation A₁) :=
    (dependsOn_nor_violation hDep₁).mono Finset.subset_union_right
  let η := min (1/2 : ℝ) (ε / 32)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηhalf : η ≤ 1/2 := min_le_left _ _
  have hηsmall : η ≤ ε / 32 := min_le_right _ _
  let L := wordBound J
  let B : ℝ := 3 * (J.card : ℝ)^2 * (L : ℝ)^2
  obtain ⟨N,hN⟩ := exists_nat_gt (max (N₀ : ℝ) (B / η + L + 1))
  have hNb : B / η + (L : ℝ) + 1 < N := (le_max_right _ _).trans_lt hN
  have hNB : N₀ ≤ N := by
    have he : (N₀ : ℝ) < N := (le_max_left _ _).trans_lt hN
    exact_mod_cast he.le
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hNL : (L : ℝ) < N := by linarith only [hNb, div_nonneg hB0 hη.le]
  have hNpos : 0 < N := by
    exact_mod_cast (lt_of_le_of_lt (Nat.cast_nonneg L) hNL)
  have hNsize : B < η * ((N : ℝ) - L) := by
    have h : B / η < (N : ℝ) - L := by linarith only [hNb]
    simpa only [mul_comm] using (div_lt_iff₀ hη).mp h
  let r := ⌊ε * (N : ℝ)⌋₊
  obtain ⟨hrε, hrLower, hrFew⟩ := hN₀ N hNB
  have hr : 0 < r := by
    exact_mod_cast (hrε.trans_le hrLower)
  let V := Fin N
  obtain ⟨σ,hBad,hNear⟩ := exists_model (V := V) J r hη
    (by simpa only [V,Fintype.card_fin] using hNpos)
    (by simpa only [V,Fintype.card_fin,B,L] using hNsize)
    (by simpa only [V,Fintype.card_fin,L] using (show L ≤ N by exact_mod_cast hNL.le))
  let ν : Measure (V → Bool) := Measure.infinitePi (fun _ : V => base)
  let U : Finset V := Finset.univ.filter fun x => Set.InjOn (fun g => eval σ g x) ↑J
  have hUGood (x : V) (hx : x ∈ U) : Set.InjOn (fun g => eval σ g x) ↑J :=
    (Finset.mem_filter.mp hx).2
  have hUbad : Nat.card (BadAt J σ) = Uᶜ.card := by
    letI : Fintype (BadAt J σ) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype (p := fun x : V => ¬ Set.InjOn (fun g => eval σ g x) ↑J)
      Uᶜ (fun x => by simp [U])
  rw [hUbad, show Fintype.card V = N by simp [V]] at hBad
  have hGoodCard : (N : ℝ) / 2 ≤ U.card := by
    have h : (U.card : ℝ) + Uᶜ.card = N := by
      exact_mod_cast (by simpa only [V, Fintype.card_fin] using U.card_add_card_compl)
    have hηN : η * (N : ℝ) ≤ (N : ℝ) / 2 := by
      have := mul_le_mul_of_nonneg_right hηhalf (Nat.cast_nonneg N)
      linarith only [this]
    linarith only [h, hBad, hηN]
  obtain ⟨P,hPU,hPair,hPack⟩ := exists_disjoint_probe_packing σ I₀ U
  have hPSize : (N : ℝ) / (2 * C) ≤ Fintype.card P := by
    have hPackReal : (U.card : ℝ) ≤ (C : ℝ) * P.card := by exact_mod_cast hPack
    rw [Fintype.card_coe]
    apply (div_le_iff₀ (show 0 < (2 * C : ℝ) by positivity)).mpr
    linarith only [hGoodCard,hPackReal,show (P.card : ℝ) * (2 * C) = 2 * ((C : ℝ)*P.card) by ring]
  have hPPos : 0 < Fintype.card P := by
    exact_mod_cast ((show 0 < ((N : ℝ) / (2 * C)) by positivity).trans_le hPSize)
  have hPInj (x : V) (hx : x ∈ P) : Injective (fun g : I₀ => eval σ g.val x) := by
    intro g h he
    apply Subtype.ext
    exact hUGood x (hPU hx) (h₀J g.property) (h₀J h.property) he
  let fine := eventLabeling σ A₁
  let coarse (i : P) := bit σ A₀ i.val
  have hFineMeas (x : V) : MeasurableSet {s | x ∈ fine s} := by
    have hm := measurable_pullback σ x hA₁
    convert hm using 1
    ext s
    exact mem_eventLabeling σ A₁ s x
  have hError (x : V) (hx : x ∈ U) :
      ν.real {s | x ∈ fine s ∆ nor σ (fine s)} ≤ ε / 32 := by
    have hInj : Injective (fun g : J => eval σ g.val x) := by
      intro g h he
      exact Subtype.ext (hUGood x hx g.property h.property he)
    have he : {s | x ∈ fine s ∆ nor σ (fine s)} = {s | pullback σ s x ∈ violation A₁} := by
      ext s
      exact mem_eventLabeling_error σ A₁ s x
    rw [he, measureReal_def, probability_event_pullback σ base x hVJ hInj]
    exact hLawBound
  have hErrSum : ∑ x : V, ν.real {s | x ∈ fine s ∆ nor σ (fine s)} ≤ (r : ℝ) / 8 := by
    have hAux : (∑ x : V, (if x ∈ Uᶜ then (1:ℝ) else 0)) = (Uᶜ.card : ℝ) := by
      have hf : Finset.univ.filter (fun x : V => x ∈ Uᶜ) = Uᶜ := by
        ext x
        simp
      rw [← Finset.sum_filter, hf]
      simp
    calc
      _ ≤ ∑ x : V, (ε / 32 + if x ∈ Uᶜ then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x ∈ U
        · simpa [hx] using hError x hx
        · simp only [Finset.mem_compl, hx, not_false_eq_true, if_true]
          exact measureReal_le_one.trans (by linarith only [hε])
      _ = (N : ℝ) * (ε / 32) + Uᶜ.card := by
        rw [Finset.sum_add_distrib,hAux]
        simp [V,nsmul_eq_mul]
      _ ≤ r / 8 := by
        have hηN := mul_le_mul_of_nonneg_right hηsmall (Nat.cast_nonneg N)
        linarith only [hBad, hηN, hrLower, show (N : ℝ) * (ε/32) = (ε * N) / 32 by ring,
          show ε / 32 * (N : ℝ) = (ε * N) / 32 by ring]
  have hFew : (Fintype.card (NearKernels σ r) : ℝ) *
      Real.exp (-(δ ^ 2 * Fintype.card P / 2)) < 1 / 4 := by
    have hNearReal : (Fintype.card (NearKernels σ r) : ℝ) ≤
        3 * ((N : ℝ) + 1) * Fintype.card (ErrorSets V r) := by
      simp only [Nat.card_eq_fintype_card, V, Fintype.card_fin] at hNear
      exact_mod_cast hNear
    have hExp : Real.exp (-(δ ^ 2 * Fintype.card P / 2)) ≤
        Real.exp (-(δ ^ 2 * ((N : ℝ)/(2*C)) / 2)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPSize (sq_nonneg δ)) (by norm_num))
    exact (mul_le_mul hNearReal hExp (Real.exp_pos _).le (by positivity)).trans_lt hrFew
  apply false_of_reliable_local_labels (ν := ν) σ Subtype.val coarse fine
    hFineMeas (fun i => measurable_bit σ A₀ i.val hA₀)
    (bits_independent σ base P A₀ hDep₀ hPair hPInj) hr hδ hPPos hErrSum ?_ ?_ hFew
  · intro i
    have hInj : Injective (fun g : J => eval σ g.val i.val) := by
      intro g h he
      exact Subtype.ext (hUGood i.val (hPU i.property) g.property h.property he)
    have hDiff := probability_bits_disagree σ base i.val (hDep₀.mono h₀J) (hDep₁.mono h₁J) hInj
    have he : {s | coarse i s ≠ decide (i.val ∈ fine s)} =
        {s | bit σ A₀ i.val s ≠ bit σ A₁ i.val s} := by
      ext s
      change (coarse i s ≠ decide (i.val ∈ fine s)) ↔ _
      rw [← bit_eq_decide_eventLabeling σ A₁ i.val s]
      rfl
    rw [he,hDiff]
    exact hDifference
  · intro i b
    exact bit_marginal_lower_bound σ base i.val hDep₀ (hPInj i.val i.property)
      hDensity₁ hDensity₀ b

/-- Wang, Theorem 5.1, measure assertion. No completion-measurable kernel
exists even with the kernel conditions weakened to almost-everywhere conditions. -/
theorem freeShiftNoBernoulliKernel (n : ℕ) (hn : 1 ≤ n)
    (base : Measure Bool) [IsProbabilityMeasure base]
    (hPos : 0 < base {true}) (hLtOne : base {true} < 1) :
    ¬ HasBernoulliKernelAE n base := by
  rcases eq_or_ne n 1 with rfl | _
  · exact rankOne_no_bernoulli_kernel base hPos hLtOne
  · exact no_kernel_via_permutation_models hn base hPos hLtOne

end BorelGraphMission

end


open BorelGraphMission MeasureTheory
universe u

theorem solution (n : ℕ) (hn : 1 ≤ n)
    (base : Measure Bool) [IsProbabilityMeasure base]
    (hPos : 0 < base {true}) (hLtOne : base {true} < 1) :
    ¬ HasBernoulliKernelAE n base :=
  BorelGraphMission.freeShiftNoBernoulliKernel n hn base hPos hLtOne

#print axioms solution

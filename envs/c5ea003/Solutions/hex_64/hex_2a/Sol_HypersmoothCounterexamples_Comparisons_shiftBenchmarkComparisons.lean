-- Prove2me | solution 1 for HypersmoothCounterexamples.Comparisons.shiftBenchmarkComparisons
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-11-27T18:32:25.303617+00:00
-- url     : https://prove2.me/submissions/103da2b8-c449-4b47-b8be-d4bc9ce05a74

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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Compact
import Theorems.hex_d3.hex_db.Thm_HypersmoothCounterexamples_Comparisons_commonFutureBenchmarkBounds
import Theorems.hex_09.hex_1b.Thm_HypersmoothCounterexamples_Comparisons_freeReplacement
import Theorems.hex_83.hex_7f.Thm_HypersmoothCounterexamples_Comparisons_hypersmooth_of_planar_observations
import Theorems.hex_e7.hex_e1.Thm_HypersmoothCounterexamples_Comparisons_missingPlaneReduction

-- BEGIN RETAINED MODULE HypersmoothProof.Foundations
section


set_option autoImplicit false

namespace HypersmoothCounterexamples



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
-- END RETAINED MODULE HypersmoothProof.Foundations

-- BEGIN RETAINED MODULE ComparisonProof.BenchFoundations
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons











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
-- END RETAINED MODULE ComparisonProof.BenchFoundations

-- BEGIN RETAINED MODULE ComparisonProof.BenchJumpLower
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

/-- Each real carries both the row's tag and the current bit. -/
private def taggedRow (i : ℕ) (x : Cantor) (n : ℕ) : Cantor
  | 0 => x n
  | j + 1 => decide (i = j)

private theorem measurable_taggedRow (i : ℕ) : Measurable (taggedRow i) := by
  apply measurable_pi_lambda
  intro n
  apply measurable_pi_lambda
  intro j
  cases j with
  | zero => exact measurable_pi_apply n
  | succ j => exact measurable_const

private theorem taggedRow_eventual_iff (i j : ℕ) (x y : Cantor) :
    E1 (taggedRow i x) (taggedRow j y) ↔ i = j ∧ E0 x y := by
  constructor
  · rintro ⟨n, h⟩
    have hTag := congrFun (h n le_rfl) (i + 1)
    have hij : i = j := by
      change decide (i = i) = decide (j = i) at hTag
      simpa [eq_comm] using hTag
    exact ⟨hij, ⟨n, fun k hk => congrFun (h k hk) 0⟩⟩
  · rintro ⟨rfl, n, h⟩
    refine ⟨n, fun k hk => funext ?_⟩
    intro b
    cases b with
    | zero => exact h k hk
    | succ b => rfl



theorem bench_E3_borelReducible_bernoulliJump (G : Type*) [AddMonoid G]
    [Countable G] [Infinite G] :
    BorelReducible E3 (BernoulliJump (G := G) E1) := by
  classical
  let e : G ≃ ℕ := Classical.choice (inferInstance : Nonempty (G ≃ ℕ))
  refine ⟨fun (x : ℕ → Cantor) g => taggedRow (e g) (x (e g)), ?_, ?_⟩
  · exact measurable_pi_lambda _ (fun g =>
      (measurable_taggedRow (e g)).comp (measurable_pi_apply (e g)))
  · intro x y
    constructor
    · intro h
      refine ⟨0, fun g => ?_⟩
      rw [add_zero]
      exact (taggedRow_eventual_iff (e g) (e g) _ _).mpr ⟨rfl, h (e g)⟩
    · rintro ⟨c, h⟩
      have hc : c = 0 := by
        have htag := (taggedRow_eventual_iff (e (0 + c)) (e 0) _ _).mp (h 0)
        exact (zero_add c).symm.trans (e.injective htag.1)
      intro i
      subst c
      obtain ⟨g, rfl⟩ := e.surjective i
      have hg := h g
      rw [add_zero] at hg
      exact ((taggedRow_eventual_iff (e g) (e g) _ _).mp hg).2

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.BenchJumpLower

-- BEGIN RETAINED MODULE ComparisonProof.FreshTable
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
-- END RETAINED MODULE ComparisonProof.FreshTable

-- BEGIN RETAINED MODULE ComparisonProof.Core
section



set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem forward_add_eq {I A : Type*} [AddSemigroup I] (a b : I) (x : I → A) :
    forward a (forward b x) = forward (a + b) x := by
  funext v
  exact congrArg x (add_assoc v a b)









theorem commonFuture_pad {I A : Type*} [AddCommSemigroup I] {a b : I} {x y : I → A}
    (h : forward a x = forward b y) (v : I) :
    forward (a + v) x = forward (b + v) y := by
  rw [add_comm a v, add_comm b v, ← forward_add_eq, ← forward_add_eq, h]



theorem forward_measurable {I A : Type*} [Add I] [MeasurableSpace A] (a : I) :
    Measurable (forward (A := A) a) :=
  measurable_pi_lambda _ fun v => measurable_pi_apply (v + a)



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



end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.Core

-- BEGIN RETAINED MODULE ComparisonProof.MarkerPack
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
-- END RETAINED MODULE ComparisonProof.MarkerPack

-- BEGIN RETAINED MODULE ComparisonProof.TwoTracks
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
-- END RETAINED MODULE ComparisonProof.TwoTracks

-- BEGIN RETAINED MODULE HypersmoothProof.PlanarGeometry
section


set_option autoImplicit false

namespace HypersmoothCounterexamples







def planarPoint (s : Increasing) : PlanarArrays := ⟨planarLabel s, ⟨s, rfl⟩⟩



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



@[simp] theorem planarPoint_planarRead (x : PlanarArrays) : planarPoint (planarRead x) = x := by
  apply Subtype.ext
  funext v
  change x.val (siteEquiv.symm (siteEquiv v)) = x.val v
  rw [Equiv.symm_apply_apply]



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







end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.PlanarGeometry

-- BEGIN RETAINED MODULE HypersmoothProof.BinaryEncoding
section



set_option autoImplicit false

namespace HypersmoothCounterexamples

/-- One additional coordinate codes a natural label below the diagonal marker. -/
def binaryCode {Q : Type*} (x : ℕ × Q → ℕ) (v : ℕ × Q × ℕ) : Bool :=
  if v.2.2 = v.1 then true
  else if v.2.2 < v.1 then decide (x (v.2.2, v.2.1) = v.1-v.2.2-1) else false

theorem continuous_binaryCode {Q : Type*} :
    Continuous (binaryCode : (ℕ × Q → ℕ) → (ℕ × Q × ℕ → Bool)) := by
  apply continuous_pi
  rintro ⟨p, q, t⟩
  by_cases heq : t = p
  · simpa [binaryCode,heq] using
      (continuous_const : Continuous (fun _ : ℕ × Q → ℕ => true))
  · by_cases hlt : t < p
    · simpa [binaryCode,heq,hlt] using
        (continuous_of_discreteTopology (f := fun j : ℕ => decide (j = p-t-1))).comp
          (continuous_apply (t,q) : Continuous (fun x : ℕ × Q → ℕ => x (t,q)))
    · simpa [binaryCode,heq,hlt] using
        (continuous_const : Continuous (fun _ : ℕ × Q → ℕ => false))

@[simp] theorem binaryCode_diag {Q : Type*} (x : ℕ × Q → ℕ) (p : ℕ) (q : Q) :
    binaryCode x (p,q,p) = true := by simp [binaryCode]

theorem le_of_binaryCode_true {Q : Type*} {x : ℕ × Q → ℕ} {p t : ℕ} {q : Q}
    (h : binaryCode x (p,q,t) = true) : t ≤ p := by
  by_contra! hn
  simp [binaryCode,show t ≠ p by omega,show ¬ t < p by omega] at h

theorem binaryCode_at_label {Q : Type*} (x : ℕ × Q → ℕ) (t j : ℕ) (q : Q) :
    binaryCode x (t+j+1,q,t) = true ↔ x (t,q) = j := by
  simp [binaryCode,show t ≠ t+j+1 by omega,show t < t+j+1 by omega,
    show t+j+1-t-1 = j by omega]

theorem binaryCode_forward {Q : Type*} [Add Q] (x : ℕ × Q → ℕ) (a : ℕ × Q) :
    binaryCode (forward a x) = forward (a.1,a.2,a.1) (binaryCode x) := by
  funext v
  rcases v with ⟨p,q,t⟩
  change (if t = p then true else if t < p then
      decide (x (t+a.1,q+a.2) = p-t-1) else false) =
    (if t+a.1 = p+a.1 then true else if t+a.1 < p+a.1 then
      decide (x (t+a.1,q+a.2) = (p+a.1)-(t+a.1)-1) else false)
  simp only [show (t+a.1 = p+a.1) ↔ t = p by omega,
    show (t+a.1 < p+a.1) ↔ t < p by omega,
    show (p+a.1)-(t+a.1)-1 = p-t-1 by omega]

theorem binaryCode_marker_le {Q : Type*} [AddMonoid Q] {x y : ℕ × Q → ℕ}
    {a a' c c' : ℕ} {b b' : Q}
    (h : forward (a,b,c) (binaryCode x) = forward (a',b',c') (binaryCode y)) :
    a+c' ≤ a'+c := by
  let p := c+c'
  let t := p+a-c
  have htc : t+c = p+a := by dsimp [t,p]; omega
  have hpoint := congrFun h (p,0,t)
  change binaryCode x (p+a,0+b,t+c) = binaryCode y (p+a',0+b',t+c') at hpoint
  rw [htc,binaryCode_diag] at hpoint
  have hle := le_of_binaryCode_true hpoint.symm
  omega

theorem binaryCode_reflects_translation {Q : Type*} [AddMonoid Q] {x y : ℕ × Q → ℕ}
    {a a' c c' : ℕ} {b b' : Q}
    (h : forward (a,b,c) (binaryCode x) = forward (a',b',c') (binaryCode y)) :
    a+c' = a'+c ∧ forward (a+c,b) x = forward (a+c',b') y := by
  have hmarker : a+c' = a'+c := le_antisymm (binaryCode_marker_le h) (binaryCode_marker_le h.symm)
  refine ⟨hmarker, funext fun v => ?_⟩
  rcases v with ⟨n,q⟩
  let t := n+a
  let j := x (t+c,q+b)
  let p := t+c+j+1-a
  have hpa : p+a = t+c+j+1 := by dsimp [p,t]; omega
  have hpa' : p+a' = t+c'+j+1 := by omega
  have hpoint := congrFun h (p,q,t)
  change binaryCode x (p+a,q+b,t+c) = binaryCode y (p+a',q+b',t+c') at hpoint
  rw [hpa,hpa',show t+c+j+1 = (t+c)+j+1 by rfl,show t+c'+j+1 = (t+c')+j+1 by rfl] at hpoint
  have hx : binaryCode x ((t+c)+j+1,q+b,t+c) = true :=
    (binaryCode_at_label x (t+c) j (q+b)).mpr rfl
  have hy := (binaryCode_at_label y (t+c') j (q+b')).mp (hpoint.symm.trans hx)
  change x (n+(a+c),q+b) = y (n+(a+c'),q+b')
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact hy.symm

theorem binaryCode_commonFuture {Q : Type*} [AddMonoid Q] (x y : ℕ × Q → ℕ) :
    CommonFuture x y ↔ CommonFuture (binaryCode x) (binaryCode y) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨(a.1,a.2,a.1),(b.1,b.2,b.1),
      (binaryCode_forward x a).symm.trans ((congrArg binaryCode h).trans (binaryCode_forward y b))⟩
  · rintro ⟨⟨a,b,c⟩,⟨a',b',c'⟩,h⟩
    exact ⟨(a+c,b),(a+c',b'),(binaryCode_reflects_translation h).2⟩

theorem binaryCode_free {Q : Type*} [AddMonoid Q] {x : ℕ × Q → ℕ}
    (hx : HasFreeTranslates x) : HasFreeTranslates (binaryCode x) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  obtain ⟨hmarker, hxshift⟩ := binaryCode_reflects_translation h
  have hpair := hx hxshift
  have hc : c = c' := Nat.add_left_cancel (congrArg Prod.fst hpair)
  have hb : b = b' := congrArg Prod.snd hpair
  have ha : a = a' := by omega
  rw [ha,hb,hc]

end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.BinaryEncoding

-- BEGIN RETAINED MODULE HypersmoothProof.BinaryReduction
section



set_option autoImplicit false
noncomputable section

namespace HypersmoothCounterexamples

def tagCode (d : ℕ) : ℕ × Quadrant d → ℕ :=
  Classical.choose (exists_injective_nat (ℕ × Quadrant d))

theorem tagCode_injective (d : ℕ) : Function.Injective (tagCode d) :=
  Classical.choose_spec (exists_injective_nat (ℕ × Quadrant d))

def taggedArray (d : ℕ) (s : Increasing) (v : ℕ × (ℕ × Quadrant d)) : ℕ :=
  tagCode d (planarLabel s (v.1,v.2.1), v.2.2)

theorem continuous_taggedArray (d : ℕ) : Continuous (taggedArray d) := by
  apply continuous_pi
  intro v
  exact (continuous_of_discreteTopology (f := fun n : ℕ => tagCode d (n,v.2.2))).comp
    ((continuous_apply (v.1,v.2.1)).comp continuous_planarLabel)

theorem taggedArray_reflects_translation (d : ℕ) {s t : Increasing}
    {a b : ℕ × (ℕ × Quadrant d)}
    (h : forward a (taggedArray d s) = forward b (taggedArray d t)) :
    a.2.2 = b.2.2 ∧ forward (a.1,a.2.1) (planarLabel s) = forward (b.1,b.2.1) (planarLabel t) := by
  have heq (v : ℕ × ℕ) :
      (planarLabel s (v + (a.1,a.2.1)), (0 : Quadrant d) + a.2.2) =
        (planarLabel t (v + (b.1,b.2.1)), (0 : Quadrant d) + b.2.2) :=
    tagCode_injective d (congrFun h (v.1,v.2,0))
  exact ⟨by simpa using congrArg Prod.snd (heq 0), funext fun v => congrArg Prod.fst (heq v)⟩

theorem taggedArray_commonFuture (d : ℕ) (s t : Increasing) :
    IncreasingRelation s t ↔ CommonFuture (taggedArray d s) (taggedArray d t) := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨(a.1,a.2,0),(b.1,b.2,0),funext fun v => ?_⟩
    change tagCode d (planarLabel s ((v.1,v.2.1)+a), v.2.2+0) =
      tagCode d (planarLabel t ((v.1,v.2.1)+b), v.2.2+0)
    rw [h]
  · rintro ⟨a,b,h⟩
    exact ⟨(a.1,a.2.1),(b.1,b.2.1),congrFun (taggedArray_reflects_translation d h).2⟩

theorem taggedArray_free (d : ℕ) (s : Increasing) : HasFreeTranslates (taggedArray d s) := by
  intro a b h
  obtain ⟨hw,hplane⟩ := taggedArray_reflects_translation d h
  have hp := planarLabel_free s hplane
  have hi : a.1 = b.1 := congrArg (fun v : ℕ × ℕ => v.1) hp
  have hj : a.2.1 = b.2.1 := congrArg (fun v : ℕ × ℕ => v.2) hp
  exact Prod.ext hi (Prod.ext hj hw)

/-- The first three coordinates are the two planar coordinates and the marker coordinate. -/
def binaryCoordinates (d : ℕ) : Quadrant (d+3) ≃+ ℕ × (ℕ × Quadrant d) × ℕ where
  toFun v := (v 0, (Fin.tail v 0, Fin.tail (Fin.tail (Fin.tail v))), Fin.tail (Fin.tail v) 0)
  invFun v := Fin.cons v.1 (Fin.cons v.2.1.1 (Fin.cons v.2.2 v.2.1.2))
  left_inv v := by simp only [Fin.cons_self_tail]
  right_inv v := by simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta]
  map_add' a b := rfl

theorem forward_reindex {I J A : Type*} [Add I] [Add J]
    (e : J ≃+ I) (x : I → A) (a : J) :
    forward a (x ∘ e) = forward (e a) x ∘ e := by
  funext v
  change x (e (v+a)) = x (e v + e a)
  rw [map_add]

theorem commonFuture_reindex {I J A : Type*} [Add I] [Add J]
    (e : J ≃+ I) (x y : I → A) :
    CommonFuture x y ↔ CommonFuture (x ∘ e) (y ∘ e) := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨e.symm a,e.symm b,?_⟩
    rw [forward_reindex,forward_reindex,e.apply_symm_apply,e.apply_symm_apply,h]
  · rintro ⟨a,b,h⟩
    rw [forward_reindex,forward_reindex] at h
    refine ⟨e a,e b,funext fun v => ?_⟩
    obtain ⟨w,rfl⟩ := e.surjective v
    exact congrFun h w

theorem free_reindex {I J A : Type*} [Add I] [Add J]
    (e : J ≃+ I) {x : I → A} (hx : HasFreeTranslates x) : HasFreeTranslates (x ∘ e) := by
  intro a b h
  change forward a (x ∘ e) = forward b (x ∘ e) at h
  rw [forward_reindex,forward_reindex] at h
  apply e.injective
  apply hx
  funext v
  obtain ⟨w,rfl⟩ := e.surjective v
  exact congrFun h w

def binaryReduction (d : ℕ) (s : Increasing) : BinaryFreeSpace (d+3) :=
  ⟨binaryCode (taggedArray d s) ∘ binaryCoordinates d,
    free_reindex _ (binaryCode_free (taggedArray_free d s))⟩

theorem continuous_binaryReduction (d : ℕ) : Continuous (binaryReduction d) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro v
  exact (continuous_apply (binaryCoordinates d v)).comp
    (continuous_binaryCode.comp (continuous_taggedArray d))

theorem binaryReduction_iff (d : ℕ) (s t : Increasing) :
    IncreasingRelation s t ↔ BinaryFreeRelation (d+3) (binaryReduction d s) (binaryReduction d t) :=
  (taggedArray_commonFuture d s t).trans ((binaryCode_commonFuture _ _).trans
    (commonFuture_reindex (binaryCoordinates d) _ _))

theorem increasing_borelReducible_binaryFree (d : ℕ) :
    BorelReducible IncreasingRelation (BinaryFreeRelation (d+3)) :=
  ⟨binaryReduction d, (continuous_binaryReduction d).measurable, binaryReduction_iff d⟩

end HypersmoothCounterexamples

end
end
-- END RETAINED MODULE HypersmoothProof.BinaryReduction

-- BEGIN RETAINED MODULE HypersmoothProof.PlanarAssembly
section




set_option autoImplicit false

namespace HypersmoothCounterexamples

theorem increasing_borelReducible_planar : BorelReducible IncreasingRelation PlanarRelation :=
  ⟨planarPoint, continuous_planarPoint.measurable, increasingRelation_iff_planarRelation⟩





end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.PlanarAssembly

-- BEGIN RETAINED MODULE HypersmoothProof.RamseyBasics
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
-- END RETAINED MODULE HypersmoothProof.RamseyBasics

-- BEGIN RETAINED MODULE HypersmoothProof.GalvinPrikry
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





end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.GalvinPrikry

-- BEGIN RETAINED MODULE HypersmoothProof.Overlap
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



def extendSigns (s : List Bool) (r : ℕ) : List Bool :=
  copies s (r+1) ++ copies (inverse s) r

theorem total_extendSigns (s : List Bool) (r : ℕ) (hs : total s = 1) :
    total (extendSigns s r) = 1 := by
  simp [extendSigns,total_append,total_copies,total_inverse,hs]





theorem Walk.extend {s : List Bool} {x : V} (h : Walk R s x x) (r : ℕ) :
    Walk R (extendSigns s r) x x :=
  (h.repeat (r+1)).append (h.reverse.repeat r)

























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





end OverlapProof



end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.Overlap

-- BEGIN RETAINED MODULE HypersmoothProof.PlanarBlocks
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
-- END RETAINED MODULE HypersmoothProof.PlanarBlocks

-- BEGIN RETAINED MODULE HypersmoothProof.PlanarProper
section




set_option autoImplicit false

open Set Topology

namespace HypersmoothCounterexamples



theorem continuous_increasingShift (a : ℕ × ℕ) : Continuous (increasingShift a) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact (continuous_apply (siteIndex (siteEquiv.symm n + a))).comp continuous_subtype_val







end HypersmoothCounterexamples

end
-- END RETAINED MODULE HypersmoothProof.PlanarProper

-- BEGIN RETAINED MODULE ComparisonProof.BenchShiftFamilies
section






set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

def planarTaggedCoordinates (d : ℕ) : Quadrant (d + 2) ≃+ ℕ × (ℕ × Quadrant d) where
  toFun v := (v 0, Fin.tail v 0, Fin.tail (Fin.tail v))
  invFun v := Fin.cons v.1 (Fin.cons v.2.1 v.2.2)
  left_inv v := by simp only [Fin.cons_self_tail]
  right_inv v := by simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta]
  map_add' _ _ := rfl

theorem increasing_to_freeNatural (d : ℕ) :
    BorelReducible IncreasingRelation (FreeShiftRel (d + 2) ℕ) := by
  let e := planarTaggedCoordinates d
  let f (x : Increasing) : FreeArray (d + 2) ℕ :=
    ⟨taggedArray d x ∘ e, free_reindex e (taggedArray_free d x)⟩
  have cont : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_pi fun a => (continuous_apply (e a)).comp (continuous_taggedArray d)
  exact ⟨f, cont.measurable, fun x y =>
    (taggedArray_commonFuture d x y).trans (commonFuture_reindex e _ _)⟩

theorem freeNatural_to_freeCantor (d : ℕ) :
    BorelReducible (FreeShiftRel d ℕ) (FreeShiftRel d Cantor) := by
  let g (n : ℕ) : Cantor := fun j => decide (n = j)
  have inj : Function.Injective g := by
    intro n m h
    simpa [g, eq_comm] using congrFun h n
  let f (x : FreeArray d ℕ) : FreeArray d Cantor := ⟨g ∘ x.val, fun _ _ eq => x.property
    (funext fun u => inj (congrFun eq u))⟩
  refine ⟨f, (measurable_pi_lambda _ (fun a => (measurable_of_countable g).comp
    ((measurable_pi_apply a).comp measurable_subtype_coe))).subtype_mk, fun x y => ?_⟩
  constructor
  · rintro ⟨a, b, eq⟩
    exact ⟨a, b, funext fun u => congrArg g (congrFun eq u)⟩
  · rintro ⟨a, b, eq⟩
    exact ⟨a, b, funext fun u => inj (congrFun eq u)⟩

/-- The label records the site and reads a bit of the row indexed by its second coordinate. -/
noncomputable def planarE1Point (x : ℕ → Cantor) : Increasing :=
  ⟨fun n => 2 * n + (if x (siteEquiv.symm n).2 (bitSchedule (siteEquiv.symm n).1) then 1 else 0), by
    intro i j hij
    dsimp only
    split <;> split <;> omega⟩

theorem planarE1Point_label (x : ℕ → Cantor) (v : ℕ × ℕ) :
    planarLabel (planarE1Point x) v = 2 * siteIndex v + (if x v.2 (bitSchedule v.1) then 1 else 0) := by
  change 2 * siteEquiv v + (if x (siteEquiv.symm (siteEquiv v)).2 (bitSchedule (siteEquiv.symm (siteEquiv v)).1) then 1 else 0) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem E1_to_increasing : BorelReducible E1 IncreasingRelation := by
  have cont : Continuous planarE1Point := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    exact (continuous_of_discreteTopology : Continuous (fun b : Bool => 2 * n + (if b then 1 else 0))).comp
      ((continuous_apply (bitSchedule (siteEquiv.symm n).1)).comp (continuous_apply (siteEquiv.symm n).2))
  refine ⟨planarE1Point, cont.measurable, fun x y => ?_⟩
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(0,n), (0,n), fun v => ?_⟩
    rw [planarE1Point_label, planarE1Point_label]
    have he := hn (v.2 + n) (Nat.le_add_left n v.2)
    change x (v + (0, n)).2 = y (v + (0, n)).2 at he
    rw [he]
  · rintro ⟨a, b, h⟩
    have same : a = b := by
      have e := h 0
      simp only [zero_add, planarE1Point_label] at e
      apply siteIndex_injective
      split at e <;> split at e <;> omega
    subst b
    refine ⟨a.2, fun row hr => ?_⟩
    funext j
    obtain ⟨n, hn, hs⟩ := bitSchedule_unbounded j a.1
    have eq := h (n - a.1, row - a.2)
    have v : (n - a.1, row - a.2) + a = (n,row) := Prod.ext
      (Nat.sub_add_cancel hn) (Nat.sub_add_cancel hr)
    rw [v, planarE1Point_label, planarE1Point_label, hs] at eq
    cases ex : x row j <;> cases ey : y row j <;> simp_all

theorem increasing_to_benchmarked (R : BenchmarkedShift) : BorelReducible IncreasingRelation R.rel := by
  cases R with
  | triangular => exact increasing_borelReducible_planar
  | natural d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact (increasing_to_freeNatural r).trans (borelReducible_from_subtype _ _)
  | cantor d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact ((increasing_to_freeNatural r).trans (freeNatural_to_freeCantor _)).trans
      (borelReducible_from_subtype _ _)
  | binary d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 3 := ⟨d - 3, by omega⟩
    exact (increasing_borelReducible_binaryFree r).trans (borelReducible_from_subtype _ _)
  | naturalFree d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact increasing_to_freeNatural r
  | cantorFree d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
    exact (increasing_to_freeNatural r).trans (freeNatural_to_freeCantor _)
  | binaryFree d hd =>
    obtain ⟨r, rfl⟩ : ∃ r, d = r + 3 := ⟨d - 3, by omega⟩
    exact increasing_borelReducible_binaryFree r



theorem benchmarked_to_cantor (R : BenchmarkedShift) : ∃ d, BorelReducible R.rel (ShiftRel d Cantor) := by
  cases R with
  | triangular =>
    have back : BorelReducible PlanarRelation IncreasingRelation := by
      refine ⟨planarRead, continuous_planarRead.measurable, fun x y => ?_⟩
      have e := increasingRelation_iff_planarRelation (planarRead x) (planarRead y)
      simpa only [planarPoint_planarRead] using e.symm
    exact ⟨2, (back.trans ((increasing_to_freeNatural 0).trans (borelReducible_from_subtype _ _))).trans
      (shiftRel_nat_to_cantor 2)⟩
  | natural d _ => exact ⟨d, shiftRel_nat_to_cantor d⟩
  | cantor d _ => exact ⟨d, ⟨id, measurable_id, fun _ _ => Iff.rfl⟩⟩
  | binary d _ => exact ⟨d, (shiftRel_bool_to_nat d).trans (shiftRel_nat_to_cantor d)⟩
  | naturalFree d _ => exact ⟨d, (borelReducible_from_subtype _ _).trans (shiftRel_nat_to_cantor d)⟩
  | cantorFree d _ => exact ⟨d, borelReducible_from_subtype
      {x : Quadrant d → Cantor | HasFreeTranslates x} (ShiftRel d Cantor)⟩
  | binaryFree d _ => exact ⟨d, (borelReducible_from_subtype _ _).trans
      ((shiftRel_bool_to_nat d).trans (shiftRel_nat_to_cantor d))⟩



theorem E3_to_E1Power : BorelReducible E3 (PowerRel (ι := ℕ) E1) := by
  let f (x : ℕ → Cantor) (i j : ℕ) : Cantor := fun _ => x i j
  refine ⟨f, measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
    measurable_pi_lambda _ (fun _ => (measurable_pi_apply j).comp (measurable_pi_apply i)))), ?_⟩
  intro x y
  constructor
  · intro h i
    obtain ⟨n, hn⟩ := h i
    exact ⟨n, fun j hj => funext fun _ => hn j hj⟩
  · intro h i
    obtain ⟨n, hn⟩ := h i
    exact ⟨n, fun j hj => congrFun (hn j hj) 0⟩

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.BenchShiftFamilies

-- BEGIN RETAINED MODULE ComparisonProof.BenchPowerReading
section




set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

abbrev E1PowerPoint := ℕ → ℕ → Cantor

theorem increasing_related_crop (a : ℕ × ℕ) (x : Increasing) :
    IncreasingRelation x (increasingShift a x) := by
  refine ⟨a, 0, fun u => ?_⟩
  rw [add_zero, planarLabel_increasingShift]

theorem read_E1Power_cuts (f : Increasing → E1PowerPoint) (hf : Measurable f)
    (hom : ∀ x y, IncreasingRelation x y → PowerRel (ι := ℕ) E1 (f x) (f y)) :
    ∃ (M : Set ℕ) (cut : (ℕ × ℕ) → ℕ → Increasing → ℕ), M.Infinite ∧
      (∀ a i x j, cut a i x ≤ j → f x i j = f (increasingShift a x) i j) ∧
      (∀ a i, Continuous (fun x : RamseyCone M => cut a i x.val)) ∧
      ∀ i j k, Continuous (fun x : RamseyCone M => f x.val i j k) := by
  classical
  have hWitness (a : ℕ × ℕ) (i : ℕ) (x : Increasing) :
      ∃ n : ℕ, ∀ j, n ≤ j → f x i j = f (increasingShift a x) i j :=
    hom _ _ (increasing_related_crop a x) i
  let cut (a : ℕ × ℕ) (i : ℕ) (x : Increasing) := Nat.find (hWitness a i x)
  have cutMeas (a : ℕ × ℕ) (i : ℕ) : Measurable (cut a i) := by
    refine measurable_find (hWitness a i) fun n => ?_
    rw [show {x | ∀ j : ℕ, n ≤ j → f x i j = f (increasingShift a x) i j} =
        ⋂ j : ℕ, ⋂ _ : n ≤ j, {x | f x i j = f (increasingShift a x) i j} by
      ext x
      simp]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf))
        (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).comp (continuous_increasingShift a).measurable)
  let C : ((ℕ × ℕ) × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) → Set Increasing :=
    Sum.elim (fun t => {x | cut t.1 t.2.1 x = t.2.2}) (fun t => {x | f x t.1 t.2.1 t.2.2 = true})
  have hm (j : ((ℕ × ℕ) × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) : MeasurableSet (C j) := by
    cases j with
    | inl p => exact (measurableSet_singleton p.2.2).preimage (cutMeas p.1 p.2.1)
    | inr p => exact (measurableSet_singleton true).preimage ((measurable_pi_apply p.2.2).comp
        ((measurable_pi_apply p.2.1).comp ((measurable_pi_apply p.1).comp hf)))
  obtain ⟨M, _, hM, hRead⟩ := ramsey_read_borel_sets C hm Set.univ Set.infinite_univ
  refine ⟨M, cut, hM, fun a i x j => Nat.find_spec (hWitness a i x) j, fun a i => ?_, fun i j k => ?_⟩
  · apply continuous_of_prefix_locally
    intro x
    obtain ⟨len, hlen⟩ := hRead (.inl (a, i, cut a i x.val))
    exact ⟨len, fun y he => (hlen x.val x.property y.val y.property he).mp rfl⟩
  · apply continuous_of_prefix_locally
    intro x
    obtain ⟨len, hlen⟩ := hRead (.inr (i, j, k))
    refine ⟨len, fun y h => ?_⟩
    have e : f x.val i j k = true ↔ f y.val i j k = true := hlen _ x.property _ y.property h
    cases hx : f x.val i j k <;> cases hy : f y.val i j k <;> simp_all

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.BenchPowerReading

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTester
section





set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons





theorem le_slideGrade {k : ℕ} (a : Quadrant (k + 1)) (i : Fin (k + 1)) :
    a i ≤ slideGrade a :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def slideCoordinate {k : ℕ} (j : Fin k) (a : Quadrant (k + 1)) : ℕ × ℕ :=
  (slideGrade a - a j.succ, a j.succ)

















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









end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesTester

-- BEGIN RETAINED MODULE ComparisonProof.SlidesBoxes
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



theorem alphabetRank_injectiveOn (I : Finset ℕ) : InjOn (alphabetRank I) (I : Set ℕ) := by
  intro x hx y hy hxy
  obtain ⟨r,rfl⟩ := rankLetter_surjOn I hx
  obtain ⟨s,rfl⟩ := rankLetter_surjOn I hy
  rw [alphabetRank_rankLetter,alphabetRank_rankLetter] at hxy
  exact congrArg (rankLetter I) (Fin.ext hxy)

end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesBoxes

-- BEGIN RETAINED MODULE ComparisonProof.SlidesWords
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



end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesWords

-- BEGIN RETAINED MODULE ComparisonProof.SlidesRankWindow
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



theorem headRankBounds (I : Finset ℕ) (r : ℕ) (hI : r ≤ I.card) :
    RankWindowBounds I r id 0 := by
  intro i
  simpa using i.isLt.trans_le hI





end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesRankWindow

-- BEGIN RETAINED MODULE ComparisonProof.SlidesPaddedWalk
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
-- END RETAINED MODULE ComparisonProof.SlidesPaddedWalk

-- BEGIN RETAINED MODULE ComparisonProof.SlidesPairs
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
-- END RETAINED MODULE ComparisonProof.SlidesPairs

-- BEGIN RETAINED MODULE ComparisonProof.SlidesCorridorLabels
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
-- END RETAINED MODULE ComparisonProof.SlidesCorridorLabels

-- BEGIN RETAINED MODULE ComparisonProof.SlidesCorridorShell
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
-- END RETAINED MODULE ComparisonProof.SlidesCorridorShell

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTailData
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
-- END RETAINED MODULE ComparisonProof.SlidesTailData

-- BEGIN RETAINED MODULE ComparisonProof.SlidesRank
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



theorem slideMatrix_columns_bound {k D N : ℕ} {a a' : Fin k → Quadrant D}
    (hCrop : ∀ j i, a j i ≤ cropBound N ∧ a' j i ≤ cropBound N) :
    ∀ i j, (slideMatrix a a' i j).natAbs ≤ cropBound N := by
  intro i j
  obtain ⟨ha,hb⟩ := hCrop j i
  change ((a' j i : ℤ) - (a j i : ℤ)).natAbs ≤ cropBound N
  omega



theorem agreeBefore_of_le {k n m : ℕ} {p q : TesterSpace k} (h : agreeBefore m p q) (hle : n ≤ m) :
    agreeBefore n p q := fun i hi j => h i (hi.trans_le hle) j



end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesRank

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTransportUnits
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
-- END RETAINED MODULE ComparisonProof.SlidesTransportUnits

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTransportMacro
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
-- END RETAINED MODULE ComparisonProof.SlidesTransportMacro

-- BEGIN RETAINED MODULE ComparisonProof.SlidesTransport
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





end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.SlidesTransport

-- BEGIN RETAINED MODULE ComparisonProof.SlidesRationalDensity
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
-- END RETAINED MODULE ComparisonProof.SlidesRationalDensity

-- BEGIN RETAINED MODULE ComparisonProof.PeriodsBasic
section




set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

universe u

def integralSite {d : ℕ} (a : Quadrant d) : Fin d → ℤ :=
  fun i => (a i : ℤ)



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



end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.PeriodsBasic

-- BEGIN RETAINED MODULE ComparisonProof.PeriodsRational
section






set_option autoImplicit false

open scoped BigOperators DirectSum

namespace HypersmoothCounterexamples.Comparisons

def rationalSite {d : ℕ} (x : Fin d → ℤ) : Fin d → ℚ := fun i => x i

@[simp] theorem rationalSite_zero {d : ℕ} :
    rationalSite (0 : Fin d → ℤ) = 0 := by
  funext i
  simp [rationalSite]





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







/-- The finite torsion factor and the free integral coordinates of a period quotient. -/
structure PeriodLatticeModel (D r : ℕ) (P : AddSubgroup (Fin D → ℤ)) where
  Torsion : Type
  [group : AddCommGroup Torsion]
  [finite : Finite Torsion]
  map : (Fin D → ℤ) →+ (Fin r → ℤ) × Torsion
  surjective : Function.Surjective map
  mem_ker : ∀ z, map z = 0 ↔ z ∈ P

attribute [instance] PeriodLatticeModel.group PeriodLatticeModel.finite





end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.PeriodsRational

-- BEGIN RETAINED MODULE ComparisonProof.SlidesIntegerCone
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
-- END RETAINED MODULE ComparisonProof.SlidesIntegerCone

-- BEGIN RETAINED MODULE ComparisonProof.SlidesBudgets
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
-- END RETAINED MODULE ComparisonProof.SlidesBudgets

-- BEGIN RETAINED MODULE ComparisonProof.SlidesSelection
section


set_option autoImplicit false

open Set

namespace HypersmoothCounterexamples.Comparisons



/-- Thin a reservoir at each shell, and put all of the next shell's
alphabets in the thinned reservoir. -/
theorem selectSlideAlphabets {k : ℕ} {L : Set ℕ} (hL : L.Infinite) (b : ℕ → ℕ)
    (P : ℕ → Finset ℕ → Set ℕ → Prop)
    (hThin : ∀ n (s : RamseyStage L), ∃ R ⊆ s.pool, R.Infinite ∧ P n s.stem R) :
    ∃ I : SlideAlphabets k, orderedSlideAlphabets I b ∧ (∀ n j, (I n j : Set ℕ) ⊆ L) ∧
      ∀ n, ∃ (stem : Finset ℕ) (pool : Set ℕ), P n stem pool ∧
        (∀ m < n, ∀ j, I m j ⊆ stem) ∧
        (∀ m ≥ n, ∀ j, (I m j : Set ℕ) ⊆ pool) := by
  classical
  let R (n : ℕ) (s : RamseyStage L) := (hThin n s).choose
  have hR (n : ℕ) (s : RamseyStage L) :
      R n s ⊆ s.pool ∧ (R n s).Infinite ∧ P n s.stem (R n s) := (hThin n s).choose_spec
  let width (n : ℕ) : ℕ := 2 * b n + 1
  let word (n : ℕ) (s : RamseyStage L) := enumerateIncreasing (R n s) (hR n s).2.1
  have word_mem (n : ℕ) (s : RamseyStage L) (i : ℕ) : (word n s).val i ∈ R n s := by
    rw [← range_enumerateIncreasing (R n s) (hR n s).2.1]
    exact mem_range_self _
  let pick (n : ℕ) (s : RamseyStage L) (j : Fin k) :=
    (Finset.univ : Finset (Fin (width n))).image (fun a => (word n s).val (j.val * width n + a.val))
  have pick_mem (n : ℕ) (s : RamseyStage L) (j : Fin k) {x : ℕ} (hx : x ∈ pick n s j) :
      x ∈ R n s := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact word_mem n s _
  have pick_card (n : ℕ) (s : RamseyStage L) (j : Fin k) : (pick n s j).card = width n := by
    change ((Finset.univ : Finset (Fin (width n))).image
      (fun a => (word n s).val (j.val * width n + a.val))).card = _
    rw [Finset.card_image_of_injective]
    · simp
    · intro i t h
      apply Fin.ext
      have h' := (word n s).property.injective h
      omega
  have pick_order (n : ℕ) (s : RamseyStage L) (i j : Fin k) (hij : i < j) :
      ∀ x ∈ pick n s i, ∀ y ∈ pick n s j, x < y := by
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    apply (word n s).property
    have hi : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
    have hinc := Nat.mul_le_mul_right (width n) hi
    rw [Nat.add_mul,one_mul] at hinc
    have ha := a.isLt
    omega
  let nextStem (n : ℕ) (s : RamseyStage L) := s.stem ∪ Finset.univ.biUnion (pick n s)
  let next (n : ℕ) (s : RamseyStage L) : RamseyStage L :=
    { stem := nextStem n s
      pool := R n s ∩ Ioi ((nextStem n s).sup id)
      subset_base := inter_subset_left.trans ((hR n s).1.trans s.subset_base)
      infinite_pool := tail_infinite (hR n s).2.1 _
      stem_below := by
        intro x hx y hy
        exact (Finset.le_sup (f := id) hx).trans_lt hy.2 }
  let initial : RamseyStage L :=
    { stem := ∅, pool := L, subset_base := subset_rfl, infinite_pool := hL, stem_below := by
        intro _ h
        simp at h }
  let S : ℕ → RamseyStage L := Nat.rec initial next
  let I : SlideAlphabets k := fun n => pick n (S n)
  have hPool : Antitone (fun n => (S n).pool) :=
    antitone_nat_of_succ_le fun n => inter_subset_left.trans (hR n (S n)).1
  have hStem : Monotone (fun n => (S n).stem) :=
    monotone_nat_of_le_succ fun n => Finset.subset_union_left
  have hPickStem (n : ℕ) (j : Fin k) : I n j ⊆ (S (n+1)).stem := by
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩)
  have hPickPool (n : ℕ) (j : Fin k) : (I n j : Set ℕ) ⊆ (S n).pool :=
    fun x hx => (hR n (S n)).1 (pick_mem n (S n) j hx)
  refine ⟨I,⟨fun n j => pick_card n (S n) j,?_⟩,
    fun n j => (hPickPool n j).trans (S n).subset_base, ?_⟩
  · intro n m i j h x hx y hy
    rcases h with hnm | ⟨rfl,hij⟩
    · exact (S m).stem_below x (hStem (Nat.succ_le_of_lt hnm) (hPickStem n i hx))
        y (hPickPool m j hy)
    · exact pick_order n (S n) i j hij x hx y hy
  · intro n
    refine ⟨(S n).stem,R n (S n),(hR n (S n)).2.2,
      fun m hm j => (hPickStem m j).trans (hStem (Nat.succ_le_of_lt hm)),?_⟩
    intro m hm j
    by_cases hnm : m=n
    · subst m
      exact fun _ hx => pick_mem n (S n) j hx
    · have hs : n+1 ≤ m := by omega
      exact (hPickPool m j).trans ((hPool hs).trans inter_subset_left)



end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesSelection

-- BEGIN RETAINED MODULE ComparisonProof.SlidesShellPaths
section




set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

open HypersmoothCounterexamples.OverlapProof

abbrev WholeWordProduct {k : ℕ} (I : SlideAlphabets k) :=
  ∀ (n : ℕ) (j : Fin k), IncreasingWord (I n j) (n+1)

noncomputable def assembleWords {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) : TesterSpace k :=
  slideBoxDecode hI (fun n j => ⟨fun q => (w n j).val
    ⟨q.val,by simpa only [Nat.zero_add] using q.isLt⟩,
    fun _ _ h => (w n j).property.1 h, fun _ => (w n j).property.2 _⟩)



theorem assembleWords_mem {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (w : WholeWordProduct I) :
    assembleWords hI w ∈ slideBox I := slideBoxDecode_mem hI _















def chosenHeadWords {k : ℕ} {I : SlideAlphabets k} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) (hRank : enoughRanksForClosedWalks b) : WholeWordProduct I :=
  fun n j => rankWindow (I n j) (n+1) id strictMono_id 0
    (headRankBounds _ _ (by have h := hRank n; rw [hI.1] ; omega))





end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.SlidesShellPaths

-- BEGIN RETAINED MODULE ComparisonProof.BenchPower
section





set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem singleSlide_crops {x y : TesterSpace 1} (h : positiveSlide 1 0 x y) :
    increasingShift (1, 1) (x 0) = increasingShift (2, 0) (y 0) := by
  apply planarLabel_injective
  funext v
  rw [planarLabel_increasingShift, planarLabel_increasingShift]
  let n := v.1 + v.2 + 2
  let q : Fin n := ⟨v.2, by dsimp [n]; omega⟩
  have e := h.2.2 n (by dsimp [n]; omega) q
  change planarLabel (x 0) (n - (v.2 + 1), v.2 + 1) =
    planarLabel (y 0) (n - v.2, v.2) at e
  rw [show n - (v.2 + 1) = v.1 + 1 by dsimp [n]; omega,
    show n - v.2 = v.1 + 2 by dsimp [n]; omega] at e
  simpa only [Prod.mk_add_mk, add_zero] using e

theorem singleTesterRelation_of_increasing {I : SlideAlphabets 1} {b : ℕ → ℕ}
    (hI : orderedSlideAlphabets I b) {x y : TesterSpace 1}
    (hx : x ∈ slideBox I) (hy : y ∈ slideBox I)
    (h : IncreasingRelation (x 0) (y 0)) : TesterRel 1 x y := by
  obtain ⟨a, b, h⟩ := h
  let ea : Quadrant 2 := Fin.cons a.1 (fun _ => a.2)
  let eb : Quadrant 2 := Fin.cons b.1 (fun _ => b.2)
  have gr (t : ℕ × ℕ) : slideGrade (Fin.cons t.1 (fun _ : Fin 1 => t.2)) = t.1 + t.2 := by
    simp [slideGrade, Fin.sum_univ_succ]
  have origins : planarLabel (x 0) a = planarLabel (y 0) b := by simpa only [zero_add] using h 0
  have ma : planarLabel (x 0) a ∈ I (a.1 + a.2) 0 := by
    rw [← shellWord_eq_at (x := x 0) a.1 a.2]
    exact hx _ _ _
  have mb : planarLabel (y 0) b ∈ I (b.1 + b.2) 0 := by
    rw [← shellWord_eq_at (x := y 0) b.1 b.2]
    exact hy _ _ _
  refine ⟨ea, eb, ?_, ?_⟩
  · rw [gr, gr]
    rcases lt_trichotomy (a.1 + a.2) (b.1 + b.2) with hl | he | hl
    · exact (lt_irrefl _ (origins ▸ hI.2 _ _ 0 0 (Or.inl hl) _ ma _ mb)).elim
    · exact he
    · exact (lt_irrefl _ (origins.symm ▸ hI.2 _ _ 0 0 (Or.inl hl) _ mb _ ma)).elim
  · funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have ha : slideCoordinate (0 : Fin 1) ea = a := by simp [slideCoordinate, ea, gr]
    have hb : slideCoordinate (0 : Fin 1) eb = b := by simp [slideCoordinate, eb, gr]
    change increasingShift (slideCoordinate (0 : Fin 1) ea) (x 0) =
      increasingShift (slideCoordinate (0 : Fin 1) eb) (y 0)
    rw [ha, hb]
    apply planarLabel_injective
    funext v
    simpa only [planarLabel_increasingShift] using h v

theorem increasing_not_borelReducible_E1Power :
    ¬ BorelReducible IncreasingRelation (PowerRel (ι := ℕ) E1) := by
  classical
  rintro ⟨f, hf, hRed⟩
  obtain ⟨M, cut, hM, cutSpec, cutContinuous, bitContinuous⟩ :=
    read_E1Power_cuts f hf (fun x y => (hRed x y).mp)
  obtain ⟨b, K, hb, hr, _⟩ := exists_nonnegativeSlideChoices 1 1
  obtain ⟨I, hI, subM, _⟩ := selectSlideAlphabets (k := 1) hM b (fun _ _ _ => True)
    (fun _ s => ⟨s.pool, Set.Subset.rfl, s.infinite_pool, True.intro⟩)
  let head := assembleWords hI (chosenHeadWords hI hr)
  have headMem : head ∈ slideBox I := assembleWords_mem _ _
  obtain ⟨x, y, hPair⟩ := exists_corridorPair hI hb headMem 1 0 false
  have notRel : ¬ IncreasingRelation (x 0) (y 0) := fun he =>
    corridorPair_not_testerRel hPair (singleTesterRelation_of_increasing hI hPair.1 hPair.2.1 he)
  have cone (w : slideBox I) : w.val 0 ∈ RamseyCone M := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨v, rfl⟩ := siteIndex_surjective n
    apply subM (v.1 + v.2) 0
    change planarLabel (w.val 0) (v.1,v.2) ∈ I (v.1 + v.2) 0
    rw [← shellWord_eq_at (x := w.val 0) v.1 v.2]
    exact w.property _ _ _
  let toCone (w : slideBox I) : RamseyCone M := ⟨w.val 0, cone w⟩
  have coneContinuous : Continuous toCone :=
    ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).subtype_mk _
  letI : CompactSpace (slideBox I) := isCompact_iff_compactSpace.mp (isCompact_slideBox hI)
  have bound (a : ℕ × ℕ) (i : ℕ) : ∃ B, ∀ w ∈ slideBox I, cut a i (w 0) ≤ B := by
    have hc := (cutContinuous a i).comp coneContinuous
    obtain ⟨B, hB⟩ := (isCompact_range hc).bddAbove
    exact ⟨B, fun w hw => hB ⟨⟨w, hw⟩, rfl⟩⟩
  apply notRel ((hRed _ _).mpr ?_)
  intro i
  obtain ⟨B₁, h₁⟩ := bound (1, 1) i
  obtain ⟨B₂, h₂⟩ := bound (2, 0) i
  refine ⟨max B₁ B₂, fun j hj => funext fun k => ?_⟩
  let bit (w : TesterSpace 1) := f (w 0) i j k
  have bitCont : ContinuousOn bit (slideBox I) := continuousOn_iff_continuous_restrict.mpr
    ((bitContinuous i j k).comp coneContinuous)
  obtain ⟨l, hl⟩ := slideBox_uniform_prefix hI bitCont
  let out (w : TesterSpace 1) (_ : Quadrant 1) : ℕ := if bit w then 1 else 0
  let shifts : Fin 1 → Quadrant 1 := 0
  have stab : SlideStabilization out (fun _ _ => false) b (fun _ => 0) I head 1 shifts shifts := by
    refine ⟨hI, headMem, le_rfl, fun _ _ => continuousOn_const, ?_, fun _ _ => by simp [shifts], ?_⟩
    · intro hfinite
      letI : Finite ℕ := hfinite
      exact (not_finite ℕ).elim
    · intro c u w _ he
      have hc : c = 0 := Subsingleton.elim _ _
      subst c
      have shift := singleSlide_crops he.2.2.1
      have e₁ := cutSpec (1,1) i (u 0) j ((h₁ u he.1).trans ((le_max_left _ _).trans hj))
      have e₂ := cutSpec (2,0) i (w 0) j ((h₂ w he.2.1).trans ((le_max_right _ _).trans hj))
      have e := e₁.trans ((congrArg (fun z => f z i j) shift).trans e₂.symm)
      funext q
      change (if f (u 0) i j k then 1 else 0) = (if f (w 0) i j k then 1 else 0)
      rw [congrFun e k]
  let c : IntSite 1 := fun _ => 1
  have hK := (hb.2.2.1 1 le_rfl)
  have cz : slideMatInt (slideMatrix shifts shifts) c = 0 := by
    funext m
    simp [slideMatInt, slideMatrix]
  have fit : coefficientWithin (slideMatrix shifts shifts) 1 (K 1) c := by
    simp [coefficientWithin, coefficientNorm, c, cz, hK.1, hK.2]
  obtain ⟨u, w, hu, hw, agree, transport⟩ := corridorTransport_of_stabilization stab hb c fit
    0 (by decide) false x y hPair (max 1 l) (le_max_left _ _)
  let v : IntSite 1 := fun _ => 2 * K 1
  have he := transport v (fun m t => by simp [siteShiftBy, cz, v])
  have mid := hl u w hu hw (agreeBefore_of_le agree (le_max_right _ _))
  change bit x = bit y
  have e₁ : (if bit x then (1 : ℕ) else 0) = (if bit u then 1 else 0) := he.1
  have e₂ : (if bit y then (1 : ℕ) else 0) = (if bit w then 1 else 0) := he.2
  rw [mid] at e₁
  have equal := e₁.trans e₂.symm
  cases b₁ : bit x <;> cases b₂ : bit y <;> simp_all

end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.BenchPower

-- BEGIN RETAINED MODULE ComparisonProof.BenchJumpQuotient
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
-- END RETAINED MODULE ComparisonProof.BenchJumpQuotient

-- BEGIN RETAINED MODULE ComparisonProof.BenchPlanarBasics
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
-- END RETAINED MODULE ComparisonProof.BenchPlanarBasics

-- BEGIN RETAINED MODULE ComparisonProof.BenchPlanarCode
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





end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.BenchPlanarCode

-- BEGIN RETAINED MODULE ComparisonProof.BenchRankOne
section



set_option autoImplicit false

open Set Function

namespace HypersmoothCounterexamples.Comparisons

private abbrev ResidualPred (d : ℕ) (x : Quadrant d → Bool) : Prop :=
  HasFreeTranslates x ∧ HasResidualDisagreements x

private theorem measurableSet_cofinalLevel {d : ℕ} (c v : Fin d → ℤ) :
    MeasurableSet {x : Quadrant d → Bool | HasCofinalLevelDisagreements x c v} := by
  classical
  simp only [HasCofinalLevelDisagreements, IsCofinal, setOf_exists, setOf_forall]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u => ?_
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  let p : Quadrant d := fun i => u i + (v i).toNat
  let q : Quadrant d := fun i => u i + (-v i).toNat
  change MeasurableSet ({x : Quadrant d → Bool | x p = x q}ᶜ)
  exact (measurableSet_eq_fun (measurable_pi_apply p) (measurable_pi_apply q)).compl

private theorem measurableSet_residualPred (d : ℕ) :
    MeasurableSet (setOf (ResidualPred d)) := by
  classical
  apply MeasurableSet.inter
  · change MeasurableSet {x : Quadrant d → Bool | HasFreeTranslates x}
    simp only [HasFreeTranslates, Injective, setOf_forall]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, imp_false]
      exact (measurableSet_eq_fun (forward_measurable (A := Bool) a) (forward_measurable b)).compl
  · change MeasurableSet {x : Quadrant d → Bool | HasResidualDisagreements x}
    simp only [HasResidualDisagreements, setOf_forall]
    exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_cofinalLevel c v

private theorem rankOneNormalValue_add {d : ℕ} (c v w : Fin d → ℤ) :
    NormalValue c (v + w) = NormalValue c v + NormalValue c w := by
  simp only [NormalValue, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem residualPred_forward {d : ℕ} (a : Quadrant d) (x : Quadrant d → Bool)
    (hx : ResidualPred d x) : ResidualPred d (forward a x) := by
  refine ⟨?_, ?_⟩
  · intro b c h
    change forward b (forward a x) = forward c (forward a x) at h
    rw [forward_add_eq, forward_add_eq] at h
    exact add_right_cancel (hx.1 h)
  · intro c hc v hv hv'
    obtain ⟨m, hm⟩ := hx.2 c hc v hv hv'
    refine ⟨m - NormalValue c (integralSite a), fun n => ?_⟩
    obtain ⟨u, hu, hlev, hdis⟩ := hm (n + Finset.univ.sup a)
    have hau : a ≤ u := fun i =>
      (Finset.le_sup (f := a) (Finset.mem_univ i)).trans ((Nat.le_add_left _ _).trans (hu i))
    let b : Quadrant d := u - a
    have heq : b + a = u := by
      funext i
      exact Nat.sub_add_cancel (hau i)
    refine ⟨b, fun i => ?_, ?_, ?_⟩
    · have hi := Finset.le_sup (f := a) (Finset.mem_univ i)
      have hui := hu i
      change n ≤ u i - a i
      omega
    · have hn : NormalValue c (integralSite b) + NormalValue c (integralSite a) = m := by
        rw [← rankOneNormalValue_add, ← integralSite_add, heq]
        exact hlev
      exact eq_sub_of_add_eq hn
    · intro h
      apply hdis
      change x ((fun i => b i + (v i).toNat) + a) =
        x ((fun i => b i + (-v i).toNat) + a) at h
      have hpos : (fun i => b i + (v i).toNat) + a = fun i => u i + (v i).toNat := by
        funext i
        have hh := congrFun heq i
        change b i + (v i).toNat + a i = u i + (v i).toNat
        change b i + a i = u i at hh
        omega
      have hneg : (fun i => b i + (-v i).toNat) + a = fun i => u i + (-v i).toNat := by
        funext i
        have hh := congrFun heq i
        change b i + (-v i).toNat + a i = u i + (-v i).toNat
        change b i + a i = u i at hh
        omega
      simpa only [hpos, hneg] using h

private def plane : Quadrant 2 →+ Quadrant 3 where
  toFun u := ![u 0, u 0, u 1]
  map_zero' := by funext i; fin_cases i <;> rfl
  map_add' u v := by funext i; fin_cases i <;> rfl

private def planeInt (v : Fin 2 → ℤ) : Fin 3 → ℤ := ![v 0, v 0, v 1]

private theorem plane_injective : Injective plane := by
  intro a b hab
  funext i
  fin_cases i
  · exact congrFun hab 0
  · exact congrFun hab 2

private def projection : Quadrant 3 →+ ℤ where
  toFun a := (a 0 : ℤ) - (a 1 : ℤ)
  map_zero' := rfl
  map_add' a b := by
    change ((a 0 + b 0 : ℕ) : ℤ) - ((a 1 + b 1 : ℕ) : ℤ) =
      (a 0 - (a 1 : ℤ)) + (b 0 - (b 1 : ℤ))
    push_cast
    ring

private def projectionSection (m : ℤ) : Quadrant 3 := ![m.toNat, (-m).toNat, 0]

private theorem sectionRightInverse : RightInverse projectionSection projection := by
  intro m
  change ((m.toNat : ℕ) : ℤ) - (((-m).toNat : ℕ) : ℤ) = m
  omega

private theorem projection_align (a b : Quadrant 3) (h : projection a = projection b) :
    ∃ u v : Quadrant 2, a + plane u = b + plane v := by
  refine ⟨![b 0, b 2], ![a 0, a 2], funext (fun i => ?_)⟩
  change (a 0 : ℤ) - (a 1 : ℤ) = (b 0 : ℤ) - (b 1 : ℤ) at h
  fin_cases i
  · exact Nat.add_comm _ _
  · change a 1 + b 0 = b 1 + a 0
    omega
  · exact Nat.add_comm _ _

private theorem plane_cofinal (a : Quadrant 3) : ∃ u : Quadrant 2, a ≤ plane u := by
  refine ⟨![max (a 0) (a 1), a 2], fun i => ?_⟩
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _
  · exact le_rfl

private def normal : Fin 3 → ℤ := ![1, -1, 0]

private theorem normal_eval (v : Fin 3 → ℤ) : NormalValue normal v = v 0 - v 1 := by
  simp [NormalValue, normal, Fin.sum_univ_three, sub_eq_add_neg]

private theorem observation_detects (x : ResidualArray 3) {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    ∃ o : Quadrant 3, ¬ IsEventualPeriod (fun u : Quadrant 2 => x.val (o + plane u)) v := by
  have hNormal : TwoSidedNormal normal := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  have hv' : planeInt v ≠ 0 := by
    intro h
    apply hv
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 2
  have hPlane : NormalValue normal (planeInt v) = 0 := by
    rw [normal_eval]
    change v 0 - v 0 = 0
    exact sub_self _
  obtain ⟨m, hm⟩ := x.property.2 normal hNormal (planeInt v) hv' hPlane
  obtain ⟨a, _, ha, _⟩ := hm 0
  let neg : Quadrant 3 := fun i => (-(planeInt v i)).toNat
  let pos : Quadrant 3 := fun i => (planeInt v i).toNat
  refine ⟨a, bench_not_period_of_cofinal_disagrees ?_⟩
  intro n
  let M := Finset.univ.sup a
  obtain ⟨b, hb, hlev, hdis⟩ := hm (n + M)
  have hM (i : Fin 3) : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_univ i)
  let u : Quadrant 2 := ![b 0 - a 0, b 2 - a 2]
  have hb₀ := hb 0
  have hb₁ := hb 1
  have hb₂ := hb 2
  have ha₀ := hM 0
  have ha₁ := hM 1
  have ha₂ := hM 2
  have hline : (b 0 : ℤ) - (b 1 : ℤ) = (a 0 : ℤ) - (a 1 : ℤ) := by
    rw [normal_eval] at ha hlev
    exact hlev.trans ha.symm
  have heq : a + plane u = b := by
    funext i
    fin_cases i
    · change a 0 + (b 0 - a 0) = b 0
      omega
    · change a 1 + (b 0 - a 0) = b 1
      omega
    · change a 2 + (b 2 - a 2) = b 2
      omega
  refine ⟨u, fun i => ?_, ?_⟩
  · fin_cases i
    · change n ≤ b 0 - a 0
      omega
    · change n ≤ b 2 - a 2
      omega
  · change x.val (a + plane (u + (fun i => (v i).toNat))) ≠
      x.val (a + plane (u + (fun i => (-v i).toNat)))
    have hpos : plane (fun i => (v i).toNat) = pos := by funext i; fin_cases i <;> rfl
    have hneg : plane (fun i => (-v i).toNat) = neg := by funext i; fin_cases i <;> rfl
    rw [map_add, map_add, ← add_assoc, ← add_assoc, heq, hpos, hneg]
    exact hdis

theorem bench_residualThree_to_rankOneJump (hplanar : PlanarObservationCriterion) :
    BorelReducible (ResidualRel 3) (BernoulliJump (G := ℤ) E1) := by
  let P := ResidualPred 3
  letI : StandardBorelSpace (ResidualArray 3) := (measurableSet_residualPred 3).standardBorel
  letI := bench_subtypeShiftAction P residualPred_forward plane
  obtain ⟨o, ho⟩ := exists_surjective_nat (Quadrant 3)
  let obs (i : ℕ) (x : ResidualArray 3) (u : Quadrant 2) : Bool := x.val (o i + plane u)
  have hobsM (i : ℕ) : Measurable (obs i) :=
    measurable_pi_lambda _ (fun _ => (measurable_pi_apply _).comp measurable_subtype_coe)
  have hobsEq (i : ℕ) (a : Quadrant 2) (x : ResidualArray 3) :
      obs i (a +ᵥ x) = forward a (obs i x) := by
    funext u
    change x.val ((o i + plane u) + plane a) = x.val (o i + plane (u + a))
    rw [map_add, add_assoc]
  have hobsPer (x : ResidualArray 3) (v : Fin 2 → ℤ)
      (h : ∀ i, IsEventualPeriod (obs i x) v) : v = 0 := by
    by_contra hv
    obtain ⟨a, ha⟩ := observation_detects x hv
    obtain ⟨i, rfl⟩ := ho a
    exact ha (h i)
  have hHyp := hplanar (ResidualArray 3)
    (bench_subtypeShift_measurable P residualPred_forward plane)
    (bench_subtypeShift_free P residualPred_forward plane plane_injective (fun x => x.property.1))
    obs hobsM hobsEq hobsPer
  have hE1 := bench_hypersmooth_iff_borelReducible_E1.mp hHyp
  letI := bench_subtypeShiftAction P residualPred_forward (AddMonoidHom.id (Quadrant 3))
  have hE1' : BorelReducible (SubactionFuture plane (X := ResidualArray 3)) E1 := hE1
  have hUpper := (bench_quotient_jump_bounds
    (bench_subtypeShift_measurable P residualPred_forward (AddMonoidHom.id (Quadrant 3)))
    plane projection projectionSection sectionRightInverse projection_align plane_cofinal hE1').1
  obtain ⟨f, hf, hr⟩ := hUpper
  refine ⟨f, hf, fun x y => ?_⟩
  exact (bench_subtypeShift_actionRel P residualPred_forward x y).symm.trans (hr x y)





end HypersmoothCounterexamples.Comparisons

end
-- END RETAINED MODULE ComparisonProof.BenchRankOne

-- BEGIN RETAINED MODULE ComparisonProof.LatticeBasics
section




set_option autoImplicit false

open scoped BigOperators

namespace HypersmoothCounterexamples.Comparisons



























theorem normalValue_add {d : ℕ} (L a b : Fin d → ℤ) :
    NormalValue L (a + b) = NormalValue L a + NormalValue L b := by
  simp [NormalValue, mul_add, Finset.sum_add_distrib]







end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.LatticeBasics

-- BEGIN RETAINED MODULE ComparisonProof.PeriodsMarks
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
-- END RETAINED MODULE ComparisonProof.PeriodsMarks

-- BEGIN RETAINED MODULE ComparisonProof.CountableSelection
section


set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons



theorem least_index_eq_of_iff {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∃ n, P n) (hQ : ∃ n, Q n) (h : ∀ n, P n ↔ Q n) :
    Nat.find hP = Nat.find hQ :=
  le_antisymm (Nat.find_min' hP ((h _).mpr (Nat.find_spec hQ)))
    (Nat.find_min' hQ ((h _).mp (Nat.find_spec hP)))



end HypersmoothCounterexamples.Comparisons


end
-- END RETAINED MODULE ComparisonProof.CountableSelection

-- BEGIN RETAINED MODULE ComparisonProof.PartitionGluing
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
-- END RETAINED MODULE ComparisonProof.PartitionGluing

-- BEGIN RETAINED MODULE ComparisonProof.ResidualDefects
section




set_option autoImplicit false

namespace HypersmoothCounterexamples.Comparisons

theorem free_of_commonFuture_iff {d : ℕ} {A : Type*} {x y : Quadrant d → A}
    (h : CommonFuture x y) : HasFreeTranslates x ↔ HasFreeTranslates y := by
  rw [← periodGroup_eq_bot_iff, ← periodGroup_eq_bot_iff, periodGroup_eq_of_commonFuture h]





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
-- END RETAINED MODULE ComparisonProof.ResidualDefects

-- BEGIN RETAINED MODULE ComparisonProof.ResidualSplit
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
-- END RETAINED MODULE ComparisonProof.ResidualSplit

set_option autoImplicit false
open HypersmoothCounterexamples HypersmoothCounterexamples.Comparisons

/-- Padding by two inactive coordinates does not change the common future. -/
private theorem benchmarkPadding (d : ℕ) :
    BorelReducible (ShiftRel d Cantor) (ShiftRel (d+2) Cantor) := by
  let restrictToOriginal (u : Quadrant (d+2)) : Quadrant d := fun i => u (Fin.castAdd 2 i)
  let extend (u : Quadrant d) : Quadrant (d+2) := Fin.addCases u (fun _ => 0)
  have hExtend (u : Quadrant d) : restrictToOriginal (extend u) = u := by
    ext i
    simp [restrictToOriginal, extend]
  have hAdd (u v : Quadrant (d+2)) :
      restrictToOriginal (u+v) = restrictToOriginal u+restrictToOriginal v := rfl
  let f (x : Quadrant d → Cantor) := x ∘ restrictToOriginal
  refine ⟨f, measurable_pi_lambda _ (fun u => measurable_pi_apply (restrictToOriginal u)), fun x y => ?_⟩
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨extend a,extend b,funext (fun u => ?_)⟩
    change x (restrictToOriginal (u+extend a)) = y (restrictToOriginal (u+extend b))
    rw [hAdd,hAdd,hExtend,hExtend]
    exact congrFun h (restrictToOriginal u)
  · rintro ⟨a,b,h⟩
    refine ⟨restrictToOriginal a,restrictToOriginal b,funext (fun u => ?_)⟩
    have he := congrFun h (extend u)
    change x (restrictToOriginal (extend u+a)) = y (restrictToOriginal (extend u+b)) at he
    rw [hAdd,hAdd,hExtend] at he
    exact he

private theorem benchmarkE3Obstruction (d : ℕ) : ¬ BorelReducible E3 (ShiftRel d Cantor) := by
  let X := Quadrant (d+2) → Cantor
  letI : AddAction (Quadrant (d+2)) X :=
    { vadd := forward
      zero_vadd := quadrantForward_zero
      add_vadd a b x := (forward_add_eq a b x).symm }
  have h : ¬ BorelReducible E3 (ShiftRel (d+2) Cantor) :=
    (commonFutureBenchmarkBounds (d+2) (by omega) X
      (fun a => forward_measurable (A := Cantor) a)).2.2.2
  exact fun e => h (e.trans (benchmarkPadding d))

private theorem comparisonAxisBenchmark (R : BenchmarkedShift) :
    BorelStrict E1 R.rel ∧ BorelIncomparable R.rel E3 ∧
      BorelIncomparable R.rel (PowerRel (ι := ℕ) E1) := by
  have power : ¬ BorelReducible R.rel (PowerRel (ι := ℕ) E1) := fun h =>
    increasing_not_borelReducible_E1Power ((increasing_to_benchmarked R).trans h)
  have hE1Power : BorelReducible E1 (PowerRel (ι := ℕ) E1) :=
    ⟨fun x (_ : ℕ) => x, measurable_pi_lambda _ (fun _ => measurable_id),
      fun _ _ => ⟨fun h _ => h, fun h => h 0⟩⟩
  have E3above : ¬ BorelReducible R.rel E3 := fun h => power (h.trans E3_to_E1Power)
  obtain ⟨d, hR⟩ := benchmarked_to_cantor R
  have E3below : ¬ BorelReducible E3 R.rel := fun h => benchmarkE3Obstruction d (h.trans hR)
  exact ⟨⟨E1_to_increasing.trans (increasing_to_benchmarked R),
      fun h => power (h.trans hE1Power)⟩, ⟨E3above, E3below⟩,
    ⟨power, fun h => E3below (E3_to_E1Power.trans h)⟩⟩

private theorem benchmarkPlanarToRankOne :
    BorelReducible (ShiftRel 2 Cantor) (BernoulliJump (G := ℤ) E1) := by
  let X := Quadrant 2 → Cantor
  letI : AddAction (Quadrant 2) X :=
    { vadd := forward
      zero_vadd := quadrantForward_zero
      add_vadd a b x := (forward_add_eq a b x).symm }
  have h : BorelReducible (ShiftRel 2 Cantor) (BernoulliJump (G := Fin 1 → ℤ) E1) :=
    (commonFutureBenchmarkBounds 2 (by decide) X
      (fun a => forward_measurable (A := Cantor) a)).1.1
  refine h.trans ⟨fun x i => x (fun _ => i),
    measurable_pi_lambda _ (fun _ => measurable_pi_apply _), ?_⟩
  intro x y
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c 0, fun i => ?_⟩
    have hconstant : (fun _ : Fin 1 => i + c 0) = (fun _ => i) + c := by
      funext j
      rw [Subsingleton.elim j (0 : Fin 1)]
      rfl
    change E1 (x (fun _ : Fin 1 => i + c 0)) (y (fun _ : Fin 1 => i))
    rw [hconstant]
    exact hc (fun _ => i)
  · rintro ⟨c, hc⟩
    refine ⟨fun _ => c, fun i => ?_⟩
    have heq (a : Fin 1 → ℤ) : (fun _ : Fin 1 => a 0) = a := by
      funext j
      rw [Subsingleton.elim j (0 : Fin 1)]
    have h := hc (i 0)
    change E1 (x (fun _ : Fin 1 => i 0 + c)) (y (fun _ : Fin 1 => i 0)) at h
    change E1 (x (i + (fun _ : Fin 1 => c))) (y i)
    exact (heq (i + (fun _ : Fin 1 => c))) ▸ ((heq i) ▸ h)

private theorem benchmarkBinaryThreeRankOne (hplanar : PlanarObservationCriterion) :
    BorelStrict (ShiftRel 3 Bool) (BernoulliJump (G := ℤ) E1) := by
  refine ⟨(residualDisjointSum_proof 2 le_rfl).1.trans
    ((borelReducible_sum_map benchmarkPlanarToRankOne
      (bench_residualThree_to_rankOneJump hplanar)).trans bench_sumRankOneJump_to_jump), ?_⟩
  intro h
  exact benchmarkE3Obstruction 3
    (((bench_E3_borelReducible_bernoulliJump ℤ).trans h).trans
      ((shiftRel_bool_to_nat 3).trans (shiftRel_nat_to_cantor 3)))


theorem solution :
    (∀ R : BenchmarkedShift,
      BorelStrict E1 R.rel ∧ BorelIncomparable R.rel E3 ∧
        BorelIncomparable R.rel (PowerRel (ι := ℕ) E1)) ∧
    (∀ (d : ℕ) (_ : 2 ≤ d) (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
        [AddAction (Quadrant d) X],
      (∀ a : Quadrant d, Measurable (fun x : X => a +ᵥ x)) →
      BorelStrict (ActionRel (d := d) (X := X)) (BernoulliJump (G := Fin (d - 1) → ℤ) E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) (FriedmanStanleyJump E1) ∧
      BorelStrict (ActionRel (d := d) (X := X)) BoundedDifference) ∧
    BorelStrict (ShiftRel 3 Bool) (BernoulliJump (G := ℤ) E1) := by
  have hplanar : PlanarObservationCriterion := hypersmooth_of_planar_observations
  refine ⟨comparisonAxisBenchmark, ?_, benchmarkBinaryThreeRankOne hplanar⟩
  intro d hd X _ _ _ hT
  obtain ⟨bj, fs, bd, _⟩ := commonFutureBenchmarkBounds d hd X hT
  exact ⟨bj, fs, bd⟩

#print axioms solution

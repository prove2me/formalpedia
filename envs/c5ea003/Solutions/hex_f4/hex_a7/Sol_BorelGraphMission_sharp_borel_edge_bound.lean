-- Prove2me | solution 1 for BorelGraphMission.sharp_borel_edge_bound
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-07T09:56:51.123823+00:00
-- url     : https://prove2.me/submissions/5fc11a85-a067-44be-801a-1587ae3d2dff

import Definitions.hex_96.hex_5b.Def_BorelGraphMissionBernoulli
import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Range
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Order.Disjointed
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.CantorScheme

set_option autoImplicit false

/- From BorelGraphMission.EdgeIterates. -/

section
/-! Algebra of the nonnegative multi-iterates used in the forward-free part. -/

namespace BorelGraphMission

open Function

universe u

variable {X : Type u} {n : ℕ}

def naturalBasisVector (i : Fin n) : Fin n → ℕ :=
  fun j => if j = i then 1 else 0

private abbrev iterateList (f : Fin n → X → X) (a : Fin n → ℕ) (s : List (Fin n)) :
    X → X :=
  s.foldr (fun i tail => (f i)^[a i] ∘ tail) id

private theorem commute_iterateList (f : Fin n → X → X) (a : Fin n → ℕ)
    (s : List (Fin n)) (g : X → X) (h : ∀ i, Function.Commute g (f i)) :
    Function.Commute g (iterateList f a s) := by
  induction s with
  | nil => intro x; rfl
  | cons i s ih => exact ((h i).iterate_right (a i)).comp_right ih

private theorem iterateList_add (f : Fin n → X → X)
    (h : ∀ i j, Function.Commute (f i) (f j)) (a b : Fin n → ℕ) (s : List (Fin n)) :
    iterateList f (a + b) s = iterateList f a s ∘ iterateList f b s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    funext x
    change (f i)^[a i + b i] (iterateList f (a + b) s x) =
      (f i)^[a i] (iterateList f a s ((f i)^[b i] (iterateList f b s x)))
    rw [Function.iterate_add_apply, ih]
    exact congrArg ((f i)^[a i]) (((commute_iterateList f a s (f i) (h i)).iterate_left (b i))
      (iterateList f b s x))

theorem iterateTuple_add (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (a b : Fin n → ℕ) :
    iterateTuple f (a + b) = iterateTuple f a ∘ iterateTuple f b :=
  iterateList_add f h a b _

private theorem iterateList_eq_id (f : Fin n → X → X) (a : Fin n → ℕ)
    (s : List (Fin n)) (h : ∀ i ∈ s, a i = 0) : iterateList f a s = id := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    change (f i)^[a i] ∘ iterateList f a s = id
    rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]
    rfl

theorem iterateTuple_zero (f : Fin n → X → X) :
    iterateTuple f 0 = id :=
  iterateList_eq_id f 0 _ fun _ _ => rfl

theorem iterateTuple_injective (f : Fin n → X → X) (hf : ∀ i, Injective (f i))
    (a : Fin n → ℕ) : Injective (iterateTuple f a) := by
  unfold iterateTuple
  induction List.finRange n with
  | nil => exact injective_id
  | cons i is ih => exact ((hf i).iterate (a i)).comp ih

theorem iterateTuple_commute (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (a b : Fin n → ℕ) : Function.Commute (iterateTuple f a) (iterateTuple f b) := by
  intro x
  change (iterateTuple f a ∘ iterateTuple f b) x = (iterateTuple f b ∘ iterateTuple f a) x
  rw [← iterateTuple_add f h, ← iterateTuple_add f h, add_comm]

theorem iterateTuple_diagonal (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (t : ℕ) : (iterateTuple f (fun _ => 1))^[t] = iterateTuple f (fun _ => t) := by
  induction t with
  | zero => exact (iterateTuple_zero f).symm
  | succ t ih =>
    rw [Function.iterate_succ', ih, ← iterateTuple_add f h]
    congr 1
    ext i
    change 1 + t = t + 1
    exact Nat.add_comm 1 t

theorem iterateTuple_semiconj {Y : Type*} {p : X → Y} {g : Fin n → Y → Y}
    {f : Fin n → X → X} (h : ∀ i, Function.Semiconj p (f i) (g i)) (a : Fin n → ℕ) :
    Function.Semiconj p (iterateTuple f a) (iterateTuple g a) := by
  unfold iterateTuple
  induction List.finRange n with
  | nil => intro x; rfl
  | cons i is ih =>
    intro x
    exact ((h i).iterate_right (a i) (_ : X)).trans (congrArg ((g i)^[a i]) (ih x))

private theorem iterateList_basis (f : Fin n → X → X) (i : Fin n) (s : List (Fin n))
    (hs : i ∈ s) (hnd : s.Nodup) :
    iterateList f (naturalBasisVector i) s = f i := by
  induction s with
  | nil => simp at hs
  | cons j s ih =>
    have htail := List.nodup_cons.mp hnd
    change (f j)^[(naturalBasisVector i) j] ∘ iterateList f (naturalBasisVector i) s = f i
    by_cases hj : j = i
    · subst j
      have hzero (a : Fin n) (ha : a ∈ s) : naturalBasisVector i a = 0 := by
        have hne : a ≠ i := fun he => htail.1 (he ▸ ha)
        simp [naturalBasisVector, hne]
      rw [iterateList_eq_id f (naturalBasisVector i) s hzero]
      simp [naturalBasisVector]
    · rw [ih (by simpa [Ne.symm hj] using hs) htail.2]
      simp [naturalBasisVector, hj]

theorem iterateTuple_basis (f : Fin n → X → X) (i : Fin n) :
    iterateTuple f (naturalBasisVector i) = f i :=
  iterateList_basis f i _ (List.mem_finRange i) (List.nodup_finRange _)

theorem naturalBasisVector_injective :
    Injective (@naturalBasisVector n) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  simp [naturalBasisVector, hij] at hi

theorem naturalBasisVector_ne_zero (i : Fin n) : naturalBasisVector i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [naturalBasisVector] at hi

theorem add_naturalBasisVector_ne_zero (i j : Fin n) :
    naturalBasisVector i + naturalBasisVector j ≠ 0 := by
  intro h
  have hi := congrFun h i
  change naturalBasisVector i i + naturalBasisVector j i = 0 at hi
  simp [naturalBasisVector] at hi

variable (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))

include h in
theorem forwardFree_map {x : X} (hx : x ∈ forwardFree f) (i : Fin n) :
    f i x ∈ forwardFree f := by
  intro a b hab
  apply add_right_cancel (b := naturalBasisVector i)
  apply hx
  change iterateTuple f (a + naturalBasisVector i) x =
    iterateTuple f (b + naturalBasisVector i) x
  rw [iterateTuple_add f h, iterateTuple_add f h, Function.comp_apply, Function.comp_apply,
    iterateTuple_basis]
  exact hab

include h in
theorem forwardFree_of_map {x : X} (i : Fin n) (hx : f i x ∈ forwardFree f) :
    x ∈ forwardFree f := by
  intro a b hab
  apply hx
  have hcomm (c : Fin n → ℕ) : f i (iterateTuple f c x) = iterateTuple f c (f i x) :=
    commute_iterateList f c _ (f i) (h i) x
  change iterateTuple f a (f i x) = iterateTuple f b (f i x)
  exact (hcomm a).symm.trans ((congrArg (f i) hab).trans (hcomm b))

theorem forwardFree_successors_injective {x : X} (hx : x ∈ forwardFree f) :
    Injective (fun i : Fin n => f i x) := by
  intro i j hij
  apply naturalBasisVector_injective
  apply hx
  simpa [iterateTuple_basis] using hij

theorem forwardFree_not_fixed {x : X} (hx : x ∈ forwardFree f) (i : Fin n) :
    f i x ≠ x := by
  intro hi
  apply naturalBasisVector_ne_zero i
  apply hx
  simpa [iterateTuple_basis, iterateTuple_zero] using hi

include h in
theorem forwardFree_not_twoCycle {x : X} (hx : x ∈ forwardFree f) (i j : Fin n) :
    f j (f i x) ≠ x := by
  intro hi
  apply add_naturalBasisVector_ne_zero j i
  apply hx
  simpa [iterateTuple_add f h, iterateTuple_basis, iterateTuple_zero] using hi

end BorelGraphMission
end

/- From BorelGraphMission.EdgeStages. -/

section
/-! The measurable direct limit of repeated applications of an injective map. -/

namespace BorelGraphMission

open Function Set

universe u

variable {Y : Type u} [MeasurableSpace Y]

def StageRepresentatives (d : Y → Y) : Set (Y × ℕ) :=
  {p | p.2 = 0 ∨ p.1 ∉ Set.range d}

theorem stageRepresentatives_measurable {d : Y → Y} (hd : MeasurableEmbedding d) :
    MeasurableSet (StageRepresentatives d) :=
  (measurable_snd (measurableSet_singleton 0)).union
    (measurable_fst hd.measurableSet_range.compl)

private noncomputable def backward {d : Y → Y} (hd : MeasurableEmbedding d)
    (y : Set.range d) : Y := hd.equivRange.symm y

private theorem backward_measurable {d : Y → Y} (hd : MeasurableEmbedding d) :
    Measurable (backward hd) := hd.equivRange.symm.measurable

private theorem backward_left {d : Y → Y} (hd : MeasurableEmbedding d)
    (y : Y) (h : d y ∈ Set.range d) :
    backward hd ⟨d y, h⟩ = y :=
  hd.equivRange_symm_apply_mk y

private theorem backward_right {d : Y → Y} (hd : MeasurableEmbedding d)
    (y : Set.range d) :
    d (backward hd y) = y.val :=
  by
    have h := hd.equivRange.apply_symm_apply y
    rw [hd.equivRange_apply] at h
    exact congrArg Subtype.val h

/-- Remove terminal applications of `d` while lowering the stage, stopping
at the least available stage. -/
noncomputable def leastStage {d : Y → Y} (hd : MeasurableEmbedding d) :
    ℕ → Y → StageRepresentatives d
  | 0, y => ⟨(y, 0), Or.inl rfl⟩
  | m + 1, y => by
    classical
    exact if h : y ∈ Set.range d then leastStage hd m (backward hd ⟨y,h⟩)
      else ⟨(y, m + 1), Or.inr h⟩

theorem leastStage_next {d : Y → Y} (hd : MeasurableEmbedding d) (m : ℕ) (y : Y) :
    leastStage hd (m + 1) (d y) = leastStage hd m y := by
  rw [leastStage, dif_pos ⟨y, rfl⟩, backward_left]

theorem leastStage_advance {d : Y → Y} (hd : MeasurableEmbedding d) (m t : ℕ) (y : Y) :
    leastStage hd (m + t) (d^[t] y) = leastStage hd m y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.add_succ, leastStage_next, ih]

theorem leastStage_retract {d : Y → Y} (hd : MeasurableEmbedding d)
    (z : StageRepresentatives d) :
    leastStage hd z.val.2 z.val.1 = z := by
  obtain ⟨⟨y,m⟩,hz⟩ := z
  cases m with
  | zero => rfl
  | succ m =>
    have h : y ∉ Set.range d := hz.resolve_left (Nat.succ_ne_zero m)
    exact (dif_neg h).trans (Subtype.ext rfl)

private theorem leastStage_height_le {d : Y → Y} (hd : MeasurableEmbedding d)
    (m : ℕ) (y : Y) : (leastStage hd m y).val.2 ≤ m := by
  induction m generalizing y with
  | zero => exact Nat.zero_le 0
  | succ m ih =>
    unfold leastStage
    split_ifs with h
    · exact (ih (backward hd ⟨y,h⟩)).trans (Nat.le_succ _)
    · exact Nat.le_refl _

private theorem leastStage_reconstruct {d : Y → Y} (hd : MeasurableEmbedding d)
    (m : ℕ) (y : Y) :
    d^[m - (leastStage hd m y).val.2] (leastStage hd m y).val.1 = y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    unfold leastStage
    split_ifs with hy
    · have hm := leastStage_height_le hd m (backward hd ⟨y,hy⟩)
      rw [Nat.succ_sub hm, Function.iterate_succ_apply', ih, backward_right hd ⟨y,hy⟩]
    · simp

theorem leastStage_injective {d : Y → Y} (hd : MeasurableEmbedding d) (m : ℕ) :
    Injective (leastStage hd m) := by
  intro x y h
  have hx := leastStage_reconstruct hd m x
  rw [h, leastStage_reconstruct] at hx
  exact hx.symm

/-- A measurable map can be applied to a stage representative by applying it
at the current stage, provided it commutes with the bonding map. -/
theorem leastStage_commute {d : Y → Y} (hd : MeasurableEmbedding d)
    (g : Y → Y) (hg : Function.Commute d g) (m s : ℕ) (x : Y) :
    leastStage hd ((leastStage hd m x).val.2 + s) (g (leastStage hd m x).val.1) =
      leastStage hd (m + s) (g x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    by_cases hx : x ∈ Set.range d
    · have he : leastStage hd (m + 1) x =
          leastStage hd m (backward hd ⟨x,hx⟩) := dif_pos hx
      rw [he, ih]
      have hxd : d (backward hd ⟨x,hx⟩) = x := backward_right hd ⟨x,hx⟩
      have hgx : g x = d (g (backward hd ⟨x,hx⟩)) := by
        rw [hg _, hxd]
      rw [hgx, show m + 1 + s = m + s + 1 by omega, leastStage_next]
    · have he : leastStage hd (m + 1) x =
          (⟨(x,m+1), Or.inr hx⟩ : StageRepresentatives d) := dif_neg hx
      rw [he]

theorem leastStage_measurable {d : Y → Y} (hd : MeasurableEmbedding d) (m : ℕ) :
    Measurable (leastStage hd m) := by
  classical
  induction m with
  | zero => exact (measurable_id.prodMk measurable_const).subtype_mk
  | succ m ih =>
    change Measurable (fun y => if h : y ∈ Set.range d then
      leastStage hd m (backward hd ⟨y,h⟩) else
        (⟨(y,m+1), Or.inr h⟩ : StageRepresentatives d))
    have hout : Measurable (fun y : ((Set.range d)ᶜ : Set Y) =>
        (⟨(y.val,m+1), Or.inr y.property⟩ : StageRepresentatives d)) :=
      (measurable_subtype_coe.prodMk measurable_const).subtype_mk
    exact (ih.comp (backward_measurable hd)).dite hout hd.measurableSet_range

theorem leastStage_uncurry_measurable {d : Y → Y} (hd : MeasurableEmbedding d) :
    Measurable (fun p : Y × ℕ => leastStage hd p.2 p.1) := by
  apply measurable_from_prod_countable_left
  exact leastStage_measurable hd

end BorelGraphMission
end

/- From BorelGraphMission.EdgeAction. -/

section
/-! Extend commuting Borel injections by inverting the product of all generators. -/

namespace BorelGraphMission

open Function

universe u

section Fractions

variable {Y : Type u} [MeasurableSpace Y] {n : ℕ}

private abbrev diagonal (g : Fin n → Y → Y) : Y → Y := iterateTuple g (fun _ => 1)

private noncomputable def fraction (g : Fin n → Y → Y) (hd : MeasurableEmbedding (diagonal g))
    (a : Fin n → ℕ) (s : ℕ) (y : StageRepresentatives (diagonal g)) :
    StageRepresentatives (diagonal g) :=
  leastStage hd (y.val.2 + s) (iterateTuple g a y.val.1)

private theorem fraction_comp (g : Fin n → Y → Y)
    (hg : ∀ i j, Function.Commute (g i) (g j)) (hd : MeasurableEmbedding (diagonal g))
    (a b : Fin n → ℕ) (s t : ℕ) (y : StageRepresentatives (diagonal g)) :
    fraction g hd a s (fraction g hd b t y) = fraction g hd (a + b) (s + t) y := by
  unfold fraction
  rw [leastStage_commute hd (iterateTuple g a) (iterateTuple_commute g hg _ _),
    iterateTuple_add g hg, Function.comp_apply,
    show y.val.2 + t + s = y.val.2 + (s + t) by omega]

private theorem fraction_eq (g : Fin n → Y → Y)
    (hg : ∀ i j, Function.Commute (g i) (g j)) (hd : MeasurableEmbedding (diagonal g))
    (a b : Fin n → ℕ) (s t : ℕ) (h : ∀ i, (a i : ℤ) - (s : ℤ) = (b i : ℤ) - (t : ℤ))
    (y : StageRepresentatives (diagonal g)) :
    fraction g hd a s y = fraction g hd b t y := by
  have hv : (fun _ : Fin n => t) + a = (fun _ : Fin n => s) + b := by
    funext i
    have hi := h i
    change t + a i = s + b i
    omega
  have hm : y.val.2 + s + t = y.val.2 + t + s := by omega
  unfold fraction
  calc
    leastStage hd (y.val.2 + s) (iterateTuple g a y.val.1) =
        leastStage hd (y.val.2 + s + t) ((diagonal g)^[t] (iterateTuple g a y.val.1)) :=
      (leastStage_advance hd _ _ _).symm
    _ = leastStage hd (y.val.2 + t + s) ((diagonal g)^[s] (iterateTuple g b y.val.1)) := by
      rw [hm, iterateTuple_diagonal g hg, iterateTuple_diagonal g hg]
      congr 1
      change (iterateTuple g (fun _ => t) ∘ iterateTuple g a) y.val.1 =
        (iterateTuple g (fun _ => s) ∘ iterateTuple g b) y.val.1
      rw [← iterateTuple_add g hg, ← iterateTuple_add g hg, hv]
    _ = _ := leastStage_advance hd _ _ _

private theorem fraction_zero (g : Fin n → Y → Y) (hd : MeasurableEmbedding (diagonal g))
    (y : StageRepresentatives (diagonal g)) : fraction g hd 0 0 y = y := by
  rw [fraction, iterateTuple_zero, id_eq, Nat.add_zero, leastStage_retract]

private theorem fraction_fixed (g : Fin n → Y → Y)
    (hg : ∀ i j, Function.Commute (g i) (g j)) (hd : MeasurableEmbedding (diagonal g))
    (hfree : ∀ y, Injective (fun a => iterateTuple g a y))
    (a : Fin n → ℕ) (s : ℕ) (y : StageRepresentatives (diagonal g))
    (hy : fraction g hd a s y = y) : a = fun _ => s := by
  apply hfree y.val.1
  apply leastStage_injective hd (y.val.2 + s)
  change fraction g hd a s y =
    leastStage hd (y.val.2 + s) (iterateTuple g (fun _ => s) y.val.1)
  rw [← iterateTuple_diagonal g hg, leastStage_advance, leastStage_retract]
  exact hy

private theorem fraction_measurable (g : Fin n → Y → Y) (hg : ∀ i, Measurable (g i))
    (hd : MeasurableEmbedding (diagonal g)) (a : Fin n → ℕ) (s : ℕ) :
    Measurable (fraction g hd a s) :=
  (leastStage_uncurry_measurable hd).comp
    (((iterateTuple_measurable g hg a).comp measurable_subtype_coe.fst).prodMk
      ((measurable_of_countable (fun m : ℕ => m + s)).comp measurable_subtype_coe.snd))

private def denominator (z : Fin n → ℤ) : ℕ := ∑ i, (-z i).toNat

private def numerator (z : Fin n → ℤ) (i : Fin n) : ℕ :=
  (z i + (denominator z : ℤ)).toNat

private theorem numerator_sub_denominator (z : Fin n → ℤ) (i : Fin n) :
    (numerator z i : ℤ) - (denominator z : ℤ) = z i := by
  have hi : (-z i).toNat ≤ denominator z :=
    Finset.single_le_sum (f := fun j => (-z j).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hz : 0 ≤ z i + (denominator z : ℤ) := by omega
  rw [numerator, Int.toNat_of_nonneg hz]
  omega

private noncomputable def fractionAction (g : Fin n → Y → Y)
    (hm : ∀ i, Measurable (g i)) (hc : ∀ i j, Function.Commute (g i) (g j))
    (hf : ∀ y, Injective (fun a => iterateTuple g a y))
    (hd : MeasurableEmbedding (diagonal g)) :
    FreeBorelIntegerAction n (StageRepresentatives (diagonal g)) where
  act z := fraction g hd (numerator z) (denominator z)
  zero_act y := by
    calc
      fraction g hd (numerator 0) (denominator 0) y = fraction g hd 0 0 y := by
        apply fraction_eq g hc
        intro i
        simpa using numerator_sub_denominator 0 i
      _ = y := fraction_zero g hd y
  add_act a b y := by
    rw [fraction_comp g hc]
    apply fraction_eq g hc
    intro i
    have hab := numerator_sub_denominator (a + b) i
    have ha := numerator_sub_denominator a i
    have hb := numerator_sub_denominator b i
    change (numerator (a + b) i : ℤ) - (denominator (a + b) : ℤ) =
      ((numerator a i + numerator b i : ℕ) : ℤ) -
        ((denominator a + denominator b : ℕ) : ℤ)
    change (numerator (a + b) i : ℤ) - (denominator (a + b) : ℤ) = a i + b i at hab
    omega
  measurable_act a := fraction_measurable g hm hd _ _
  free a y hy := by
    have h := fraction_fixed g hc hd hf _ _ y hy
    funext i
    have hi := congrFun h i
    have hh := numerator_sub_denominator a i
    change numerator a i = denominator a at hi
    change a i = 0
    omega

end Fractions

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

/-- Kernel.tex, Lemma 6.4. The free part of commuting injections embeds
equivariantly into a free Borel action of the full integer group. -/
theorem commuting_injections_extend {n : ℕ} (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (hinj : ∀ i, Function.Injective (f i))
    (hcomm : ∀ i j, Function.Commute (f i) (f j)) :
    ∃ (Y : Type u) (mY : MeasurableSpace Y),
      letI : MeasurableSpace Y := mY
      StandardBorelSpace Y ∧
      ∃ (A : FreeBorelIntegerAction n Y) (embed : forwardFree f → Y)
        (closed : ∀ (i : Fin n) (x : forwardFree f), f i x.val ∈ forwardFree f),
        Measurable embed ∧ Function.Injective embed ∧
        ∀ (i : Fin n) (x : forwardFree f),
          embed ⟨f i x.val, closed i x⟩ = A.act (integerBasisVector i) (embed x) := by
  letI : StandardBorelSpace (forwardFree f) := (forwardFree_measurable f hf).standardBorel
  let closed (i : Fin n) (x : forwardFree f) := forwardFree_map f hcomm x.property i
  let g (i : Fin n) (x : forwardFree f) : forwardFree f := ⟨f i x.val, closed i x⟩
  have gm (i : Fin n) : Measurable (g i) :=
    ((hf i).comp measurable_subtype_coe).subtype_mk
  have gi (i : Fin n) : Injective (g i) := by
    intro x y h
    exact Subtype.ext (hinj i (congrArg Subtype.val h))
  have gc (i j : Fin n) : Function.Commute (g i) (g j) := by
    intro x
    exact Subtype.ext (hcomm i j x.val)
  have gf (x : forwardFree f) : Injective (fun a => iterateTuple g a x) := by
    intro a b h
    have gs (i : Fin n) : Function.Semiconj Subtype.val (g i) (f i) := fun _ => rfl
    apply x.property
    change iterateTuple f a x.val = iterateTuple f b x.val
    rw [← iterateTuple_semiconj gs a x, ← iterateTuple_semiconj gs b x]
    exact congrArg Subtype.val h
  have hd : MeasurableEmbedding (diagonal g) :=
    (iterateTuple_measurable g gm _).measurableEmbedding (iterateTuple_injective g gi _)
  let A := fractionAction g gm gc gf hd
  refine ⟨StageRepresentatives (diagonal g), inferInstance,
    (stageRepresentatives_measurable hd).standardBorel, A, leastStage hd 0, closed,
    leastStage_measurable hd 0, leastStage_injective hd 0, ?_⟩
  intro i x
  have hvec (j : Fin n) : (numerator (integerBasisVector i) j : ℤ) -
      (denominator (integerBasisVector i) : ℤ) = (naturalBasisVector i j : ℤ) - (0 : ℕ) := by
    rw [numerator_sub_denominator]
    by_cases h : j = i <;> simp [integerBasisVector, naturalBasisVector, h]
  have hact : A.act (integerBasisVector i) (leastStage hd 0 x) =
      fraction g hd (naturalBasisVector i) 0 (leastStage hd 0 x) :=
    fraction_eq g gc hd _ _ _ _ hvec _
  rw [hact]
  change leastStage hd 0 (g i x) = leastStage hd (0 + 0) (iterateTuple g (naturalBasisVector i) x)
  rw [iterateTuple_basis]

end BorelGraphMission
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

/- From BorelGraphMission.EdgeChildRanks. -/

section
/-! Finite Borel sections can be counted and ranked by a Borel linear order. -/

namespace BorelGraphMission

open Function Set MeasureTheory

universe u v

theorem measurable_sectionNcard {X : Type u} {Y : Type v}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (R : X → Y → Prop) (hR : MeasurableSet {p : X × Y | R p.1 p.2})
    (hfin : ∀ x, {y | R x y}.Finite) :
    Measurable (fun x => ({y | R x y} : Set Y).ncard) := by
  classical
  have hthreshold (m : ℕ) : MeasurableSet {x | m ≤ ({y | R x y} : Set Y).ncard} := by
    let W (x : X) (s : Fin m → Y) := (∀ i, R x (s i)) ∧ Injective s
    have hW : MeasurableSet {p : X × (Fin m → Y) | W p.1 p.2} := by
      have hcoords : MeasurableSet {p : X × (Fin m → Y) | ∀ i, R p.1 (p.2 i)} := by
        simpa only [Set.setOf_forall] using
          MeasurableSet.iInter (fun i : Fin m =>
            (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) hR)
      have hinj : MeasurableSet {p : X × (Fin m → Y) | Injective p.2} := by
        change MeasurableSet {p : X × (Fin m → Y) |
          ∀ i j : Fin m, p.2 i = p.2 j → i = j}
        simp only [Set.setOf_forall]
        refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
        by_cases h : i = j
        · simp [h]
        · simpa only [h, imp_false] using (measurableSet_eq_fun
            ((measurable_pi_apply i).comp measurable_snd)
            ((measurable_pi_apply j).comp measurable_snd)).compl
      exact hcoords.inter hinj
    have hsections (x : X) : {s | W x s}.Countable := by
      haveI : Finite {y | R x y} := (hfin x).to_subtype
      let p (s : {s | W x s}) (i : Fin m) : {y | R x y} :=
        ⟨s.val i, s.property.1 i⟩
      have hp : Injective p := by
        intro s t h
        exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
      haveI : Finite {s | W x s} := Finite.of_injective p hp
      exact Set.countable_coe_iff.mp inferInstance
    have hproj := measurableSet_exists_rel W hW hsections
    convert hproj using 1
    ext x
    change m ≤ ({y | R x y} : Set Y).ncard ↔ ∃ s, W x s
    haveI : Finite {y | R x y} := (hfin x).to_subtype
    let e : {y | R x y} ≃ Fin (Nat.card {y | R x y}) := Finite.equivFin _
    constructor
    · intro hx
      let q : Fin m → Fin (Nat.card {y | R x y}) := Fin.castLE hx
      let t := e.symm ∘ q
      have ht : Injective t := e.symm.injective.comp (Fin.castLE_injective hx)
      exact ⟨Subtype.val ∘ t, fun i => (t i).property, Subtype.val_injective.comp ht⟩
    · rintro ⟨s, hs, hi⟩
      let t (i : Fin m) : {y | R x y} := ⟨s i, hs i⟩
      have ht : Injective t := fun _ _ h => hi (congrArg Subtype.val h)
      letI : Fintype ({y | R x y} : Set Y) := Fintype.ofFinite _
      have hc := Fintype.card_le_of_injective t ht
      rw [Fintype.card_fin] at hc
      exact hc.trans_eq (Set.fintypeCard_eq_ncard (s := {y | R x y}))
  apply measurable_to_countable'
  intro m
  have h : {x | ({y | R x y} : Set Y).ncard = m} =
      {x | m ≤ ({y | R x y} : Set Y).ncard} \
        {x | m + 1 ≤ ({y | R x y} : Set Y).ncard} := by
    ext x
    change ({y | R x y} : Set Y).ncard = m ↔
      m ≤ ({y | R x y} : Set Y).ncard ∧ ¬m + 1 ≤ ({y | R x y} : Set Y).ncard
    omega
  change MeasurableSet {x | ({y | R x y} : Set Y).ncard = m}
  rw [h]
  exact (hthreshold m).diff (hthreshold (m + 1))

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

noncomputable def earlierInFiber (f : X → X) (x : X) : Set X :=
  {z | f z = f x ∧ embeddingReal X z < embeddingReal X x}

noncomputable def childRank (f : X → X) (x : X) : ℕ :=
  (earlierInFiber f x).ncard

theorem childRank_measurable (f : X → X) (hf : Measurable f) {k : ℕ}
    (hk : FiberBound f k) : Measurable (childRank f) := by
  apply measurable_sectionNcard
  · exact
      (measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp measurable_fst)).inter
        (measurableSet_lt ((measurable_embeddingReal X).comp measurable_snd)
          ((measurable_embeddingReal X).comp measurable_fst))
  · intro x
    exact (Set.finite_of_encard_le_coe (hk (f x))).subset fun _ h => h.1

theorem childRank_lt (f : X → X) {k : ℕ} (hk : FiberBound f k) (x : X) :
    childRank f x < k := by
  have hfin := Set.finite_of_encard_le_coe (hk (f x))
  have hsub : earlierInFiber f x ⊂ {z | f z = f x} :=
    (Set.ssubset_iff_of_subset (fun _ h => h.1)).mpr ⟨x, rfl, fun h => lt_irrefl _ h.2⟩
  exact (Set.ncard_lt_ncard hsub hfin).trans_le
    (Set.encard_le_coe_iff_finite_ncard_le.mp (hk (f x))).2

theorem childRank_injOn (f : X → X) {k : ℕ} (hk : FiberBound f k) (v : X) :
    InjOn (childRank f) {x | f x = v} := by
  have hlt (x y : X) (hxy : f x = f y) (he : embeddingReal X x < embeddingReal X y) :
      childRank f x < childRank f y := by
    have hmono : earlierInFiber f x ⊆ earlierInFiber f y := by
      intro z hz
      exact ⟨hz.1.trans hxy, hz.2.trans he⟩
    have hsub : earlierInFiber f x ⊂ earlierInFiber f y :=
      (Set.ssubset_iff_of_subset hmono).mpr ⟨x, ⟨hxy, he⟩, fun hz => lt_irrefl _ hz.2⟩
    have hfin := (Set.finite_of_encard_le_coe (hk (f y))).subset
      (fun z (hz : z ∈ earlierInFiber f y) => hz.1)
    exact Set.ncard_lt_ncard hsub hfin
  intro x hx y hy h
  have hxy : f x = f y := Eq.trans hx hy.symm
  rcases lt_trichotomy (embeddingReal X x) (embeddingReal X y) with hltxy | heq | hltyx
  · exact ((hlt x y hxy hltxy).ne h).elim
  · exact (measurableEmbedding_embeddingReal X).injective heq
  · exact ((hlt y x hxy.symm hltyx).ne h.symm).elim

end BorelGraphMission
end

/- From BorelGraphMission.SingleMap. -/

section
namespace BorelGraphMission

universe u

/-- The digraph generated by a single self-map. -/
abbrev singleMapDigraph {X : Type u} (f : X → X) : Digraph X :=
  mapDigraph (fun _ : Fin 1 => f)

end BorelGraphMission
end

/- From BorelGraphMission.EdgeSum. -/

section
/-! Measurable combination of the edge palettes of a finite family of maps. -/

namespace BorelGraphMission

universe u

variable {X : Type u} {n : ℕ}

theorem singleMapDigraph_adj (f : X → X) (x y : X) :
    (singleMapDigraph f).Adj x y ↔ x ≠ y ∧ (f x = y ∨ f y = x) := by
  constructor
  · rintro (⟨hne, _, h⟩ | ⟨hne, _, h⟩)
    · exact ⟨hne, .inl h⟩
    · exact ⟨hne.symm, .inr h⟩
  · rintro ⟨hne, h | h⟩
    · exact .inl ⟨hne, 0, h⟩
    · exact .inr ⟨hne.symm, 0, h⟩

private def supported (f : Fin n → X → X) (i : Fin n)
    (e : OrderedEdge (mapDigraph f)) : Prop :=
  f i e.val.1 = e.val.2 ∨ f i e.val.2 = e.val.1

private theorem supported_swap (f : Fin n → X → X) (i : Fin n)
    (e : OrderedEdge (mapDigraph f)) :
    supported f i (orderedEdgeSwap (mapDigraph f) e) ↔ supported f i e :=
  or_comm

private theorem edges_ne (D : Digraph X) (e : OrderedEdge D) : e.val.1 ≠ e.val.2 := by
  intro he
  have hh : D.Arc e.val.2 e.val.2 ∨ D.Arc e.val.2 e.val.2 := by
    simpa only [Digraph.Adj, he] using e.property
  exact D.loopless _ (hh.elim id id)

private theorem exists_supported (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    ∃ i, supported f i e := by
  rcases e.property with ⟨_, i, h⟩ | ⟨_, i, h⟩
  · exact ⟨i, .inl h⟩
  · exact ⟨i, .inr h⟩

private noncomputable def generators (f : Fin n → X → X)
    (e : OrderedEdge (mapDigraph f)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => supported f i e)

private theorem generators_mem (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) (i : Fin n) :
    i ∈ generators f e ↔ supported f i e := by
  classical
  simp [generators]

private theorem generators_nonempty (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    (generators f e).Nonempty := by
  obtain ⟨i, hi⟩ := exists_supported f e
  exact ⟨i, (generators_mem f e i).2 hi⟩

private noncomputable def label (f : Fin n → X → X)
    (e : OrderedEdge (mapDigraph f)) : Fin n :=
  (generators f e).min' (generators_nonempty f e)

private theorem label_supported (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    supported f (label f e) e :=
  (generators_mem f e _).mp (Finset.min'_mem _ _)

private theorem label_min (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f))
    (i : Fin n) (hi : supported f i e) : label f e ≤ i :=
  Finset.min'_le _ _ ((generators_mem f e i).mpr hi)

private theorem label_eq_iff (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) (i : Fin n) :
    label f e = i ↔ supported f i e ∧ ∀ j < i, ¬ supported f j e := by
  constructor
  · rintro rfl
    exact ⟨label_supported f e, fun j hlt hj => (not_lt_of_ge (label_min f e j hj)) hlt⟩
  · rintro ⟨hi, hmin⟩
    exact le_antisymm (label_min f e i hi) (le_of_not_gt
      (fun hlt => hmin _ hlt (label_supported f e)))

private theorem label_swap (f : Fin n → X → X) (e : OrderedEdge (mapDigraph f)) :
    label f (orderedEdgeSwap (mapDigraph f) e) = label f e := by
  apply (label_eq_iff f _ _).mpr
  refine ⟨(supported_swap f _ e).mpr (label_supported f e), ?_⟩
  exact fun j hlt hj => (not_lt_of_ge (label_min f e j ((supported_swap f j e).mp hj))) hlt

variable [MeasurableSpace X] [StandardBorelSpace X]

private theorem measurableSet_supported (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (i : Fin n) :
    MeasurableSet {e : OrderedEdge (mapDigraph f) | supported f i e} := by
  have h₁ : Measurable (fun e : OrderedEdge (mapDigraph f) => e.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have h₂ : Measurable (fun e : OrderedEdge (mapDigraph f) => e.val.2) :=
    measurable_snd.comp measurable_subtype_coe
  exact (measurableSet_eq_fun ((hf i).comp h₁) h₂).union
    (measurableSet_eq_fun ((hf i).comp h₂) h₁)

private theorem measurableSet_label_fiber (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (i : Fin n) :
    MeasurableSet {e : OrderedEdge (mapDigraph f) | label f e = i} := by
  classical
  have hfiber :
      {e : OrderedEdge (mapDigraph f) | label f e = i} =
        {e | supported f i e} ∩
          ⋂ j : Fin n, if j < i then {e | supported f j e}ᶜ else Set.univ := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, label_eq_iff]
    rw [and_congr_right_iff]
    intro _
    constructor
    · intro h j
      by_cases hlt : j < i
      · simpa only [hlt, if_true, Set.mem_compl_iff, Set.mem_setOf_eq] using h j hlt
      · simp [hlt]
    · intro h j hlt
      simpa only [hlt, if_true, Set.mem_compl_iff, Set.mem_setOf_eq] using h j
  rw [hfiber]
  refine (measurableSet_supported f hf i).inter (MeasurableSet.iInter ?_)
  intro j
  split_ifs
  · exact (measurableSet_supported f hf j).compl
  · exact MeasurableSet.univ

private def toSingleEdge (f : Fin n → X → X) (i : Fin n)
    (e : OrderedEdge (mapDigraph f)) (he : supported f i e) :
    OrderedEdge (singleMapDigraph (f i)) :=
  ⟨e.val, (singleMapDigraph_adj _ _ _).mpr ⟨edges_ne _ e, he⟩⟩

/-- Choose the least generator of each unordered edge and use its own palette. -/
theorem edge_coloring_of_single_colorings (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (p : Fin n → ℕ) (hcolor : ∀ i, HasBorelEdgeColoring (singleMapDigraph (f i)) (p i)) :
    HasBorelEdgeColoring (mapDigraph f) (∑ i, p i) := by
  classical
  choose c hcM hcSym hcProper using hcolor
  let L : OrderedEdge (mapDigraph f) → Σ i : Fin n, Fin (p i) :=
    fun e => ⟨label f e, c (label f e) (toSingleEdge f (label f e) e (label_supported f e))⟩
  have L_on (e : OrderedEdge (mapDigraph f)) (i : Fin n) (h : label f e = i) :
      L e = ⟨i, c i (toSingleEdge f i e (h ▸ label_supported f e))⟩ := by
    subst i
    rfl
  let col : (Σ i : Fin n, Fin (p i)) ≃ Fin (∑ i, p i) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp)
  refine ⟨col ∘ L, ?_, ?_, ?_⟩
  · apply measurable_to_countable'
    intro a
    let i := (col.symm a).1
    let b : Fin (p i) := (col.symm a).2
    let S := {e : OrderedEdge (mapDigraph f) | label f e = i}
    let E : S → OrderedEdge (singleMapDigraph (f i)) :=
      fun e => toSingleEdge f i e.val (e.property ▸ label_supported f e.val)
    have hE : Measurable E := by
      change Measurable fun e : S =>
        (⟨e.val.val, (E e).property⟩ : {p : X × X // (singleMapDigraph (f i)).Adj p.1 p.2})
      exact (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hS : MeasurableSet S := measurableSet_label_fiber f hf i
    have hpre : ((col ∘ L) ⁻¹' {a}) = Subtype.val '' ((c i ∘ E) ⁻¹' {b}) := by
      ext e
      constructor
      · intro he
        change col (L e) = a at he
        have hL : L e = col.symm a := by rw [← he, Equiv.symm_apply_apply]
        have hl : label f e = i := congrArg Sigma.fst hL
        refine ⟨⟨e, hl⟩, ?_, rfl⟩
        change c i (toSingleEdge f i e _) = (col.symm a).2
        have htarget : col.symm a = (⟨i, b⟩ : Σ i : Fin n, Fin (p i)) := rfl
        exact eq_of_heq ((Sigma.mk.inj_iff.mp ((L_on e i hl).symm.trans
          (hL.trans htarget))).2)
      · rintro ⟨⟨e, he⟩, h, rfl⟩
        change col (L e) = a
        apply col.symm.injective
        rw [Equiv.symm_apply_apply]
        change label f e = i at he
        change c i (toSingleEdge f i e _) = (col.symm a).2 at h
        rw [L_on e i he, h]
    rw [hpre]
    exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr
      ((hcM i).comp hE (measurableSet_singleton b))
  · intro e
    apply congrArg col
    change L (orderedEdgeSwap (mapDigraph f) e) = L e
    have hp := L_on (orderedEdgeSwap (mapDigraph f) e) (label f e) (label_swap f e)
    exact hp.trans (congrArg (Sigma.mk (label f e)) (hcSym _ (toSingleEdge f _ e _)))
  · intro x y z hxy hxz hne he
    have hL := col.injective he
    let e : OrderedEdge (mapDigraph f) := ⟨(x,y), hxy⟩
    let e' : OrderedEdge (mapDigraph f) := ⟨(x,z), hxz⟩
    change L e = L e' at hL
    have hidx : label f e = label f e' := congrArg Sigma.fst hL
    let i := label f e
    have h₁ : supported f i e := label_supported f e
    have h₂ : supported f i e' := by
      change supported f (label f e) e'
      rw [hidx]
      exact label_supported f e'
    have heq : (Sigma.mk i (c i (toSingleEdge f i e h₁)) : Σ i : Fin n, Fin (p i)) =
        Sigma.mk i (c i (toSingleEdge f i e' h₂)) :=
      (L_on e i rfl).symm.trans (hL.trans (L_on e' i hidx.symm))
    exact hcProper i x y z (toSingleEdge f i e h₁).property
      (toSingleEdge f i e' h₂).property hne (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)

end BorelGraphMission
end

/- From BorelGraphMission.EdgeLineGraph. -/

section
/-! Color the edges of a graph of degree at most two by coloring its line graph. -/

namespace BorelGraphMission

open Function Set MeasureTheory

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

omit [StandardBorelSpace X] in
theorem Digraph.adj_measurableSet (D : Digraph X) (hD : D.IsBorel) :
    MeasurableSet {p : X × X | D.Adj p.1 p.2} :=
  hD.union (measurable_swap hD)

theorem singleMapDigraph_borel (f : X → X) (hf : Measurable f) :
    (singleMapDigraph f).IsBorel := by
  have h : {p : X × X | (singleMapDigraph f).Arc p.1 p.2} =
      {p : X × X | p.1 ≠ p.2} ∩ {p : X × X | f p.1 = p.2} := by
    ext p
    exact ⟨fun ⟨hne, _, heq⟩ => ⟨hne, heq⟩, fun ⟨hne, heq⟩ => ⟨hne, 0, heq⟩⟩
  rw [Digraph.IsBorel, h]
  exact (measurableSet_eq_fun measurable_fst measurable_snd).compl.inter
    (measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd)

private def increasingEdges (D : Digraph X) : Set (X × X) :=
  {p | D.Adj p.1 p.2 ∧ embeddingReal X p.1 < embeddingReal X p.2}

private theorem increasingEdges_measurable (D : Digraph X) (hD : D.IsBorel) :
    MeasurableSet (increasingEdges D) :=
  (D.adj_measurableSet hD).inter
    (measurableSet_lt ((measurable_embeddingReal X).comp measurable_fst)
      ((measurable_embeddingReal X).comp measurable_snd))

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem orderedEndpoints_ne (D : Digraph X) (e : OrderedEdge D) :
    e.val.1 ≠ e.val.2 := by
  intro h
  have he : D.Adj e.val.2 e.val.2 := h ▸ e.property
  rcases he with h | h <;> exact D.loopless _ h

private noncomputable def increasingEdge (D : Digraph X)
    (e : OrderedEdge D) : increasingEdges D :=
  if h : embeddingReal X e.val.1 < embeddingReal X e.val.2 then
    ⟨e.val, e.property, h⟩
  else
    ⟨e.val.swap, e.property.symm,
      lt_of_le_of_ne (le_of_not_gt h) (fun he =>
        orderedEndpoints_ne D e ((measurableEmbedding_embeddingReal X).injective he.symm))⟩

private theorem increasingEdge_measurable (D : Digraph X) :
    Measurable (increasingEdge D) := by
  apply Measurable.subtype_mk
  have he : (fun e : OrderedEdge D => (increasingEdge D e).val) =
      (fun e : OrderedEdge D =>
        if embeddingReal X e.val.1 < embeddingReal X e.val.2 then e.val else e.val.swap) := by
    funext e
    unfold increasingEdge
    split <;> simp_all
  change Measurable (fun e : OrderedEdge D => (increasingEdge D e).val)
  rw [he]
  apply Measurable.ite
  · have hm : Measurable (Subtype.val : OrderedEdge D → X × X) := measurable_subtype_coe
    exact measurableSet_lt ((measurable_embeddingReal X).comp hm.fst)
      ((measurable_embeddingReal X).comp hm.snd)
  · exact measurable_subtype_coe
  · exact measurable_swap.comp measurable_subtype_coe

private theorem increasingEdge_swap (D : Digraph X) (e : OrderedEdge D) :
    increasingEdge D (orderedEdgeSwap D e) = increasingEdge D e := by
  unfold increasingEdge
  by_cases h : embeddingReal X e.val.1 < embeddingReal X e.val.2
  · erw [dif_neg (not_lt_of_gt h), dif_pos h]
    exact Subtype.ext rfl
  · have hr : embeddingReal X e.val.2 < embeddingReal X e.val.1 :=
      lt_of_le_of_ne (le_of_not_gt h) (fun he =>
        orderedEndpoints_ne D e ((measurableEmbedding_embeddingReal X).injective he.symm))
    erw [dif_pos hr, dif_neg h]
    exact Subtype.ext rfl

private def incident (D : Digraph X) (x : X) (e : increasingEdges D) : Prop :=
  e.val.1 = x ∨ e.val.2 = x

private theorem incident_increasingEdge (D : Digraph X) (e : OrderedEdge D) (x : X) :
    incident D x (increasingEdge D e) ↔ e.val.1 = x ∨ e.val.2 = x := by
  unfold increasingEdge
  split_ifs
  · rfl
  · exact or_comm

private def lineDigraph (D : Digraph X) : Digraph (increasingEdges D) where
  Arc e e' := e ≠ e' ∧ (incident D e.val.1 e' ∨ incident D e.val.2 e')
  loopless _ h := h.1 rfl

private theorem lineDigraph_borel (D : Digraph X) : (lineDigraph D).IsBorel := by
  have hp : Measurable (Subtype.val : increasingEdges D → X × X) := measurable_subtype_coe
  have hl := hp.comp (measurable_fst : Measurable (Prod.fst : increasingEdges D × increasingEdges D → _))
  have hr := hp.comp (measurable_snd : Measurable (Prod.snd : increasingEdges D × increasingEdges D → _))
  change MeasurableSet {p : increasingEdges D × increasingEdges D | p.1 ≠ p.2 ∧
    ((p.2.val.1 = p.1.val.1 ∨ p.2.val.2 = p.1.val.1) ∨
      (p.2.val.1 = p.1.val.2 ∨ p.2.val.2 = p.1.val.2))}
  have hneq : MeasurableSet {p : increasingEdges D × increasingEdges D | p.1 ≠ p.2} := by
    have h : {p : increasingEdges D × increasingEdges D | p.1 ≠ p.2} =
      {p : increasingEdges D × increasingEdges D | p.1.val ≠ p.2.val} := by
      ext p
      exact not_congr ⟨congrArg Subtype.val, Subtype.ext⟩
    rw [h]
    exact (measurableSet_eq_fun hl hr).compl
  exact hneq.inter
    (((measurableSet_eq_fun hr.fst hl.fst).union (measurableSet_eq_fun hr.snd hl.fst)).union
      ((measurableSet_eq_fun hr.fst hl.snd).union (measurableSet_eq_fun hr.snd hl.snd)))

private theorem sameIncreasingEdge (D : Digraph X) (e e' : increasingEdges D)
    (h : e.val = e'.val ∨ e.val = e'.val.swap) : e = e' := by
  rcases h with h | h
  · exact Subtype.ext h
  · have hl := e.property.2
    rw [h] at hl
    exact (not_lt_of_gt e'.property.2 hl).elim

private noncomputable def otherEndpoint (D : Digraph X) (x : X) (e : increasingEdges D) : X := by
  classical
  exact if e.val.1 = x then e.val.2 else e.val.1

private theorem otherEndpoint_adj (D : Digraph X) (x : X) (e : increasingEdges D)
    (he : incident D x e) : D.Adj x (otherEndpoint D x e) := by
  unfold otherEndpoint
  split_ifs with hx
  · exact hx ▸ e.property.1
  · exact (he.resolve_left hx) ▸ e.property.1.symm

private theorem otherEndpoint_eq (D : Digraph X) (x : X) (e : increasingEdges D)
    (he : incident D x e) :
    e.val = (x, otherEndpoint D x e) ∨ e.val = (otherEndpoint D x e, x) := by
  unfold otherEndpoint
  split_ifs with hx
  · exact .inl (Prod.ext hx rfl)
  · exact .inr (Prod.ext rfl (he.resolve_left hx))

private theorem otherEndpoint_of_pair (D : Digraph X) (x y : X) (hxy : D.Adj x y) :
    otherEndpoint D x (increasingEdge D ⟨(x,y),hxy⟩) = y := by
  by_cases h : embeddingReal X x < embeddingReal X y
  · unfold increasingEdge
    erw [dif_pos h]
    simp [otherEndpoint]
  · unfold increasingEdge
    erw [dif_neg h]
    have hne := (orderedEndpoints_ne D ⟨(x,y),hxy⟩).symm
    simp [otherEndpoint, hne]

private theorem otherEndpoint_inj (D : Digraph X) (x : X) :
    InjOn (otherEndpoint D x) {e | incident D x e} := by
  intro a ha b hb he
  apply sameIncreasingEdge
  have h₁ := otherEndpoint_eq D x a ha
  have h₂ := otherEndpoint_eq D x b hb
  rw [he] at h₁
  rcases h₁ with ha' | ha' <;> rcases h₂ with hb' | hb'
  · exact .inl (ha'.trans hb'.symm)
  · exact .inr (ha'.trans (congrArg Prod.swap hb').symm)
  · exact .inr (ha'.trans (congrArg Prod.swap hb').symm)
  · exact .inl (ha'.trans hb'.symm)

private theorem lineDigraph_degree_two (D : Digraph X)
    (hDegree : ∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ 2)
    (e : increasingEdges D) :
    ({e' | (lineDigraph D).Adj e e'} : Set (increasingEdges D)).encard ≤ 2 := by
  let halves (x : X) : Set (increasingEdges D) := {e' | incident D x e' ∧ e ≠ e'}
  have hcard (x : X) (hx : incident D x e) : (halves x).encard ≤ 1 := by
    let S : Set X := {y | D.Adj x y}
    let a := otherEndpoint D x e
    have ha : a ∈ S := otherEndpoint_adj D x e hx
    have hMap : Set.MapsTo (otherEndpoint D x) (halves x) (S \ {a}) := by
      intro e' he
      have hneq : otherEndpoint D x e' ≠ a :=
        fun h => he.2 ((otherEndpoint_inj D x he.1 hx h).symm)
      exact ⟨otherEndpoint_adj D x e' he.1, hneq⟩
    calc
      (halves x).encard ≤ (S \ {a}).encard :=
        Set.encard_le_encard_of_injOn hMap ((otherEndpoint_inj D x).mono fun _ h => h.1)
      _ = S.encard - 1 := Set.encard_diff_singleton_of_mem ha
      _ ≤ 1 := by
        have hs : S.encard - 1 ≤ 2 - 1 := tsub_le_tsub_right (hDegree x) 1
        simpa using hs
  have hSub : {e' | (lineDigraph D).Adj e e'} ⊆ halves e.val.1 ∪ halves e.val.2 := by
    intro e' he
    rcases he with ⟨hn, hl | hr⟩ | ⟨hn, hl | hr⟩
    · exact .inl ⟨hl, hn⟩
    · exact .inr ⟨hr, hn⟩
    · rcases hl with h | h
      · exact .inl ⟨.inl h.symm, hn.symm⟩
      · exact .inr ⟨.inl h.symm, hn.symm⟩
    · rcases hr with h | h
      · exact .inl ⟨.inr h.symm, hn.symm⟩
      · exact .inr ⟨.inr h.symm, hn.symm⟩
  calc
    _ ≤ (halves e.val.1 ∪ halves e.val.2).encard := Set.encard_le_encard hSub
    _ ≤ (halves e.val.1).encard + (halves e.val.2).encard := Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add (hcard _ (.inl rfl)) (hcard _ (.inr rfl))
    _ = 2 := by decide

theorem edge_coloring_three_of_degreeTwo
    (hKST : ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
      (D : Digraph Y), D.IsBorel → (d : ℕ) →
        (∀ x : Y, ({y : Y | D.Adj x y} : Set Y).encard ≤ d) → D.HasColoring (d + 1))
    (D : Digraph X) (hD : D.IsBorel)
    (hDegree : ∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ 2) :
    HasBorelEdgeColoring D 3 := by
  letI : StandardBorelSpace (increasingEdges D) := (increasingEdges_measurable D hD).standardBorel
  obtain ⟨c, hm, hc⟩ := hKST (lineDigraph D) (lineDigraph_borel D) 2 (lineDigraph_degree_two D hDegree)
  have hcm : Measurable c := measurable_to_countable' hm
  refine ⟨c ∘ increasingEdge D, hcm.comp (increasingEdge_measurable D), ?_, ?_⟩
  · intro e
    change c (increasingEdge D (orderedEdgeSwap D e)) = c (increasingEdge D e)
    rw [increasingEdge_swap]
  · intro x y z hxy hxz hne
    let e := increasingEdge D ⟨(x,y), hxy⟩
    let e' := increasingEdge D ⟨(x,z), hxz⟩
    change c e ≠ c e'
    apply hc e e'
    have hx : incident D x e := (incident_increasingEdge D _ _).mpr (.inl rfl)
    have hx' : incident D x e' := (incident_increasingEdge D _ _).mpr (.inl rfl)
    have hy : otherEndpoint D x e = y := otherEndpoint_of_pair D x y hxy
    have hz : otherEndpoint D x e' = z := otherEndpoint_of_pair D x z hxz
    refine ⟨fun h => hne (hy.symm.trans ((congrArg (otherEndpoint D x) h).trans hz)), ?_⟩
    rcases hx with h | h
    · exact .inl (h.symm ▸ hx')
    · exact .inr (h.symm ▸ hx')

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem singleMapDigraph_degree_le_two (f : X → X) (hf : Injective f) (x : X) :
    ({y | (singleMapDigraph f).Adj x y} : Set X).encard ≤ 2 := by
  have hb : ({y | f y = x} : Set X).encard ≤ 1 :=
    Set.encard_le_one_iff.mpr (fun _ _ hy hz => hf (hy.trans hz.symm))
  have hSub : {y | (singleMapDigraph f).Adj x y} ⊆ {f x} ∪ {y | f y = x} := by
    intro y hy
    rcases ((singleMapDigraph_adj f x y).mp hy).2 with h | h
    · exact .inl h.symm
    · exact .inr h
  calc
    _ ≤ ({f x} ∪ {y | f y = x} : Set X).encard := Set.encard_le_encard hSub
    _ ≤ ({f x} : Set X).encard + ({y | f y = x} : Set X).encard := Set.encard_union_le _ _
    _ ≤ 1 + 1 := add_le_add (by simp) hb
    _ = 2 := by decide

end BorelGraphMission
end

/- From BorelGraphMission.EdgeBoundary. -/

section
/-! Extend a proper coloring across the edges entering a forward-invariant set. -/

namespace BorelGraphMission

open Function Set MeasureTheory
open scoped Classical

universe u

namespace EdgeBoundary

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {k : ℕ} {f : X → X} {S : Set X}

def coreMap (hS : MapsTo f S S) (x : S) : S := ⟨f x.val, hS x.property⟩

omit [StandardBorelSpace X] in
theorem coreMap_measurable (hS : MapsTo f S S) (hf : Measurable f) :
    Measurable (coreMap hS) :=
  (hf.comp measurable_subtype_coe).subtype_mk

def Entry (f : X → X) (S : Set X) : Set X := {x | x ∉ S ∧ f x ∈ S}

omit [StandardBorelSpace X] in
theorem entry_measurable (hf : Measurable f) (hS : MeasurableSet S) :
    MeasurableSet (Entry f S) := hS.compl.inter (hf hS)

def entryParent (x : Entry f S) : S := ⟨f x.val, x.property.2⟩

omit [StandardBorelSpace X] in
theorem entryParent_measurable (hf : Measurable f) :
    Measurable (entryParent : Entry f S → S) :=
  (hf.comp measurable_subtype_coe).subtype_mk

abbrev CoreEdge (hS : MapsTo f S S) := OrderedEdge (singleMapDigraph (coreMap hS))

def CoreNeighbors (hS : MapsTo f S S) (v : S) : Set S :=
  {w | (singleMapDigraph (coreMap hS)).Adj v w}

def coreUses (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) (v : S) (a : Fin (k+1)) : Prop :=
  ∃ w : S, ∃ h : w ∈ CoreNeighbors hS v, c ⟨(v,w),h⟩ = a

theorem coreUses_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) (a : Fin (k+1)) :
    MeasurableSet {v | coreUses hS c v a} := by
  letI : StandardBorelSpace S := hSm.standardBorel
  let D := singleMapDigraph (coreMap hS)
  let T : Set (S × S) := {p | D.Adj p.1 p.2}
  have hTm : MeasurableSet T :=
    D.adj_measurableSet (singleMapDigraph_borel _ (coreMap_measurable hS hf))
  let P (v w : S) := ∃ h : w ∈ CoreNeighbors hS v, c ⟨(v,w),h⟩ = a
  apply measurableSet_exists_rel P
  · have he : {p : S × S | P p.1 p.2} =
        Subtype.val '' {e : T | c e = a} := by
      ext p
      exact ⟨fun ⟨h, hc⟩ => ⟨⟨p,h⟩, hc, rfl⟩,
        fun ⟨⟨q,hq⟩, hcol, he⟩ => by
          change q = p at he
          subst q
          exact ⟨hq, hcol⟩⟩
    rw [he]
    exact (MeasurableEmbedding.subtype_coe hTm).measurableSet_image.mpr
      (hc (measurableSet_singleton a))
  · intro v
    have hn : (CoreNeighbors hS v).Finite := by
      have h : CoreNeighbors hS v ⊆ {coreMap hS v} ∪
          Subtype.val ⁻¹' ({w | f w = v.val} : Set X) := by
        intro w hw
        rcases ((singleMapDigraph_adj (coreMap hS) v w).mp hw).2 with he | he
        · exact .inl he.symm
        · exact .inr (congrArg Subtype.val he)
      exact ((Set.finite_singleton _).union
        ((Set.finite_of_encard_le_coe (hbound v.val)).preimage Subtype.val_injective.injOn)).subset h
    exact hn.countable.mono fun _ hw => hw.choose

def External (f : X → X) (S : Set X) (v : X) : Set X := {x | x ∉ S ∧ f x = v}

noncomputable def externalEarlier (f : X → X) (S : Set X) (x : X) : Set X :=
  External f S (f x) ∩ {y | embeddingReal X y < embeddingReal X x}

noncomputable def externalRank (f : X → X) (S : Set X) (x : X) : ℕ :=
  (externalEarlier f S x).ncard

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem external_finite (hbound : FiberBound f k) (v : X) : (External f S v).Finite :=
  (Set.finite_of_encard_le_coe (hbound v)).subset fun _ h => h.2

theorem externalRank_lt (hbound : FiberBound f k) {x : X} (hx : x ∉ S) :
    externalRank f S x < (External f S (f x)).ncard := by
  have hh : externalEarlier f S x ⊂ External f S (f x) :=
    (Set.ssubset_iff_of_subset Set.inter_subset_left).mpr
      ⟨x, ⟨hx, rfl⟩, fun h => lt_irrefl (embeddingReal X x) h.2⟩
  exact Set.ncard_lt_ncard hh (external_finite hbound _)

theorem externalRank_injOn (hbound : FiberBound f k) (v : X) :
    InjOn (externalRank f S) (External f S v) := by
  have hlt (x y : X) (hx : x ∉ S) (hxy : f x = f y) (he : embeddingReal X x < embeddingReal X y) :
      externalRank f S x < externalRank f S y := by
    have hmono : externalEarlier f S x ⊆ externalEarlier f S y := by
      intro z hz
      exact ⟨⟨hz.1.1, hz.1.2.trans hxy⟩, hz.2.trans he⟩
    have hsub : externalEarlier f S x ⊂ externalEarlier f S y :=
      (Set.ssubset_iff_of_subset hmono).mpr
        ⟨x, ⟨⟨hx, hxy⟩, he⟩, fun hz => lt_irrefl (embeddingReal X x) hz.2⟩
    exact Set.ncard_lt_ncard hsub
      ((external_finite hbound (S := S) (f y)).subset Set.inter_subset_left)
  intro x hx y hy h
  have hxy : f x = f y := Eq.trans hx.2 hy.2.symm
  rcases lt_trichotomy (embeddingReal X x) (embeddingReal X y) with hltxy | heq | hltyx
  · exact ((hlt x y hx.1 hxy hltxy).ne h).elim
  · exact (measurableEmbedding_embeddingReal X).injective heq
  · exact ((hlt y x hy.1 hxy.symm hltyx).ne h.symm).elim

theorem externalRank_measurable (hf : Measurable f) (hSm : MeasurableSet S)
    (hbound : FiberBound f k) : Measurable (externalRank f S) := by
  apply measurable_sectionNcard
  · exact ((measurable_snd hSm.compl).inter
      (measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp measurable_fst))).inter
        (measurableSet_lt ((measurable_embeddingReal X).comp measurable_snd)
          ((measurable_embeddingReal X).comp measurable_fst))
  · intro x
    exact (external_finite hbound (S := S) (f x)).subset Set.inter_subset_left

noncomputable def usedMask (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1))
    (v : S) (a : Fin (k+1)) : Bool :=
  decide (coreUses hS c v a)

theorem usedMask_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) : Measurable (usedMask hS c) := by
  apply measurable_pi_iff.mpr
  intro a
  have hm := coreUses_measurable hS hSm hf hbound c hc a
  apply measurable_to_bool
  simpa [Set.preimage, usedMask] using hm

def availableColors {q : ℕ} (m : Fin q → Bool) : Finset (Fin q) :=
  Finset.univ.filter (fun a => m a = false)

private noncomputable def chooseColor (m : Fin (k+1) → Bool) (r : ℕ) : Fin (k+1) :=
  if h : r < (availableColors m).card then
    (Finset.orderIsoOfFin (availableColors m) rfl ⟨r,h⟩).val
  else 0

private theorem chooseColor_available {m : Fin (k+1) → Bool} {r : ℕ}
    (hr : r < (availableColors m).card) :
    m (chooseColor m r) = false := by
  unfold chooseColor
  rw [dif_pos hr]
  exact (Finset.mem_filter.mp
    (Finset.orderIsoOfFin (availableColors m) rfl ⟨r,hr⟩).property).2

private theorem chooseColor_injective {m : Fin (k+1) → Bool} {r s : ℕ}
    (hr : r < (availableColors m).card) (hs : s < (availableColors m).card)
    (h : chooseColor m r = chooseColor m s) : r = s := by
  unfold chooseColor at h
  rw [dif_pos hr, dif_pos hs] at h
  exact congrArg Fin.val ((Finset.orderIsoOfFin (availableColors m) rfl).injective (Subtype.ext h))

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem coreUses_encard (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) (v : S) :
    ({a | coreUses hS c v a} : Set (Fin (k+1))).encard ≤ (CoreNeighbors hS v).encard := by
  let g (w : CoreNeighbors hS v) : Fin (k+1) := c ⟨(v,w.val),w.property⟩
  have he : {a | coreUses hS c v a} = Set.range g := by
    ext a
    exact ⟨fun ⟨w,h,e⟩ => ⟨⟨w,h⟩,e⟩, fun ⟨w,e⟩ => ⟨w.val,w.property,e⟩⟩
  rw [he, ← Set.image_univ]
  exact (Set.encard_image_le _ _).trans_eq (Set.encard_univ _)

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem totalNeighbor_bound (hS : MapsTo f S S) (hbound : FiberBound f k) (v : S) :
    (CoreNeighbors hS v).encard + (External f S v.val).encard ≤ (k+1 : ℕ) := by
  let C := (Subtype.val : S → X) '' CoreNeighbors hS v
  have hC : C.encard = (CoreNeighbors hS v).encard :=
    Subtype.val_injective.encard_image _
  have hD : Disjoint C (External f S v.val) := by
    rw [Set.disjoint_left]
    intro x hx he
    obtain ⟨w,_,rfl⟩ := hx
    exact he.1 w.property
  have hsub : C ∪ External f S v.val ⊆ {f v.val} ∪ {x | f x = v.val} := by
    rintro x (⟨w,hw,rfl⟩ | hx)
    · rcases ((singleMapDigraph_adj (coreMap hS) v w).mp hw).2 with h | h
      · exact .inl (congrArg Subtype.val h.symm)
      · exact .inr (congrArg Subtype.val h)
    · exact .inr hx.2
  calc
    _ = (C ∪ External f S v.val).encard := by rw [Set.encard_union_eq hD, hC]
    _ ≤ ({f v.val} ∪ {x | f x = v.val}).encard := Set.encard_le_encard hsub
    _ ≤ ({f v.val} : Set X).encard + ({x | f x = v.val} : Set X).encard :=
      Set.encard_union_le _ _
    _ ≤ 1 + (k : ℕ∞) := add_le_add (by simp) (hbound v.val)
    _ = (k+1 : ℕ) := by simp [add_comm]

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem availableCard_le_compl (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (v : S) :
    (External f S v.val).ncard ≤ (availableColors (usedMask hS c v)).card := by
  let A := availableColors (usedMask hS c v)
  let U : Set (Fin (k+1)) := {a | coreUses hS c v a}
  have hU : U = (A : Set (Fin (k+1)))ᶜ := by
    ext a
    simp [U, A, availableColors, usedMask]
  have hAC := Set.encard_add_encard_compl (A : Set (Fin (k+1)))
  rw [← hU, Set.encard_coe_eq_coe_finsetCard, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hAC
  have ht := (add_le_add (coreUses_encard hS c v)
    (le_refl (External f S v.val).encard)).trans
    (totalNeighbor_bound hS hbound v)
  change U.encard + (External f S v.val).encard ≤ (k+1 : ℕ) at ht
  rw [← (external_finite hbound (S := S) v.val).cast_ncard_eq, ← hAC, add_comm (A.card : ℕ∞)] at ht
  have hfin : U.encard ≠ ⊤ := (Set.toFinite U).encard_lt_top.ne
  exact_mod_cast (ENat.add_le_add_iff_left hfin).mp ht

noncomputable def entryColor (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1))
    (x : Entry f S) : Fin (k+1) :=
  chooseColor (usedMask hS c (entryParent x)) (externalRank f S x.val)

private theorem entryColor_rank_lt (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (x : Entry f S) :
    externalRank f S x.val < (availableColors (usedMask hS c (entryParent x))).card :=
  (externalRank_lt hbound x.property.1).trans_le
    (availableCard_le_compl hS hbound c (entryParent x))

theorem entryColor_avoids (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (x : Entry f S) :
    ¬ coreUses hS c (entryParent x) (entryColor hS c x) := by
  have h := chooseColor_available (entryColor_rank_lt hS hbound c x)
  simpa [entryColor, usedMask] using h

theorem entryColor_inj (hS : MapsTo f S S) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (x y : Entry f S) (he : f x.val = f y.val)
    (h : entryColor hS c x = entryColor hS c y) : x = y := by
  have hep : entryParent x = entryParent y := Subtype.ext he
  have hxr := entryColor_rank_lt hS hbound c x
  have hyr := entryColor_rank_lt hS hbound c y
  unfold entryColor at h
  rw [hep] at h hxr
  apply Subtype.ext
  exact externalRank_injOn hbound (f y.val) ⟨x.property.1, he⟩ ⟨y.property.1, rfl⟩
    (chooseColor_injective hxr hyr h)

theorem entryColor_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (hbound : FiberBound f k)
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) :
    Measurable (entryColor hS c) :=
  (measurable_of_countable (fun p : (Fin (k+1) → Bool) × ℕ => chooseColor p.1 p.2)).comp
    (((usedMask_measurable hS hSm hf hbound c hc).comp (entryParent_measurable hf)).prodMk
      ((externalRank_measurable hf hSm hbound).comp measurable_subtype_coe))

end EdgeBoundary

end BorelGraphMission
end

/- From BorelGraphMission.EdgeOrbit. -/

section
/-! The two ways to color forward orbits of a finitely-to-one map. -/

namespace BorelGraphMission

open Function Set
open scoped Classical

universe u

section LeastWitness

variable {X : Type u} [MeasurableSpace X]

theorem measurable_nat_find (P : ℕ → X → Prop) [∀ x, DecidablePred (fun j => P j x)]
    (hP : ∀ j, MeasurableSet {x | P j x})
    (he : ∀ x, ∃ j, P j x) : Measurable (fun x => Nat.find (he x)) := by
  apply measurable_to_countable'
  intro n
  have hf : {x | Nat.find (he x) = n} =
      {x | P n x} ∩ ⋂ j : ℕ, {x | j < n → ¬P j x} := by
    ext x
    change Nat.find (he x) = n ↔ _
    rw [Nat.find_eq_iff]
    simp
  change MeasurableSet {x | Nat.find (he x) = n}
  rw [hf]
  refine (hP n).inter (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j < n
  · simpa only [hj, true_implies] using (hP j).compl
  · simp [hj]

end LeastWitness

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

def orbitHits (f : X → X) (S : Set X) : Set X := {x | ∃ j, f^[j] x ∈ S}

omit [StandardBorelSpace X] in
theorem orbitHits_measurable (f : X → X) (hf : Measurable f) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (orbitHits f S) := by
  change MeasurableSet {x | ∃ j, f^[j] x ∈ S}
  simpa only [Set.setOf_exists] using MeasurableSet.iUnion (fun j => hf.iterate j hS)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitHits_map_iff (f : X → X) (S : Set X) (hS : MapsTo f S S) (x : X) :
    f x ∈ orbitHits f S ↔ x ∈ orbitHits f S := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j + 1, by simpa only [Function.iterate_succ_apply] using hj⟩
  · rintro ⟨j, hj⟩
    cases j with
    | zero => exact ⟨0, hS hj⟩
    | succ j => exact ⟨j, by simpa only [Function.iterate_succ_apply] using hj⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitHits_of_mem {f : X → X} {S : Set X} {x : X} (hx : x ∈ S) :
    x ∈ orbitHits f S := ⟨0, hx⟩

def stationaryRanks (f : X → X) (b : X → ℕ) : Set X :=
  {x | ∀ j : ℕ, b (f^[j + 1] x) = b (f^[j] x)}

def edgeOrbitCore (f : X → X) (b : X → ℕ) : Set X :=
  periodicPts f ∪ (stationaryRanks f b \ orbitHits f (periodicPts f))

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem periodicPts_map (f : X → X) : MapsTo f (periodicPts f) (periodicPts f) :=
  (Function.Commute.refl f).mapsTo_periodicPts

theorem periodicPts_measurable (f : X → X) (hf : Measurable f) :
    MeasurableSet (periodicPts f) := by
  rw [← iUnion_pnat_ptsOfPeriod]
  exact MeasurableSet.iUnion fun j => measurableSet_eq_fun (hf.iterate j) measurable_id

theorem edgeOrbitCore_measurable (f : X → X) (hf : Measurable f) (b : X → ℕ) (hb : Measurable b) :
    MeasurableSet (edgeOrbitCore f b) := by
  have hperiodic := periodicPts_measurable f hf
  have hstationary : MeasurableSet (stationaryRanks f b) := by
    change MeasurableSet {x | ∀ j : ℕ, b (f^[j + 1] x) = b (f^[j] x)}
    simpa only [Set.setOf_forall] using
      MeasurableSet.iInter (fun j => measurableSet_eq_fun (hb.comp (hf.iterate (j+1)))
        (hb.comp (hf.iterate j)))
  exact hperiodic.union (hstationary.diff (orbitHits_measurable f hf hperiodic))

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem edgeOrbitCore_map (f : X → X) (b : X → ℕ) : MapsTo f (edgeOrbitCore f b) (edgeOrbitCore f b) := by
  intro x hx
  rcases hx with h | ⟨hb, hnon⟩
  · exact .inl (periodicPts_map f h)
  · refine .inr ⟨?_, fun h => hnon ((orbitHits_map_iff f _ (periodicPts_map f) x).mp h)⟩
    intro j
    simpa only [Function.iterate_succ_apply] using hb (j+1)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem edgeOrbitCore_injOn (f : X → X) (b : X → ℕ)
    (hb : ∀ v : X, InjOn b {x | f x = v}) : InjOn f (edgeOrbitCore f b) := by
  intro x hx y hy hxy
  have hperiodic := periodicPts_map f
  rcases hx with ⟨p, hp, hxp⟩ | ⟨hxs, hxn⟩ <;> rcases hy with ⟨q, hq, hyq⟩ | ⟨hys, hyn⟩
  · exact hxp.eq_of_apply_eq hyq hp hq hxy
  · exact (hyn ⟨1, by simpa only [Function.iterate_one, ← hxy] using hperiodic ⟨p,hp,hxp⟩⟩).elim
  · exact (hxn ⟨1, by simpa only [Function.iterate_one, hxy] using hperiodic ⟨q,hq,hyq⟩⟩).elim
  · have hx0 : b (f x) = b x := hxs 0
    have hy0 : b (f y) = b y := hys 0
    exact hb (f x) rfl hxy.symm (hx0.symm.trans ((congrArg b hxy).trans hy0))

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem rankChange_of_noCoreHit (f : X → X) {k : ℕ} (b : X → Fin k) {x : X}
    (hx : x ∉ orbitHits f (edgeOrbitCore f (fun y => (b y).val))) :
    ∃ j : ℕ, b (f^[j] x) ≠ b (f^[j + 1] x) := by
  by_contra! h
  apply hx
  have hn : x ∉ orbitHits f (periodicPts f) := by
    rintro ⟨j, hj⟩
    exact hx ⟨j, .inl hj⟩
  exact orbitHits_of_mem (.inr ⟨fun j => congrArg Fin.val (h j).symm, hn⟩)

section Transition

variable {k : ℕ}

theorem succAbove_succAbove_constant {i j : Fin k} (hij : i ≠ j) (a b : Fin (k+1)) :
    (a.succAbove j).succAbove i = (b.succAbove j).succAbove i := by
  have casesFor (x : Fin (k+1)) : x.succAbove j = j.castSucc ∨ x.succAbove j = j.succ := by
    unfold Fin.succAbove
    split_ifs <;> simp
  rcases lt_or_gt_of_ne hij with hi | hj
  · have h (x : Fin (k+1)) : i.castSucc < x.succAbove j := by
      rcases casesFor x with h | h <;> rw [h]
      · exact Fin.castSucc_lt_castSucc_iff.mpr hi
      · exact Fin.castSucc_lt_iff_succ_le.mpr (Fin.succ_le_succ_iff.mpr hi.le)
    rw [Fin.succAbove_of_castSucc_lt _ _ (h a), Fin.succAbove_of_castSucc_lt _ _ (h b)]
  · have h (x : Fin (k+1)) : x.succAbove j ≤ i.castSucc := by
      rcases casesFor x with h | h <;> rw [h]
      · exact Fin.castSucc_le_castSucc_iff.mpr hj.le
      · change j.val + 1 ≤ i.val
        omega
    rw [Fin.succAbove_of_le_castSucc _ _ (h a), Fin.succAbove_of_le_castSucc _ _ (h b)]

def orbitTransitions (f : X → X) (b : X → Fin k) : ℕ → X → Fin (k+1) → Fin (k+1)
  | 0, _, a => a
  | m+1, x, a => (orbitTransitions f b m (f x) a).succAbove (b x)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitTransitions_add (f : X → X) (b : X → Fin k)
    (m n : ℕ) (x : X) (a : Fin (k+1)) :
    orbitTransitions f b (m + n) x a =
      orbitTransitions f b m x (orbitTransitions f b n (f^[m] x) a) := by
  induction m generalizing x with
  | zero => simp [orbitTransitions]
  | succ m ih =>
    rw [Nat.succ_add, orbitTransitions, orbitTransitions, ih, Function.iterate_succ_apply]

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem orbitTransitions_constant (f : X → X) (b : X → Fin k) {x : X} {j : ℕ}
    (hj : b (f^[j] x) ≠ b (f^[j + 1] x)) (a z : Fin (k+1)) :
    orbitTransitions f b (j + 2) x a = orbitTransitions f b (j + 2) x z := by
  rw [orbitTransitions_add, orbitTransitions_add]
  apply congrArg (orbitTransitions f b j x)
  simpa only [orbitTransitions, Function.iterate_succ_apply'] using
    succAbove_succAbove_constant hj a z

omit [StandardBorelSpace X] in
theorem orbitTransitions_measurable (f : X → X) (hf : Measurable f)
    (b : X → Fin k) (hb : Measurable b) (m : ℕ) (a : Fin (k+1)) :
    Measurable (fun x => orbitTransitions f b m x a) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact (measurable_of_countable fun p : Fin (k+1) × Fin k => p.1.succAbove p.2).comp
      ((ih.comp hf).prodMk hb)

omit [MeasurableSpace X] [StandardBorelSpace X] in
noncomputable def firstChangeColor (f : X → X) (b : X → Fin k)
    (x : ((orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ : Set X)) : Fin (k+1) :=
  orbitTransitions f b (Nat.find (rankChange_of_noCoreHit f b x.property) + 2) x.val 0

omit [StandardBorelSpace X] in
theorem firstChangeColor_measurable (f : X → X) (hf : Measurable f) (b : X → Fin k)
    (hb : Measurable b) : Measurable (firstChangeColor f b) := by
  let S : Set X := (orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ
  have hm : Measurable (fun x : S => Nat.find (rankChange_of_noCoreHit f b x.property)) := by
    apply measurable_nat_find
    intro j
    exact (measurableSet_eq_fun
      ((hb.comp (hf.iterate j)).comp measurable_subtype_coe)
      ((hb.comp (hf.iterate (j+1))).comp measurable_subtype_coe)).compl
  have ht : Measurable (fun p : X × ℕ => orbitTransitions f b (p.2+2) p.1 0) :=
    measurable_from_prod_countable_left fun m => orbitTransitions_measurable f hf b hb (m+2) 0
  exact ht.comp (measurable_subtype_coe.prodMk hm)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem firstChangeColor_transition (f : X → X) (b : X → Fin k)
    (x : ((orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ : Set X)) :
    firstChangeColor f b x =
      (firstChangeColor f b
        ⟨f x.val, fun h => x.property ((orbitHits_map_iff f _ (edgeOrbitCore_map f _) x.val).mp h)⟩
      ).succAbove (b x.val) := by
  let XOutside : Set X := (orbitHits f (edgeOrbitCore f (fun y => (b y).val)))ᶜ
  let y : XOutside :=
    ⟨f x.val, fun h => x.property ((orbitHits_map_iff f _ (edgeOrbitCore_map f _) x.val).mp h)⟩
  let m := Nat.find (rankChange_of_noCoreHit f b x.property)
  let n := Nat.find (rankChange_of_noCoreHit f b y.property)
  let t := max (m+2) (n+3)
  have hprefix {z : XOutside} (d : ℕ)
      (hd : Nat.find (rankChange_of_noCoreHit f b z.property) + 2 ≤ d) :
      orbitTransitions f b d z.val 0 = firstChangeColor f b z := by
    let j := Nat.find (rankChange_of_noCoreHit f b z.property)
    let r := d - (j+2)
    have he : d = j+2+r := by dsimp [r, j] at *; omega
    rw [he, orbitTransitions_add]
    exact orbitTransitions_constant f b (Nat.find_spec (rankChange_of_noCoreHit f b z.property)) _ _
  have ht : orbitTransitions f b t x.val 0 = firstChangeColor f b x :=
    hprefix t (le_max_left _ _)
  have hty : orbitTransitions f b (t-1) y.val 0 = firstChangeColor f b y :=
    hprefix (t-1) (by have hl : n+3 ≤ t := le_max_right _ _; change n+2 ≤ t-1; omega)
  have he : t = (t-1)+1 := by have hl : n+3 ≤ t := le_max_right _ _; omega
  change firstChangeColor f b x = (firstChangeColor f b y).succAbove (b x.val)
  rw [← ht, ← hty]
  nth_rw 1 [he]
  rfl

end Transition

end BorelGraphMission
end

/- From BorelGraphMission.EdgePropagation. -/

section
/-! Propagate the edge colors outward from the forward-invariant core. -/

namespace BorelGraphMission

open Function Set EdgeBoundary
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
variable {k : ℕ} {f : X → X} {S : Set X}

noncomputable def coreOutgoingColor (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1))
    (v : S) : Fin (k+1) :=
  if h : v ≠ coreMap hS v then
    c ⟨(v,coreMap hS v), (singleMapDigraph_adj _ _ _).mpr ⟨h, .inl rfl⟩⟩
  else 0

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem coreOutgoingColor_eq (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) (v w : S)
    (hvw : f v.val = w.val) (hne : v ≠ w) :
    coreOutgoingColor hS c v =
      c ⟨(v,w), (singleMapDigraph_adj _ _ _).mpr ⟨hne, .inl (Subtype.ext hvw)⟩⟩ := by
  have hw : coreMap hS v = w := Subtype.ext hvw
  subst w
  exact dif_pos hne

theorem coreOutgoingColor_measurable (hS : MapsTo f S S) (hSm : MeasurableSet S)
    (hf : Measurable f) (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) :
    Measurable (coreOutgoingColor hS c) := by
  letI : StandardBorelSpace S := hSm.standardBorel
  let D := singleMapDigraph (coreMap hS)
  let T : Set S := {v | v ≠ coreMap hS v}
  let g (v : T) : CoreEdge hS :=
    ⟨(v.val,coreMap hS v.val), (singleMapDigraph_adj _ _ _).mpr ⟨v.property, .inl rfl⟩⟩
  have hm : MeasurableSet T := (measurableSet_eq_fun measurable_id (coreMap_measurable hS hf)).compl
  have hg : Measurable g := by
    change Measurable (fun v : T =>
      (⟨(v.val,coreMap hS v.val), (singleMapDigraph_adj _ _ _).mpr
        ⟨v.property, .inl rfl⟩⟩ : {p : S × S | D.Adj p.1 p.2}))
    exact (measurable_subtype_coe.prodMk
      ((coreMap_measurable hS hf).comp measurable_subtype_coe)).subtype_mk
  exact (hc.comp hg).dite (g := fun _ => 0) measurable_const hm

private noncomputable def colorFrom {T : Set X} (c : T → Fin (k+1)) (x : X) : Fin (k+1) :=
  if h : x ∈ T then c ⟨x,h⟩ else 0

omit [StandardBorelSpace X] in
private theorem colorFrom_measurable {T : Set X} (hT : MeasurableSet T)
    {c : T → Fin (k+1)} (hc : Measurable c) : Measurable (colorFrom c) :=
  hc.dite (g := fun _ => 0) measurable_const hT

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem colorFrom_of_mem {T : Set X} (c : T → Fin (k+1)) (x : T) :
    colorFrom c x.val = c x := dif_pos x.property

omit [MeasurableSpace X] [StandardBorelSpace X] in
noncomputable def coreDepth (f : X → X) (S : Set X) (x : orbitHits f S) : ℕ :=
  Nat.find x.property

omit [StandardBorelSpace X] in
private theorem coreDepth_measurable (hf : Measurable f) (hSm : MeasurableSet S) :
    Measurable (coreDepth f S) :=
  measurable_nat_find (fun j (x : orbitHits f S) => f^[j] x.val ∈ S)
    (fun j => (hf.iterate j |>.comp measurable_subtype_coe) hSm) Subtype.property

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem coreDepth_is_zero (x : orbitHits f S) : coreDepth f S x = 0 ↔ x.val ∈ S := by
  exact ⟨fun h => by
    have hhit : f^[coreDepth f S x] x.val ∈ S := Nat.find_spec x.property
    rw [h] at hhit
    exact hhit,
    fun hx => Nat.eq_zero_of_le_zero (Nat.find_min' x.property hx)⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem coreDepth_parent {x y : orbitHits f S} (h : f x.val = y.val)
    (hx : x.val ∉ S) : coreDepth f S x = coreDepth f S y + 1 := by
  unfold coreDepth
  rw [Nat.find_eq_iff]
  constructor
  · rw [Function.iterate_succ_apply, h]
    exact Nat.find_spec y.property
  · intro m hm
    cases m with
    | zero => exact hx
    | succ m =>
      rw [Function.iterate_succ_apply, h]
      exact Nat.find_min y.property (Nat.lt_of_succ_lt_succ hm)

omit [MeasurableSpace X] [StandardBorelSpace X] in
private def depthColor (f : X → X) (b : X → Fin k) (c₀ c₁ : X → Fin (k+1)) :
    ℕ → X → Fin (k+1)
  | 0, x => c₀ x
  | 1, x => c₁ x
  | m+2, x => (depthColor f b c₀ c₁ (m+1) (f x)).succAbove (b x)

omit [StandardBorelSpace X] in
private theorem depthColor_measurable (hf : Measurable f) {b : X → Fin k} (hb : Measurable b)
    {c₀ c₁ : X → Fin (k+1)} (h₀ : Measurable c₀) (h₁ : Measurable c₁) (m : ℕ) :
    Measurable (depthColor f b c₀ c₁ m) := by
  induction m with
  | zero => exact h₀
  | succ m ih =>
    cases m with
    | zero => exact h₁
    | succ m =>
      exact (measurable_of_countable fun p : Fin (k+1) × Fin k => p.1.succAbove p.2).comp
        ((ih.comp hf).prodMk hb)

structure OrbitColors (f : X → X) (b : X → Fin k) (S : Set X)
    (hS : MapsTo f S S) (c : CoreEdge hS → Fin (k+1)) where
  color : X → Fin (k+1)
  measurable : Measurable color
  atCore : ∀ x : S, color x.val = coreOutgoingColor hS c x
  atEntry : ∀ x : Entry f S, color x.val = entryColor hS c x
  propagate : ∀ x : X, f x ∉ S → color x = (color (f x)).succAbove (b x)

noncomputable def extendOrbitColors (f : X → X) (hf : Measurable f)
    (b : X → Fin k) (hb : Measurable b) (hbound : FiberBound f k)
    (hS : MapsTo f (edgeOrbitCore f (fun y => (b y).val)) (edgeOrbitCore f (fun y => (b y).val)))
    (c : CoreEdge hS → Fin (k+1)) (hc : Measurable c) :
    OrbitColors f b (edgeOrbitCore f (fun y => (b y).val)) hS c := by
  let S := edgeOrbitCore f (fun y => (b y).val)
  have hSm : MeasurableSet S := edgeOrbitCore_measurable f hf _ ((measurable_of_countable Fin.val).comp hb)
  let T := orbitHits f S
  have hTm : MeasurableSet T := orbitHits_measurable f hf hSm
  let c₀ := colorFrom (coreOutgoingColor hS c)
  let c₁ := colorFrom (entryColor hS c)
  let r (x : T) := depthColor f b c₀ c₁ (coreDepth f S x) x.val
  have hr : Measurable r := by
    have h₀ := colorFrom_measurable hSm (coreOutgoingColor_measurable hS hSm hf c hc)
    have h₁ := colorFrom_measurable (entry_measurable hf hSm)
      (entryColor_measurable hS hSm hf hbound c hc)
    have hm : Measurable (fun p : X × ℕ => depthColor f b c₀ c₁ p.2 p.1) :=
      measurable_from_prod_countable_left fun m => depthColor_measurable hf hb h₀ h₁ m
    exact hm.comp (measurable_subtype_coe.prodMk (coreDepth_measurable hf hSm))
  let g (x : X) := if hx : x ∈ T then r ⟨x,hx⟩ else firstChangeColor f b ⟨x,hx⟩
  have hg : Measurable g := hr.dite (firstChangeColor_measurable f hf b hb) hTm
  refine ⟨g,hg,?_,?_,?_⟩
  · intro x
    have hx : x.val ∈ T := orbitHits_of_mem x.property
    unfold g
    rw [dif_pos hx]
    change depthColor f b c₀ c₁ (coreDepth f S ⟨x.val,hx⟩) x.val = _
    rw [(coreDepth_is_zero ⟨x.val,hx⟩).mpr x.property]
    exact colorFrom_of_mem _ x
  · intro x
    have hx : x.val ∈ T := ⟨1, by simpa only [Function.iterate_one] using x.property.2⟩
    have hy : f x.val ∈ T := orbitHits_of_mem x.property.2
    unfold g
    rw [dif_pos hx]
    change depthColor f b c₀ c₁ (coreDepth f S ⟨x.val,hx⟩) x.val = _
    rw [coreDepth_parent (x := ⟨x.val,hx⟩) (y := ⟨f x.val,hy⟩) rfl x.property.1,
      (coreDepth_is_zero ⟨f x.val,hy⟩).mpr x.property.2]
    exact colorFrom_of_mem _ x
  · intro x hno
    by_cases hx : x ∈ T
    · have hy : f x ∈ T := (orbitHits_map_iff f S hS x).mpr hx
      have hnx : x ∉ S := fun h => hno (hS h)
      have hd : coreDepth f S ⟨f x,hy⟩ ≠ 0 := fun h =>
        hno ((coreDepth_is_zero ⟨f x,hy⟩).mp h)
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hd
      unfold g
      rw [dif_pos hx, dif_pos hy]
      change depthColor f b c₀ c₁ (coreDepth f S ⟨x,hx⟩) x =
        (depthColor f b c₀ c₁ (coreDepth f S ⟨f x,hy⟩) (f x)).succAbove (b x)
      rw [coreDepth_parent (x := ⟨x,hx⟩) (y := ⟨f x,hy⟩) rfl hnx, hm]
      rfl
    · have hy : f x ∉ T := fun h => hx ((orbitHits_map_iff f S hS x).mp h)
      unfold g
      rw [dif_neg hx, dif_neg hy]
      exact firstChangeColor_transition f b ⟨x,hx⟩

end BorelGraphMission
end

/- From BorelGraphMission.EdgeRegularity. -/

section
/-! Exact degree and the palette lower bound on the forward-free graph. -/

namespace BorelGraphMission

open Function

universe u

variable {X : Type u} {n : ℕ}

def Predecessor (f : Fin n → X → X) (x : X) :=
  Σ i : Fin n, {y : X // f i y = x}

def FreeNeighbor (f : Fin n → X → X) (x : forwardFree f) :=
  {y : forwardFree f // ((mapDigraph f).induce (forwardFree f)).Adj x y}

private def freeSuccessor (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (x : forwardFree f) (i : Fin n) : FreeNeighbor f x :=
  ⟨⟨f i x, forwardFree_map f h x.property i⟩,
    Or.inl ⟨(forwardFree_not_fixed f x.property i).symm, i, rfl⟩⟩

private def freePredecessor (f : Fin n → X → X) (h : ∀ i j, Function.Commute (f i) (f j))
    (x : forwardFree f) (p : Predecessor f x.val) : FreeNeighbor f x := by
  have hp : f p.1 p.2.val ∈ forwardFree f := p.2.property.symm ▸ x.property
  let hp' := forwardFree_of_map f h p.1 hp
  refine ⟨⟨p.2.val, hp'⟩, Or.inr ⟨?_, p.1, p.2.property⟩⟩
  exact fun he => (forwardFree_not_fixed f hp' p.1) (p.2.property.trans he.symm)

private theorem freeNeighborSum_bijective (f : Fin n → X → X)
    (h : ∀ i j, Function.Commute (f i) (f j)) (x : forwardFree f) :
    Bijective (Sum.elim (freeSuccessor f h x) (freePredecessor f h x)) := by
  constructor
  · intro e₁ e₂ he
    have hy := congrArg (fun y : FreeNeighbor f x => y.val.val) he
    cases e₁ with
    | inl i =>
      cases e₂ with
      | inl j =>
        exact congrArg Sum.inl (forwardFree_successors_injective f x.property hy)
      | inr p =>
        change f i x.val = p.2.val at hy
        exact (forwardFree_not_twoCycle f h x.property i p.1
          ((congrArg (f p.1) hy).trans p.2.property)).elim
    | inr p =>
      cases e₂ with
      | inl i =>
        change p.2.val = f i x.val at hy
        exact (forwardFree_not_twoCycle f h x.property i p.1
          ((congrArg (f p.1) hy.symm).trans p.2.property)).elim
      | inr q =>
        cases p with
        | mk i y =>
          cases q with
          | mk j z =>
            change y.val = z.val at hy
            have hyfree : y.val ∈ forwardFree f :=
              forwardFree_of_map f h i (y.property.symm ▸ x.property)
            have hij : i = j := forwardFree_successors_injective f hyfree
              (y.property.trans (z.property.symm.trans (congrArg (f j) hy.symm)))
            subst j
            have hyz : y = z := Subtype.ext hy
            subst z
            rfl
  · intro y
    rcases y.property with hxy | hyx
    · rcases hxy.2 with ⟨i, hi⟩
      exact ⟨Sum.inl i, Subtype.ext (Subtype.ext hi)⟩
    · rcases hyx.2 with ⟨i, hi⟩
      exact ⟨Sum.inr ⟨i, y.val.val, hi⟩, Subtype.ext (Subtype.ext rfl)⟩

noncomputable def freeNeighborEquiv (f : Fin n → X → X)
    (h : ∀ i j, Function.Commute (f i) (f j)) (x : forwardFree f) :
    (Fin n ⊕ Predecessor f x.val) ≃ FreeNeighbor f x :=
  Equiv.ofBijective _ (freeNeighborSum_bijective f h x)

theorem freeNeighbor_encard_exact {k : ℕ} (f : Fin n → X → X)
    (hcomm : ∀ i j, Function.Commute (f i) (f j)) (hexact : ∀ i, HasExactFibers (f i) k)
    (x : forwardFree f) :
    ({y | ((mapDigraph f).induce (forwardFree f)).Adj x y} : Set (forwardFree f)).encard =
      n * (k + 1) := by
  classical
  let F (i : Fin n) := {y : X // f i y = x.val}
  letI (i : Fin n) : Fintype (F i) :=
    (Set.finite_of_encard_eq_coe (hexact i x.val)).fintype
  have hcard (i : Fin n) : Fintype.card (F i) = k := by
    have he : ENat.card (F i) = k := hexact i x.val
    rw [ENat.card_eq_coe_fintype_card] at he
    exact_mod_cast he
  change ENat.card (FreeNeighbor f x) = _
  rw [← ENat.card_congr (freeNeighborEquiv f hcomm x), ENat.card_sum]
  change ENat.card (Fin n) + ENat.card (Sigma F) = _
  rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
    Fintype.card_sigma]
  simp [hcard, add_comm, mul_add]

theorem neighbor_encard_le_edge_palette [MeasurableSpace X] {D : Digraph X} {q : ℕ}
    (hc : HasBorelEdgeColoring D q) (x : X) :
    ({y | D.Adj x y} : Set X).encard ≤ q := by
  obtain ⟨c, _, _, hproper⟩ := hc
  let color : {y : X // D.Adj x y} → Fin q := fun y => c ⟨(x, y.val), y.property⟩
  have hinj : Injective color := by
    intro y z he
    apply Subtype.ext
    by_contra hne
    exact hproper x y.val z.val y.property z.property hne he
  simpa using ENat.card_le_card_of_injective hinj

theorem HasBorelEdgeColoring.mono [MeasurableSpace X] {D : Digraph X} {p q : ℕ}
    (hc : HasBorelEdgeColoring D p) (hpq : p ≤ q) :
    HasBorelEdgeColoring D q := by
  obtain ⟨c, hm, hs, hp⟩ := hc
  let e : Fin p → Fin q := Fin.castLE hpq
  have he : Injective e := Fin.castLE_injective _
  exact ⟨e ∘ c, (measurable_of_countable e).comp hm,
    fun f => congrArg e (hs f), fun x y z hxy hxz hne hz =>
      hp x y z hxy hxz hne (he hz)⟩

theorem HasBorelEdgeColoring.induce [MeasurableSpace X] {D : Digraph X} {q : ℕ}
    (hc : HasBorelEdgeColoring D q) (S : Set X) :
    HasBorelEdgeColoring (D.induce S) q := by
  obtain ⟨c, hm, hs, hp⟩ := hc
  let e : OrderedEdge (D.induce S) → OrderedEdge D := fun t =>
    ⟨(t.val.1.val, t.val.2.val), t.property⟩
  have hem : Measurable e := by
    change Measurable (fun t : {p : S × S // (D.induce S).Adj p.1 p.2} =>
      (⟨(t.val.1.val, t.val.2.val), t.property⟩ : {p : X × X // D.Adj p.1 p.2}))
    exact ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd) |>.comp measurable_subtype_coe).subtype_mk
  exact ⟨c ∘ e, hm.comp hem, fun t => hs (e t),
    fun x y z hxy hxz hne => hp x.val y.val z.val hxy hxz (fun h => hne (Subtype.ext h))⟩

end BorelGraphMission
end

/- From BorelGraphMission.EdgeOneMap. -/

section
/-! Borel edge coloring of the graph of one finitely-to-one map. -/

namespace BorelGraphMission

open Function Set EdgeBoundary
open scoped Classical

universe u

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private theorem edgeColoring_of_sourceColor (f : X → X) (hf : Measurable f)
    {q : ℕ} (c : X → Fin q) (hc : Measurable c)
    (hcycle : ∀ x y, f x = y → f y = x → c x = c y)
    (hsiblings : ∀ x y z, f y = x → f z = x →
      y ≠ x → z ≠ x → y ≠ z → c y ≠ c z)
    (hturn : ∀ x y, f y = x → y ≠ x → f x ≠ x → y ≠ f x → c y ≠ c x) :
    HasBorelEdgeColoring (singleMapDigraph f) q := by
  let D := singleMapDigraph f
  let g (e : OrderedEdge D) := if f e.val.1 = e.val.2 then c e.val.1 else c e.val.2
  have hv : Measurable (Subtype.val : OrderedEdge D → X × X) := measurable_subtype_coe
  have hg : Measurable g := Measurable.ite (measurableSet_eq_fun (hf.comp hv.fst) hv.snd)
    (hc.comp hv.fst) (hc.comp hv.snd)
  have hout {x y : X} (hxy : D.Adj x y) (h : f x = y) : g ⟨(x,y),hxy⟩ = c x := if_pos h
  have hin {x y : X} (hxy : D.Adj x y) (h : f y = x) : g ⟨(x,y),hxy⟩ = c y := by
    by_cases h' : f x = y
    · exact (hout hxy h').trans (hcycle x y h' h)
    · exact if_neg h'
  refine ⟨g,hg,?_,?_⟩
  · intro e
    obtain ⟨⟨x,y⟩,he⟩ := e
    rcases ((singleMapDigraph_adj f x y).mp he).2 with h | h
    · exact (hin he.symm h).trans (hout he h).symm
    · exact (hout he.symm h).trans (hin he h).symm
  · intro x y z hxy hxz hneq
    obtain ⟨hyn, hy | hy⟩ := (singleMapDigraph_adj f x y).mp hxy
    · obtain ⟨hzn, hz | hz⟩ := (singleMapDigraph_adj f x z).mp hxz
      · exact (hneq (hy.symm.trans hz)).elim
      · rw [hout hxy hy, hin hxz hz]
        exact (hturn x z hz hzn.symm (hy.trans_ne hyn.symm) (hy.symm ▸ hneq.symm)).symm
    · obtain ⟨hzn, hz | hz⟩ := (singleMapDigraph_adj f x z).mp hxz
      · rw [hin hxy hy, hout hxz hz]
        exact hturn x y hy hyn.symm (hz.trans_ne hzn.symm) (hz.symm ▸ hneq)
      · rw [hin hxy hy, hin hxz hz]
        exact hsiblings x y z hy hz hyn.symm hzn.symm hneq

theorem borel_edge_color_one_of_kst
    (hKST : ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
      (D : Digraph Y), D.IsBorel → (d : ℕ) →
        (∀ x : Y, ({y : Y | D.Adj x y} : Set Y).encard ≤ d) → D.HasColoring (d + 1))
    (f : X → X) (hf : Measurable f) (k : ℕ) (hk : 2 ≤ k) (hbound : FiberBound f k) :
    HasBorelEdgeColoring (singleMapDigraph f) (k + 1) := by
  let b (x : X) : Fin k := ⟨childRank f x, childRank_lt f hbound x⟩
  have hb : Measurable b := by
    apply measurable_to_countable'
    intro a
    have he : b ⁻¹' {a} = (childRank f) ⁻¹' {a.val} := by
      ext x
      change b x = a ↔ childRank f x = a.val
      exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    rw [he]
    exact childRank_measurable f hf hbound (measurableSet_singleton _)
  have hbi (v : X) : InjOn (fun x => (b x).val) {x | f x = v} :=
    childRank_injOn f hbound v
  let S := edgeOrbitCore f (fun x => (b x).val)
  have hS : MapsTo f S S := edgeOrbitCore_map f _
  have hSm : MeasurableSet S := edgeOrbitCore_measurable f hf _
    ((measurable_of_countable Fin.val).comp hb)
  letI : StandardBorelSpace S := hSm.standardBorel
  let d := coreMap hS
  have hdi : Injective d := fun x y he =>
    Subtype.ext (edgeOrbitCore_injOn f _ hbi x.property y.property (congrArg Subtype.val he))
  have hdm := coreMap_measurable hS hf
  have hcolor : HasBorelEdgeColoring (singleMapDigraph d) (k+1) :=
    (edge_coloring_three_of_degreeTwo hKST (singleMapDigraph d)
    (singleMapDigraph_borel d hdm) (singleMapDigraph_degree_le_two d hdi)).mono (by omega)
  obtain ⟨c,hcm,hcs,hcp⟩ := hcolor
  let A := extendOrbitColors f hf b hb hbound hS c hcm
  let C := A.color
  have hout {v w : S} (h : f v.val = w.val) (hne : v ≠ w) :
      C v.val = c ⟨(v,w), (singleMapDigraph_adj d _ _).mpr ⟨hne,.inl (Subtype.ext h)⟩⟩ :=
    (A.atCore v).trans (coreOutgoingColor_eq hS c v w h hne)
  have hin {v w : S} (h : f w.val = v.val) (hne : v ≠ w) :
      C w.val = c ⟨(v,w), (singleMapDigraph_adj d _ _).mpr ⟨hne,.inr (Subtype.ext h)⟩⟩ := by
    exact (hout h hne.symm).trans (hcs _).symm
  have hentry {x : X} (hx : x ∉ S) (hx' : f x ∈ S) :
      C x = entryColor hS c ⟨x,hx,hx'⟩ := A.atEntry ⟨x,hx,hx'⟩
  have havoids {x : X} (hx : x ∉ S) {v : S} (h : f x = v.val) :
      ¬ coreUses hS c v (C x) := by
    let e : Entry f S := ⟨x, hx, h.symm ▸ v.property⟩
    have hv : entryParent e = v := Subtype.ext h
    change ¬ coreUses hS c v (A.color e.val)
    rw [A.atEntry e, ← hv]
    exact entryColor_avoids hS hbound c e
  refine edgeColoring_of_sourceColor f hf C A.measurable ?_ ?_ ?_
  · intro x y hxy hyx
    by_cases hne : x = y
    · rw [hne]
    · have hx : x ∈ S := by
        apply Or.inl
        refine ⟨2, by decide, ?_⟩
        change f^[2] x = x
        rw [Function.iterate_succ_apply', Function.iterate_one, hxy, hyx]
      let v : S := ⟨x,hx⟩
      let w : S := ⟨y,hxy ▸ hS hx⟩
      have hvw : v ≠ w := fun h => hne (congrArg Subtype.val h)
      exact (hout hxy hvw).trans (hin hyx hvw).symm
  · intro x y z hy hz hyn hzn hyz
    by_cases hx : x ∈ S
    · let v : S := ⟨x,hx⟩
      by_cases hys : y ∈ S <;> by_cases hzs : z ∈ S
      · exact (hyz (edgeOrbitCore_injOn f _ hbi hys hzs (hy.trans hz.symm))).elim
      · let w : S := ⟨y,hys⟩
        have hvw : v ≠ w := fun h => hyn (congrArg Subtype.val h.symm)
        intro he
        exact havoids hzs (v := v) hz ⟨w, (singleMapDigraph_adj d _ _).mpr
          ⟨hvw,.inr (Subtype.ext hy)⟩, (hin hy hvw).symm.trans he⟩
      · let w : S := ⟨z,hzs⟩
        have hvw : v ≠ w := fun h => hzn (congrArg Subtype.val h.symm)
        intro he
        exact havoids hys (v := v) hy ⟨w, (singleMapDigraph_adj d _ _).mpr
          ⟨hvw,.inr (Subtype.ext hz)⟩, (hin hz hvw).symm.trans he.symm⟩
      · intro he
        rw [hentry hys (hy.symm ▸ hx), hentry hzs (hz.symm ▸ hx)] at he
        exact hyz (congrArg Subtype.val (entryColor_inj hS hbound c _ _ (hy.trans hz.symm) he))
    · change A.color y ≠ A.color z
      rw [A.propagate y (hy.symm ▸ hx), A.propagate z (hz.symm ▸ hx), hy, hz]
      intro he
      exact hyz (hbi x hy hz (congrArg Fin.val (Fin.succAbove_right_injective he)))
  · intro x y hy hyn hfx hyfx
    by_cases hx : x ∈ S
    · let v : S := ⟨x,hx⟩
      let w : S := ⟨f x,hS hx⟩
      have hvw : v ≠ w := fun h => hfx (congrArg Subtype.val h.symm)
      by_cases hys : y ∈ S
      · let z : S := ⟨y,hys⟩
        have hvz : v ≠ z := fun h => hyn (congrArg Subtype.val h.symm)
        have hzw : z ≠ w := fun h => hyfx (congrArg Subtype.val h)
        rw [hin hy hvz, hout rfl hvw]
        exact hcp v z w _ _ hzw
      · intro he
        exact havoids hys (v := v) hy ⟨w, (singleMapDigraph_adj d _ _).mpr
          ⟨hvw,.inl rfl⟩, (hout rfl hvw).symm.trans he.symm⟩
    · change A.color y ≠ A.color x
      rw [A.propagate y (hy.symm ▸ hx), hy]
      exact Fin.succAbove_ne _ _

end BorelGraphMission
end

/- From BorelGraphMission.EdgeSharpExample. -/

section
/-! A countable example realizing the degree lower bound. -/

namespace BorelGraphMission

open Function Set

universe u

private abbrev HeightSpace (n : ℕ) := ULift.{u} ((Fin n → ℤ) × ℕ)

private def heightMap {n : ℕ} (k : ℕ) (i : Fin n) (x : HeightSpace.{u} n) :
    HeightSpace.{u} n :=
  ⟨(x.down.1 + integerBasisVector i, x.down.2 / k)⟩

private theorem heightMap_commute {n : ℕ} (k : ℕ) (i j : Fin n) :
    Function.Commute (heightMap.{u} k i) (heightMap k j) := by
  intro x
  apply ULift.ext
  apply Prod.ext
  · change x.down.1 + integerBasisVector j + integerBasisVector i =
      x.down.1 + integerBasisVector i + integerBasisVector j
    ac_rfl
  · rfl

private def heightFiberEquiv {n k : ℕ} (hk : 0 < k) (i : Fin n) (x : HeightSpace.{u} n) :
    Fin k ≃ {y : HeightSpace.{u} n // heightMap k i y = x} where
  toFun r := ⟨⟨(x.down.1 - integerBasisVector i, k * x.down.2 + r.val)⟩, by
    apply ULift.ext
    apply Prod.ext
    · exact sub_add_cancel _ _
    · change (k * x.down.2 + r.val) / k = x.down.2
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, Nat.add_zero]⟩
  invFun y := ⟨y.val.down.2 % k, Nat.mod_lt _ hk⟩
  left_inv r := by
    apply Fin.ext
    exact (Nat.mul_add_mod k x.down.2 r.val).trans (Nat.mod_eq_of_lt r.isLt)
  right_inv y := by
    have he := congrArg ULift.down y.property
    have hh : y.val.down.1 + integerBasisVector i = x.down.1 := congrArg Prod.fst he
    have hm : y.val.down.2 / k = x.down.2 := congrArg Prod.snd he
    apply Subtype.ext
    apply ULift.ext
    apply Prod.ext
    · exact (eq_sub_of_add_eq hh).symm
    · change k * x.down.2 + y.val.down.2 % k = y.val.down.2
      rw [← hm, add_comm, Nat.mod_add_div]

private theorem heightMap_exact {n k : ℕ} (hk : 0 < k) (i : Fin n) :
    HasExactFibers (heightMap.{u} k i) k := by
  intro x
  change ENat.card {y : HeightSpace.{u} n // heightMap k i y = x} = k
  rw [← ENat.card_congr (heightFiberEquiv hk i x), ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]

private theorem heightMap_iterate {n : ℕ} (k m : ℕ) (i j : Fin n) (x : HeightSpace.{u} n) :
    ((heightMap k i)^[m] x).down.1 j = x.down.1 j + if j = i then (m : ℤ) else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change ((heightMap k i)^[m] x).down.1 j + integerBasisVector i j =
      x.down.1 j + if j = i then ((m + 1 : ℕ) : ℤ) else 0
    rw [ih]
    by_cases he : j = i <;> simp [integerBasisVector, he, add_assoc]

private theorem heightMap_fold {n : ℕ} (k : ℕ) (a : Fin n → ℕ) (l : List (Fin n))
    (hl : l.Nodup) (j : Fin n) (x : HeightSpace.{u} n) :
    (l.foldr (fun i t => (heightMap k i)^[a i] ∘ t) id x).down.1 j =
      x.down.1 j + if j ∈ l then (a j : ℤ) else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hs := List.nodup_cons.mp hl
    rw [List.foldr_cons, Function.comp_apply, heightMap_iterate, ih hs.2]
    by_cases hj : j = i
    · subst j
      simp [hs.1]
    · simp [hj]

private theorem heightMap_free {n : ℕ} (k : ℕ) (x : HeightSpace.{u} n) :
    x ∈ forwardFree (heightMap k) := by
  intro a b hab
  funext j
  have h (c : Fin n → ℕ) :
      (iterateTuple (heightMap k) c x).down.1 j = x.down.1 j + (c j : ℤ) := by
    unfold iterateTuple
    simpa using heightMap_fold k c (List.finRange n) (List.nodup_finRange n) j x
  have hh : (iterateTuple (heightMap k) a x).down.1 j =
      (iterateTuple (heightMap k) b x).down.1 j := congrArg (fun y => y.down.1 j) hab
  rw [h, h] at hh
  omega

theorem uniformEdgeBound_degree_lower (n k q : ℕ) (hk : 0 < k)
    (h : UniformEdgeBound.{u} n k q) : n * (k + 1) ≤ q := by
  have hb (i : Fin n) : FiberBound (heightMap.{u} k i) k :=
    fun y => (heightMap_exact hk i y).le
  have hc := h (HeightSpace.{u} n) (heightMap.{u} k) (fun i => measurable_of_countable _)
    (heightMap_commute k) hb
  let x : HeightSpace.{u} n := ⟨(0, 0)⟩
  let y : forwardFree (heightMap k) := ⟨x, heightMap_free k x⟩
  have hdeg := freeNeighbor_encard_exact (heightMap.{u} k) (heightMap_commute k) (heightMap_exact hk) y
  have hl := neighbor_encard_le_edge_palette hc y
  rw [hdeg] at hl
  exact_mod_cast hl

end BorelGraphMission
end

/- From BorelGraphMission.EdgeBounds. -/

section
/-! Assemble the bounds from the single-map coloring and the integer-action coloring. -/

namespace BorelGraphMission

open Function Set

universe u v

theorem HasBorelEdgeColoring.pullback {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] {D : Digraph X} {E : Digraph Y} {q : ℕ}
    (hc : HasBorelEdgeColoring E q) (e : X → Y) (hem : Measurable e) (hei : Injective e)
    (he : ∀ {x y : X}, D.Adj x y → E.Adj (e x) (e y)) :
    HasBorelEdgeColoring D q := by
  obtain ⟨c, hcm, hcs, hcp⟩ := hc
  let p (t : OrderedEdge D) : OrderedEdge E :=
    ⟨(e t.val.1,e t.val.2), he t.property⟩
  have hpm : Measurable p := by
    change Measurable (fun t : {r : X × X | D.Adj r.1 r.2} =>
      (⟨(e t.val.1,e t.val.2), he t.property⟩ : {r : Y × Y | E.Adj r.1 r.2}))
    have ht : Measurable (Subtype.val : OrderedEdge D → X × X) := measurable_subtype_coe
    exact ((hem.comp ht.fst).prodMk (hem.comp ht.snd)).subtype_mk
  exact ⟨c ∘ p, hcm.comp hpm, fun t => hcs (p t),
    fun x y z hxy hxz hne => hcp (e x) (e y) (e z) (he hxy) (he hxz)
      (fun h => hne (hei h))⟩

theorem fiberBound_one_injective {X : Type u} {f : X → X} (hf : FiberBound f 1) :
    Injective f := by
  intro x y he
  exact (Set.encard_le_one_iff.mp (hf (f y))) x y he rfl

def FiniteDegreeBorelColoring : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (D : Digraph X), D.IsBorel → (d : ℕ) →
      (∀ x : X, ({y : X | D.Adj x y} : Set X).encard ≤ d) → D.HasColoring (d + 1)

def IntegerActionEdgeColoring : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y] (n : ℕ), 2 ≤ n →
    ∀ A : FreeBorelIntegerAction n Y,
    HasBorelEdgeColoring (mapDigraph (fun i : Fin n => A.act (integerBasisVector i))) (2 * n)

theorem uniformEdgeBound_of_integerActionEdgeColoring (hW : IntegerActionEdgeColoring.{u})
    (n : ℕ) (hn : 2 ≤ n) : UniformEdgeBound.{u} n 1 (2 * n) := by
  intro X mX sX f hf hcomm hbound
  obtain ⟨Y,mY,sY,A,e,closed,hem,hei,he⟩ :=
    commuting_injections_extend f hf (fun i => fiberBound_one_injective (hbound i)) hcomm
  letI : MeasurableSpace Y := mY
  letI : StandardBorelSpace Y := sY
  have hc := hW n hn A
  apply hc.pullback e hem hei
  intro x y hxy
  have hArc {x y : forwardFree f} (h : ((mapDigraph f).induce (forwardFree f)).Arc x y) :
      (mapDigraph (fun i : Fin n => A.act (integerBasisVector i))).Arc (e x) (e y) := by
    obtain ⟨hne,i,hi⟩ := h
    have h' : (⟨f i x.val, closed i x⟩ : forwardFree f) = y := Subtype.ext hi
    exact ⟨fun h => hne (congrArg Subtype.val (hei h)), i, (he i x).symm.trans (congrArg e h')⟩
  exact hxy.imp hArc hArc

theorem uniformEdgeBound_one_one (hKST : FiniteDegreeBorelColoring.{u}) :
    UniformEdgeBound.{u} 1 1 3 := by
  intro X mX sX f hf _ hbound
  have h : f = (fun _ : Fin 1 => f 0) := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  have hc := edge_coloring_three_of_degreeTwo hKST (singleMapDigraph (f 0))
    (singleMapDigraph_borel _ (hf 0))
    (singleMapDigraph_degree_le_two _ (fiberBound_one_injective (hbound 0)))
  have h' : mapDigraph f = singleMapDigraph (f 0) := congrArg mapDigraph h
  rw [h']
  exact hc.induce _

theorem borel_edge_color_sum_of_kst (hKST : FiniteDegreeBorelColoring.{u})
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {n : ℕ} (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (k : Fin n → ℕ) (hk : ∀ i, 2 ≤ k i) (hbound : ∀ i, FiberBound (f i) (k i)) :
    HasBorelEdgeColoring (mapDigraph f) (∑ i, (k i + 1)) :=
  edge_coloring_of_single_colorings f hf (fun i => k i + 1)
    (fun i => borel_edge_color_one_of_kst hKST (f i) (hf i) (k i) (hk i) (hbound i))

theorem borel_edge_color_uniform_full_of_kst (hKST : FiniteDegreeBorelColoring.{u})
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {n k : ℕ} (hk : 2 ≤ k)
    (f : Fin n → X → X) (hf : ∀ i, Measurable (f i)) (hbound : ∀ i, FiberBound (f i) k) :
    HasBorelEdgeColoring (mapDigraph f) (n * (k + 1)) := by
  simpa using borel_edge_color_sum_of_kst hKST f hf (fun _ => k) (fun _ => hk) hbound

theorem uniformEdgeBound_upper_of_integerActionEdgeColoring
    (hKST : FiniteDegreeBorelColoring.{u}) (hW : IntegerActionEdgeColoring.{u})
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    UniformEdgeBound.{u} n k (max 3 (n * (k + 1))) := by
  by_cases h : 2 ≤ k
  · intro X mX sX f hf _ hbound
    exact ((borel_edge_color_uniform_full_of_kst hKST h f hf hbound).induce _).mono (le_max_right _ _)
  · have h1 : k = 1 := by omega
    subst k
    by_cases h2 : 2 ≤ n
    · have hc := uniformEdgeBound_of_integerActionEdgeColoring hW n h2
      intro X mX sX f hf hcomm hbound
      exact (hc X f hf hcomm hbound).mono (by simp [mul_comm])
    · have hn1 : n = 1 := by omega
      subst n
      simpa using uniformEdgeBound_one_one hKST

private theorem three_le_degree {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hne : (n,k) ≠ (1,1)) : 3 ≤ n * (k + 1) := by
  by_cases hn1 : n = 1
  · subst n
    have hk1 : k ≠ 1 := fun h => hne (by rw [h])
    simp
    omega
  · have h2 : 2 ≤ n := by omega
    have hk2 : 2 ≤ k+1 := by omega
    have h4 := Nat.mul_le_mul h2 hk2
    omega

theorem sharp_borel_edge_bound_of_integerActionEdgeColoring
    (hKST : FiniteDegreeBorelColoring.{u}) (hW : IntegerActionEdgeColoring.{u})
    (hOne : ¬ UniformEdgeBound.{u} 1 1 2)
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (∀ q : ℕ, UniformEdgeBound.{u} n k q ↔ max 3 (n * (k + 1)) ≤ q) ∧
    (2 ≤ k → ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X]
      (f : Fin n → X → X), (∀ i, Measurable (f i)) → (∀ i, FiberBound (f i) k) →
      HasBorelEdgeColoring (mapDigraph f) (n * (k + 1))) := by
  refine ⟨fun q => ?_, fun hk X _ _ f hf hbound =>
    borel_edge_color_uniform_full_of_kst hKST hk f hf hbound⟩
  constructor
  · intro h
    have hh := uniformEdgeBound_degree_lower n k q hk h
    refine max_le ?_ hh
    by_cases hkn : (n, k) = (1, 1)
    · have hn1 := congrArg Prod.fst hkn
      have hk1 := congrArg Prod.snd hkn
      change n = 1 at hn1
      change k = 1 at hk1
      subst n k
      by_contra! hq
      apply hOne
      intro X mX sX f hf hcomm hbound
      exact (h X f hf hcomm hbound).mono (by omega)
    · exact (three_le_degree hn hk hkn).trans hh
  · intro h X mX sX f hf hcomm hbound
    exact ((uniformEdgeBound_upper_of_integerActionEdgeColoring hKST hW n k hn hk)
      X f hf hcomm hbound).mono h

theorem exact_fibers_regular_free_part_of_integerActionEdgeColoring
    (hKST : FiniteDegreeBorelColoring.{u}) (hW : IntegerActionEdgeColoring.{u})
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (f : Fin n → X → X) (hf : ∀ i, Measurable (f i))
    (hcomm : ∀ i j, Function.Commute (f i) (f j))
    (hexact : ∀ i, HasExactFibers (f i) k) (hfree : (forwardFree f).Nonempty) :
    (∀ x : forwardFree f,
      ({y | ((mapDigraph f).induce (forwardFree f)).Adj x y} : Set (forwardFree f)).encard =
        n * (k + 1)) ∧
    ((n, k) ≠ (1, 1) → ∀ q : ℕ,
      HasBorelEdgeColoring ((mapDigraph f).induce (forwardFree f)) q ↔ n * (k + 1) ≤ q) := by
  have hdeg := freeNeighbor_encard_exact f hcomm hexact
  refine ⟨hdeg, fun hne q => ⟨?_,?_⟩⟩
  · intro hc
    obtain ⟨x,hx⟩ := hfree
    have hh := neighbor_encard_le_edge_palette hc ⟨x,hx⟩
    rw [hdeg] at hh
    exact_mod_cast hh
  · intro hq
    have hb (i : Fin n) : FiberBound (f i) k := fun y => (hexact i y).le
    have hc := uniformEdgeBound_upper_of_integerActionEdgeColoring hKST hW n k hn hk
      X f hf hcomm hb
    apply hc.mono
    exact max_le ((three_le_degree hn hk hne).trans hq) hq

end BorelGraphMission
end

/- From BorelGraphMission.BernoulliShift. -/

section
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

/- From BorelGraphMission.Bernoulli. -/

section
namespace BorelGraphMission

open MeasureTheory Set

private def rankOneGen : FreeGroup (Fin 1) := FreeGroup.of 0

private theorem rankOneOdd_injective :
    Function.Injective (fun n : ℕ => rankOneGen ^ (2 * n + 1)) := by
  have hgen : FreeGroup.mulEquivIntOfUnique rankOneGen = Multiplicative.ofAdd (1 : ℤ) := by
    simp [rankOneGen, FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
  intro a b hab
  have h := congrArg (fun g : FreeGroup (Fin 1) =>
    (FreeGroup.mulEquivIntOfUnique g).toAdd) hab
  simp only [map_pow, hgen, Int.toAdd_pow] at h
  change (1 : ℤ) * ((2 * a + 1 : ℕ) : ℤ) = 1 * ((2 * b + 1 : ℕ) : ℤ) at h
  omega

private theorem binaryFreePart_rankOne_dense : Dense (binaryFreePart 1) := by
  classical
  haveI : Infinite (FreeGroup (Fin 1)) := Infinite.of_injective _ rankOneOdd_injective
  haveI : Countable (FreeGroup (Fin 1)) :=
    Countable.of_equiv ℤ FreeGroup.equivIntOfUnique.symm
  let moved (g : {g : FreeGroup (Fin 1) // g ≠ 1}) : Set (BinaryShift 1) :=
    {x | binaryRightShift g.val x ≠ x}
  have heq : binaryFreePart 1 = ⋂ g, moved g := by
    ext x
    simp [binaryFreePart, moved, Subtype.forall]
  rw [heq]
  refine dense_iInter_of_isOpen (fun g => ?_) fun g => ?_
  · exact isOpen_ne_fun (binaryRightShift_continuous g.val) continuous_id
  · rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp hU x hx
    obtain ⟨a, ha⟩ := (I ∪ I.image (fun i => i * g.val⁻¹)).exists_notMem
    have haI : a ∉ I := fun hai => ha (Finset.mem_union_left _ hai)
    have hagI : a * g.val ∉ I := by
      intro hag
      apply ha
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hag, ?_⟩)
      simp
    have hne : a * g.val ≠ a := fun h =>
      g.property (mul_left_cancel (b := g.val) (c := 1) (h.trans (mul_one a).symm))
    let y : BinaryShift 1 := fun i => if i = a then true else if i = a * g.val then false else x i
    refine ⟨y, hI (fun i hi => ?_), fun hfixed => ?_⟩
    · have hi₁ : i ≠ a := fun h => haI (h ▸ hi)
      have hi₂ : i ≠ a * g.val := fun h => hagI (h ▸ hi)
      simpa [y, hi₁, hi₂] using (hu i hi).2
    · have := congrFun hfixed a
      simp [binaryRightShift, y, hne] at this

private theorem binaryFreePart_rankOne_gdelta : IsGδ (binaryFreePart 1) := by
  haveI : Countable (FreeGroup (Fin 1)) :=
    Countable.of_equiv ℤ FreeGroup.equivIntOfUnique.symm
  let moved (g : {g : FreeGroup (Fin 1) // g ≠ 1}) : Set (BinaryShift 1) :=
    {x | binaryRightShift g.val x ≠ x}
  have heq : binaryFreePart 1 = ⋂ g, moved g := by
    ext x
    simp [binaryFreePart, moved, Subtype.forall]
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun g => isOpen_ne_fun (binaryRightShift_continuous g.val) continuous_id

private theorem rankOneOdd_overlap (U : Set (binaryFreePart 1)) (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ k : ℕ, (U ∩ freeShift (rankOneGen ^ (2 * k + 1)) ⁻¹' U).Nonempty := by
  classical
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hx⟩ := hne
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp hV x.val hx
  let T := ((I : Set (FreeGroup (Fin 1))) ×ˢ (I : Set (FreeGroup (Fin 1)))).image
    (fun ij => ij.1⁻¹ * ij.2)
  have hT : T.Finite := (I.finite_toSet.prod I.finite_toSet).image _
  obtain ⟨g, ⟨k, rfl⟩, hg⟩ := (infinite_range_of_injective rankOneOdd_injective).exists_notMem_finite hT
  let g := rankOneGen ^ (2 * k + 1)
  have hdisj (i : FreeGroup (Fin 1)) (hi : i ∈ I) : i * g ∉ I := by
    intro hig
    apply hg
    refine ⟨(i, i * g), ⟨hi, hig⟩, ?_⟩
    simp [g]
  let y : BinaryShift 1 := fun i => if i ∈ I then x.val i else x.val (i * g⁻¹)
  have hy₁ : y ∈ V := hI fun i hi => by
    change i ∈ I at hi
    simpa [y, hi] using (hu i hi).2
  have hy₂ : binaryRightShift g y ∈ V := hI fun i hi => by
    simpa [binaryRightShift, y, hdisj i hi] using (hu i hi).2
  obtain ⟨z, hz, hzfree⟩ := binaryFreePart_rankOne_dense.inter_open_nonempty
    (V ∩ binaryRightShift g ⁻¹' V) (hV.inter (hV.preimage (binaryRightShift_continuous g)))
    ⟨y, hy₁, hy₂⟩
  exact ⟨k, ⟨⟨z, hzfree⟩, hz.1, hz.2⟩⟩

/-- Wang, Theorem 5.1, negative Baire assertion in rank one. -/
theorem freeShiftRankOneNoBaireKernel :
    ¬ ∃ A : Set (binaryFreePart 1), HasBaireProperty A ∧ (binaryFreeShiftDigraph 1).IsKernel A := by
  classical
  haveI : BaireSpace (binaryFreePart 1) :=
    binaryFreePart_rankOne_gdelta.baireSpace_of_dense binaryFreePart_rankOne_dense
  rintro ⟨A, ⟨U, hU, hM⟩, hK⟩
  have hflip (x : binaryFreePart 1) : x ∈ A ↔ freeShift rankOneGen x ∉ A := by
    constructor
    · intro hx hy
      exact hK.1 hx hy ⟨0, rfl⟩
    · intro hy
      obtain ⟨l, hl, w, _, hw0, hwlast, hArc⟩ := hK.2 x
      have hLength : l = 0 ∨ l = 1 := by omega
      rcases hLength with rfl | rfl
      · exact hw0 ▸ hwlast
      · obtain ⟨i, hi⟩ := hArc 0
        have heq : freeShift rankOneGen x = w 1 := by
          apply Subtype.ext
          have hi₀ : i = 0 := Subsingleton.elim _ _
          simpa only [freeShift, rankOneGen, hi₀, ← hw0] using hi
        exact (hy (heq.symm ▸ hwlast)).elim
  have htwice (x : binaryFreePart 1) : freeShift (rankOneGen ^ 2) x ∈ A ↔ x ∈ A := by
    rw [pow_two, ← freeShift_mul]
    have h₁ := hflip x
    have h₂ := hflip (freeShift rankOneGen x)
    tauto
  have heven (k : ℕ) (x : binaryFreePart 1) :
      freeShift (rankOneGen ^ (2 * k)) x ∈ A ↔ x ∈ A := by
    induction k with
    | zero => simp [freeShift_one]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, ← freeShift_mul, htwice, ih]
  have hodd (k : ℕ) (x : binaryFreePart 1) :
      freeShift (rankOneGen ^ (2 * k + 1)) x ∈ A ↔ x ∉ A := by
    rw [pow_add, pow_one, ← freeShift_mul, heven]
    have h := hflip x
    tauto
  obtain hne | he : U.Nonempty ∨ U = ∅ := Or.comm.mp U.eq_empty_or_nonempty
  · obtain ⟨k, hW⟩ := rankOneOdd_overlap U hU hne
    let T := freeShiftHomeomorph (rankOneGen ^ (2 * k + 1))
    have hop := hU.inter (hU.preimage T.continuous)
    have hM' := hM.preimage_of_isOpenMap T.continuous T.isOpenMap
    apply not_isMeagre_of_isOpen hop hW
    apply (hM.union hM').mono
    intro x hx
    by_cases hxa : x ∈ A
    · exact Or.inr (Or.inr ⟨hx.2, (hodd k x).not.mpr (not_not_intro hxa)⟩)
    · exact Or.inl (Or.inr ⟨hx.1, hxa⟩)
  · subst U
    have hmA : IsMeagre A := by simpa using hM
    let T := freeShiftHomeomorph rankOneGen
    have hmT := hmA.preimage_of_isOpenMap T.continuous T.isOpenMap
    have hne : (univ : Set (binaryFreePart 1)).Nonempty := by
      obtain ⟨x, hx⟩ := binaryFreePart_rankOne_dense.nonempty
      exact ⟨⟨x, hx⟩, trivial⟩
    apply not_isMeagre_of_isOpen isOpen_univ hne
    apply (hmA.union hmT).mono
    intro x _
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr (not_not.mp (mt (hflip x).mpr hx))

end BorelGraphMission
end

/- From BorelGraphMission.KernelGeometry. -/

section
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

/- From BorelGraphMission.EdgeRankOne. -/

section
/-! A Borel two-edge-coloring of a bilateral shift would give a Baire kernel. -/

namespace BorelGraphMission

open Function Set Topology

universe u

private def rankOneStep : FreeGroup (Fin 1) := FreeGroup.of 0

private abbrev RankOneSpace := binaryFreePart 1

private abbrev RankOneLift := ULift.{u} RankOneSpace

private def rankOneShift (x : RankOneLift.{u}) : RankOneLift.{u} :=
  ⟨freeShift rankOneStep x.down⟩

private theorem rankOneStep_pow_inj : Injective (fun m : ℕ => rankOneStep ^ m) := by
  have hgen : FreeGroup.mulEquivIntOfUnique rankOneStep = Multiplicative.ofAdd (1 : ℤ) := by
    simp [rankOneStep, FreeGroup.mulEquivIntOfUnique, FreeGroup.equivIntOfUnique]
  intro a b he
  have hh := congrArg (fun w : FreeGroup (Fin 1) => (FreeGroup.mulEquivIntOfUnique w).toAdd) he
  simp only [map_pow, hgen, Int.toAdd_pow] at hh
  change (1 : ℤ) * (a : ℤ) = 1 * (b : ℤ) at hh
  omega

private theorem rankOneShift_iterate (m : ℕ) (x : RankOneLift.{u}) :
    (rankOneShift^[m] x).down = freeShift (rankOneStep ^ m) x.down := by
  induction m with
  | zero => simp [freeShift_one]
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← freeShift_mul]
    change freeShift rankOneStep (rankOneShift^[m] x).down = _
    rw [ih]

private theorem rankOneShift_free (x : RankOneLift.{u}) :
    x ∈ forwardFree (fun _ : Fin 1 => rankOneShift) := by
  intro a b he
  have he' : rankOneShift^[a 0] x = rankOneShift^[b 0] x := he
  have h := congrArg ULift.down he'
  rw [rankOneShift_iterate, rankOneShift_iterate] at h
  have hh := congrArg (freeShift ((rankOneStep ^ (b 0))⁻¹)) h
  rw [freeShift_mul, freeShift_mul, inv_mul_cancel, freeShift_one] at hh
  have hgroup : (rankOneStep ^ (b 0))⁻¹ * (rankOneStep ^ (a 0)) = 1 := by
    by_contra hg
    exact x.down.property _ hg (congrArg Subtype.val hh)
  have hpow : rankOneStep ^ (a 0) = rankOneStep ^ (b 0) := (inv_mul_eq_one.mp hgroup).symm
  funext i
  rw [Subsingleton.elim i (0 : Fin 1)]
  exact rankOneStep_pow_inj hpow

private theorem rankOneShift_inj : Injective (rankOneShift.{u}) := by
  intro x y h
  apply ULift.ext
  exact (freeShiftHomeomorph rankOneStep).injective (congrArg ULift.down h)

private theorem rankOneShift_ne (x : RankOneLift.{u}) : rankOneShift x ≠ x := by
  intro he
  exact x.down.property rankOneStep (FreeGroup.of_ne_one _)
    (congrArg (fun y : RankOneLift.{u} => y.down.val) he)

private theorem rankOneShift_ne_twice (x : RankOneLift.{u}) :
    rankOneShift (rankOneShift x) ≠ x := by
  intro he
  have hh := congrArg ULift.down he
  change freeShift rankOneStep (freeShift rankOneStep x.down) = x.down at hh
  rw [freeShift_mul, ← pow_two] at hh
  have hg : rankOneStep ^ 2 ≠ 1 := fun h =>
    (by decide : (2 : ℕ) ≠ 0) (rankOneStep_pow_inj (h.trans (pow_zero _).symm))
  exact x.down.property _ hg (congrArg Subtype.val hh)

theorem uniformEdgeBound_one_one_not_two : ¬ UniformEdgeBound.{u} 1 1 2 := by
  haveI : Countable (FreeGroup (Fin 1)) := Countable.of_equiv ℤ FreeGroup.equivIntOfUnique.symm
  have hFP : MeasurableSet (binaryFreePart 1) := by
    have he : binaryFreePart 1 =
        ⋂ g : {g : FreeGroup (Fin 1) | g ≠ 1}, {x | binaryRightShift g.val x ≠ x} := by
      ext x
      simp [binaryFreePart, Subtype.forall]
    rw [he]
    exact MeasurableSet.iInter fun g =>
      (measurableSet_eq_fun (binaryRightShift_continuous g.val).measurable measurable_id).compl
  have hStd : StandardBorelSpace RankOneSpace := hFP.standardBorel
  letI : StandardBorelSpace RankOneLift.{u} := by
    obtain ⟨t,b,p⟩ := hStd
    letI : TopologicalSpace RankOneSpace := t
    letI : BorelSpace RankOneSpace := b
    letI : PolishSpace RankOneSpace := p
    letI : PolishSpace RankOneLift.{u} := Homeomorph.ulift.isClosedEmbedding.polishSpace
    infer_instance
  have hm : Measurable (rankOneShift.{u}) :=
    (measurable_up : Measurable (ULift.up : RankOneSpace → RankOneLift.{u})).comp
      ((freeShiftHomeomorph rankOneStep).continuous.measurable.comp
      measurable_down)
  have hb : FiberBound (rankOneShift.{u}) 1 := fun y =>
    Set.encard_le_one_iff.mpr fun _ _ h₁ h₂ => rankOneShift_inj (h₁.trans h₂.symm)
  intro h
  let f (_ : Fin 1) := rankOneShift.{u}
  obtain ⟨c, hcm, hcs, hcp⟩ := h RankOneLift.{u} f (fun _ => hm)
    (fun _ _ => Function.Commute.refl _) (fun _ => hb)
  let D := (mapDigraph f).induce (forwardFree f)
  let lift (x : RankOneSpace) : forwardFree f := ⟨ULift.up x, rankOneShift_free (ULift.up x)⟩
  have hlift : Measurable lift :=
    (measurable_up : Measurable (ULift.up : RankOneSpace → RankOneLift.{u})).subtype_mk
  let T := freeShift rankOneStep
  have hT : Measurable T := (freeShiftHomeomorph rankOneStep).continuous.measurable
  have harc (x : RankOneSpace) : D.Arc (lift x) (lift (T x)) :=
    ⟨(rankOneShift_ne (ULift.up x)).symm, 0, rfl⟩
  let E (x : RankOneSpace) : OrderedEdge D := ⟨(lift x,lift (T x)), .inl (harc x)⟩
  have hE : Measurable E := by
    change Measurable (fun x : RankOneSpace =>
      (⟨(lift x,lift (T x)), .inl (harc x)⟩ : {e : forwardFree f × forwardFree f | D.Adj e.1 e.2}))
    exact (hlift.prodMk (hlift.comp hT)).subtype_mk
  let A : Set RankOneSpace := (c ∘ E) ⁻¹' {(0 : Fin 2)}
  have hA : MeasurableSet A := (hcm.comp hE) (measurableSet_singleton _)
  apply freeShiftRankOneNoBaireKernel
  refine ⟨A, ?_, ?_⟩
  · obtain ⟨U,hU,hAU⟩ := hA.residualEq_isOpen
    refine ⟨U,hU,Filter.mem_of_superset hAU ?_⟩
    intro x hx
    change (x ∈ A) = (x ∈ U) at hx
    intro he
    exact he.elim (fun h => h.2 (hx.mp h.1)) (fun h => h.2 (hx.mpr h.1))
  · have hd (x : RankOneSpace) : c (E x) ≠ c (E (T x)) := by
      have hne : lift x ≠ lift (T (T x)) := fun he =>
        rankOneShift_ne_twice (ULift.up x) (congrArg Subtype.val he.symm)
      have hh := hcp (lift (T x)) (lift x) (lift (T (T x))) (.inr (harc x)) (.inl (harc (T x))) hne
      have hs : c ⟨(lift (T x), lift x), .inr (harc x)⟩ = c (E x) := hcs (E x)
      rw [hs] at hh
      exact hh
    have harc' {x y : RankOneSpace} (h : (binaryFreeShiftDigraph 1).Arc x y) : T x = y := by
      obtain ⟨i,hi⟩ := h
      rw [Subsingleton.elim i (0 : Fin 1)] at hi
      exact Subtype.ext hi
    constructor
    · intro x y hx hy hxy
      exact hd x ((show c (E x) = 0 from hx).trans
        ((harc' hxy).symm ▸ (show c (E y) = 0 from hy)).symm)
    · intro x
      apply (binaryFreeShiftDigraph 1).reachesWithin_one_iff.mpr
      by_cases hx : x ∈ A
      · exact .inl hx
      · apply Or.inr
        refine ⟨T x, ?_, 0, rfl⟩
        by_contra hTx
        exact hd x ((Fin.eq_one_of_ne_zero _ hx).trans (Fin.eq_one_of_ne_zero _ hTx).symm)

end BorelGraphMission
end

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

/-- Weilacher's exact Borel edge coloring for free integer actions, with the
standard generators and rank at least two. -/
theorem integerGridColoring {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (n : ℕ) (hn : 2 ≤ n) (A : FreeBorelIntegerAction n X) :
    HasBorelEdgeColoring (mapDigraph (fun i : Fin n => A.act (integerBasisVector i))) (2 * n) := by
  obtain ⟨c,hm,hc⟩ := A.exists_measurable_portColoring hn
  exact A.hasBorelEdgeColoring_of_portColoring c hm hc

end BorelGraphMission
end

open BorelGraphMission

universe u

theorem solution (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    (∀ q : ℕ, UniformEdgeBound.{u} n k q ↔ max 3 (n * (k + 1)) ≤ q) ∧
    (2 ≤ k → ∀ (X : Type u) [MeasurableSpace X] [StandardBorelSpace X]
      (f : Fin n → X → X), (∀ i, Measurable (f i)) → (∀ i, FiberBound (f i) k) →
      HasBorelEdgeColoring (mapDigraph f) (n * (k + 1))) := by
  exact sharp_borel_edge_bound_of_integerActionEdgeColoring
    kst_borelColoring_of_degreeBound integerGridColoring uniformEdgeBound_one_one_not_two n k hn hk

#print axioms solution

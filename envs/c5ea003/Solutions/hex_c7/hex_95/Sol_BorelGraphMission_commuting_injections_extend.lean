-- Prove2me | solution 1 for BorelGraphMission.commuting_injections_extend
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-07T09:16:17.182401+00:00
-- url     : https://prove2.me/submissions/19efc0e7-25b5-4b80-ad94-2b7433f6205c

import Definitions.hex_e0.hex_5a.Def_BorelGraphMissionEdges
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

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

open BorelGraphMission

universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

theorem solution {n : ℕ} (f : Fin n → X → X)
    (hf : ∀ i, Measurable (f i)) (hinj : ∀ i, Function.Injective (f i))
    (hcomm : ∀ i j, Function.Commute (f i) (f j)) :
    ∃ (Y : Type u) (mY : MeasurableSpace Y),
      letI : MeasurableSpace Y := mY
      StandardBorelSpace Y ∧
      ∃ (A : FreeBorelIntegerAction n Y) (embed : forwardFree f → Y)
        (closed : ∀ (i : Fin n) (x : forwardFree f), f i x.val ∈ forwardFree f),
        Measurable embed ∧ Function.Injective embed ∧
        ∀ (i : Fin n) (x : forwardFree f),
          embed ⟨f i x.val, closed i x⟩ = A.act (integerBasisVector i) (embed x) :=
  BorelGraphMission.commuting_injections_extend f hf hinj hcomm

#print axioms solution

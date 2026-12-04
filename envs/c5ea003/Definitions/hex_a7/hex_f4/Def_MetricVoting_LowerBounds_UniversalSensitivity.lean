-- Prove2me | Definitions.hex_a7.hex_f4.Def_MetricVoting_LowerBounds_UniversalSensitivity
-- name    : MetricVoting_LowerBounds_UniversalSensitivity
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:30:47.643806+00:00
-- url     : https://prove2.me/theorems/a7f4572f-34a7-5f2e-9c63-b7b7097c9a57
-- title:
--   Universal deletion-sensitivity lower bound
-- statement:
--   This file formalizes the double-counting proof of
--   `prop:universal-one-over-n-lower`.  Instead of introducing a probability
--   space of random permutations, it averages over adjacent layers of the finite
--   Boolean lattice.  The incidence equivalence between
--   `(S, i in S)` and `(S \ {i}, i outside S \ {i})` is the finite form of the
--   conditioning argument in the manuscript.

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Subtype
import Definitions.hex_5e.hex_2b.Def_MetricVoting_LowerBounds_DeterministicSensitivity

/-!
# Universal deletion-sensitivity lower bound

This file formalizes the double-counting proof of
`prop:universal-one-over-n-lower`.  Instead of introducing a probability
space of random permutations, it averages over adjacent layers of the finite
Boolean lattice.  The incidence equivalence between
`(S, i in S)` and `(S \ {i}, i outside S \ {i})` is the finite form of the
conditioning argument in the manuscript.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal Classical

noncomputable section

namespace UniversalSensitivity

/-! ## Finite Boolean-lattice averages -/

/-- The `k`-element subsets of the canonical `n`-voter type. -/
abbrev Layer (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

/-- Incidences `(S,i)` with `i` inside a `k`-element subset. -/
abbrev Inside (n k : ℕ) := Σ S : Layer n k, {i : Fin n // i ∈ S.1}

/-- Incidences `(S,i)` with `i` outside a `k`-element subset. -/
abbrev Outside (n k : ℕ) := Σ S : Layer n k, {i : Fin n // i ∉ S.1}

/-- Every valid layer of a finite Boolean lattice is nonempty. -/
theorem layer_nonempty {n k : ℕ} (hk : k ≤ n) : Nonempty (Layer n k) := by
  classical
  have hsets : ((Finset.univ : Finset (Fin n)).powersetCard k).Nonempty := by
    apply Finset.powersetCard_nonempty_of_le
    simpa using hk
  obtain ⟨S, hS⟩ := hsets
  exact ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩⟩

/-- Erasing the distinguished inside element is a bijection from upper to
lower incidences of two adjacent layers. -/
def eraseIncidenceEquiv (n k : ℕ) : Inside n (k + 1) ≃ Outside n k where
  toFun x :=
    ⟨⟨x.1.1.erase x.2.1, by
        rw [Finset.card_erase_of_mem x.2.2, x.1.2]
        omega⟩,
      ⟨x.2.1, Finset.notMem_erase x.2.1 x.1.1⟩⟩
  invFun x :=
    ⟨⟨insert x.2.1 x.1.1, by
        rw [Finset.card_insert_of_notMem x.2.2, x.1.2]⟩,
      ⟨x.2.1, Finset.mem_insert_self x.2.1 x.1.1⟩⟩
  left_inv x := by
    rcases x with ⟨S, i⟩
    apply Sigma.ext
    · apply Subtype.ext
      exact Finset.insert_erase i.2
    · rw [Subtype.heq_iff_coe_eq]
      intro x
      change x ∈ insert i.1 (S.1.erase i.1) ↔ x ∈ S.1
      rw [Finset.insert_erase i.2]
  right_inv x := by
    rcases x with ⟨S, i⟩
    apply Sigma.ext
    · apply Subtype.ext
      exact Finset.erase_insert i.2
    · rw [Subtype.heq_iff_coe_eq]
      intro x
      change x ∉ (insert i.1 S.1).erase i.1 ↔ x ∉ S.1
      rw [Finset.erase_insert i.2]

/-- The number of voters outside a `k`-element set. -/
theorem card_outside_fiber {n k : ℕ} (S : Layer n k) :
    Fintype.card {i : Fin n // i ∉ S.1} = n - k := by
  rw [Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ S.1)]
  simp [S.2]

/-- The sum of a function of the underlying set over inside incidences
repeats every `k`-set exactly `k` times. -/
theorem sum_inside_base (n k : ℕ) (f : Finset (Fin n) → ℝ) :
    (∑ x : Inside n k, f x.1.1) =
      (k : ℝ) * ∑ S : Layer n k, f S.1 := by
  rw [Fintype.sum_sigma]
  calc
    (∑ S : Layer n k, ∑ _i : {i : Fin n // i ∈ S.1}, f S.1) =
        ∑ S : Layer n k, (k : ℝ) * f S.1 := by
      apply Finset.sum_congr rfl
      intro S _hS
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      simp [S.2]
    _ = (k : ℝ) * ∑ S : Layer n k, f S.1 := by
      rw [Finset.mul_sum]

/-- The cardinality of the inside-incidence type. -/
theorem card_inside (n k : ℕ) :
    Fintype.card (Inside n k) = k * Fintype.card (Layer n k) := by
  rw [Fintype.card_sigma]
  calc
    (∑ S : Layer n k, Fintype.card {i : Fin n // i ∈ S.1}) =
        ∑ _S : Layer n k, k := by
      apply Finset.sum_congr rfl
      intro S _hS
      simp [S.2]
    _ = k * Fintype.card (Layer n k) := by
      simp [Nat.mul_comm]

/-- The sum of a function of the underlying set over outside incidences
repeats every `k`-set exactly `n-k` times. -/
theorem sum_outside_base (n k : ℕ) (f : Finset (Fin n) → ℝ) :
    (∑ x : Outside n k, f x.1.1) =
      ((n - k : ℕ) : ℝ) * ∑ S : Layer n k, f S.1 := by
  rw [Fintype.sum_sigma]
  calc
    (∑ S : Layer n k, ∑ _i : {i : Fin n // i ∉ S.1}, f S.1) =
        ∑ S : Layer n k, ((n - k : ℕ) : ℝ) * f S.1 := by
      apply Finset.sum_congr rfl
      intro S _hS
      rw [Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.card_univ]
      rw [card_outside_fiber S]
    _ = ((n - k : ℕ) : ℝ) * ∑ S : Layer n k, f S.1 := by
      rw [Finset.mul_sum]

/-- The cardinality of the outside-incidence type. -/
theorem card_outside (n k : ℕ) :
    Fintype.card (Outside n k) = (n - k) * Fintype.card (Layer n k) := by
  calc
    Fintype.card (Outside n k) =
        ∑ S : Layer n k, Fintype.card {i : Fin n // i ∉ S.1} :=
      Fintype.card_sigma
    _ =
        ∑ _S : Layer n k, (n - k) := by
      refine Finset.sum_congr rfl ?_
      intro S _hS
      exact card_outside_fiber S
    _ = (n - k) * Fintype.card (Layer n k) := by
      simp [Nat.mul_comm]

/-- Arithmetic mean over a finite type.  It is used only when the indexing
type is nonempty. -/
def typeMean {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x : X, f x) / (Fintype.card X : ℝ)

/-- Mean of a function over the `k`th Boolean-lattice layer. -/
def layerMean (n k : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  typeMean (fun S : Layer n k ↦ f S.1)

/-- Mean over inside incidences. -/
def insideMean (n k : ℕ) (f : Inside n k → ℝ) : ℝ :=
  typeMean f

/-- Mean over outside incidences. -/
def outsideMean (n k : ℕ) (f : Outside n k → ℝ) : ℝ :=
  typeMean f

theorem insideMean_base_eq_layerMean {n k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ n)
    (f : Finset (Fin n) → ℝ) :
    insideMean n k (fun x ↦ f x.1.1) = layerMean n k f := by
  have hlayer : 0 < Fintype.card (Layer n k) :=
    Fintype.card_pos_iff.mpr (layer_nonempty hkN)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hlayer0 : (0 : ℝ) < Fintype.card (Layer n k) := by exact_mod_cast hlayer
  unfold insideMean layerMean typeMean
  rw [sum_inside_base, card_inside]
  push_cast
  field_simp

theorem outsideMean_base_eq_layerMean {n k : ℕ} (hk : k < n)
    (f : Finset (Fin n) → ℝ) :
    outsideMean n k (fun x ↦ f x.1.1) = layerMean n k f := by
  have hlayer : 0 < Fintype.card (Layer n k) :=
    Fintype.card_pos_iff.mpr (layer_nonempty hk.le)
  have hnk : 0 < n - k := Nat.sub_pos_of_lt hk
  have hnk0 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk
  have hlayer0 : (0 : ℝ) < Fintype.card (Layer n k) := by exact_mod_cast hlayer
  unfold outsideMean layerMean typeMean
  rw [sum_outside_base, card_outside]
  push_cast
  field_simp

/-- The common deleted-profile term has the same average whether an edge is
indexed by its upper endpoint or its lower endpoint. -/
theorem inside_deleted_mean_eq_outside_mean (n k : ℕ)
    (q : Fin n → Finset (Fin n) → ℝ) :
    insideMean n (k + 1)
        (fun x ↦ q x.2.1 (x.1.1.erase x.2.1)) =
      outsideMean n k (fun x ↦ q x.2.1 x.1.1) := by
  unfold insideMean outsideMean typeMean
  have hsum :
      (∑ x : Inside n (k + 1), q x.2.1 (x.1.1.erase x.2.1)) =
        ∑ x : Outside n k, q x.2.1 x.1.1 := by
    apply Fintype.sum_equiv (eraseIncidenceEquiv n k)
    intro x
    rfl
  have hcard := Fintype.card_congr (eraseIncidenceEquiv n k)
  rw [hsum, hcard]

theorem abs_typeMean_sub_le {X : Type*} [Fintype X] [Nonempty X]
    (f g : X → ℝ) :
    |typeMean f - typeMean g| ≤ typeMean (fun x ↦ |f x - g x|) := by
  have hcard : (0 : ℝ) < Fintype.card X := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  unfold typeMean
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hcard]
  apply div_le_div_of_nonneg_right _ hcard.le
  simpa using
    (Finset.abs_sum_le_sum_abs (fun x : X ↦ f x - g x) Finset.univ)

/-- Absolute discrepancy between a value on an `n`-voter subset profile and
the corresponding value after deleting voter `i`. -/
def deletionDiscrepancy {n : ℕ}
    (p : Finset (Fin n) → ℝ) (q : Fin n → Finset (Fin n) → ℝ)
    (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  |p S - q i (S.erase i)|

theorem deletionDiscrepancy_nonneg {n : ℕ}
    (p : Finset (Fin n) → ℝ) (q : Fin n → Finset (Fin n) → ℝ)
    (i : Fin n) (S : Finset (Fin n)) :
    0 ≤ deletionDiscrepancy p q i S :=
  abs_nonneg _

/-- The contradiction hypothesis `eq:lower-contradiction-assumption`. -/
def AllProperDeletionDiscrepanciesSmall {n : ℕ}
    (p : Finset (Fin n) → ℝ) (q : Fin n → Finset (Fin n) → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    (∑ i : Fin n, deletionDiscrepancy p q i S) <
      ((min S.card (n - S.card) : ℕ) : ℝ) / (2 * (n : ℝ))

theorem inside_discrepancy_mean_lt_half {n k : ℕ} (hn : 1 ≤ n)
    (hk0 : 1 ≤ k) (hkN : k < n)
    (p : Finset (Fin n) → ℝ) (q : Fin n → Finset (Fin n) → ℝ)
    (hsmall : AllProperDeletionDiscrepanciesSmall p q) :
    insideMean n k (fun x ↦ deletionDiscrepancy p q x.2.1 x.1.1) <
      1 / (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hkR : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk0)
  have hlayer : Nonempty (Layer n k) := layer_nonempty hkN.le
  have hlayerCard : (0 : ℝ) < Fintype.card (Layer n k) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Layer n k))
  have hfiber (S : Layer n k) :
      (∑ i : {i : Fin n // i ∈ S.1}, deletionDiscrepancy p q i.1 S.1) <
        (k : ℝ) / (2 * (n : ℝ)) := by
    have hnonempty : S.1.Nonempty := Finset.card_pos.mp (by omega)
    have hproper : S.1 ≠ Finset.univ := by
      intro hS
      have := S.2
      rw [hS] at this
      simp at this
      omega
    have hins :
        (∑ i : {i : Fin n // i ∈ S.1}, deletionDiscrepancy p q i.1 S.1) ≤
          ∑ i : Fin n, deletionDiscrepancy p q i S.1 := by
      calc
        _ = ∑ i ∈ S.1, deletionDiscrepancy p q i S.1 :=
          (Finset.sum_subtype S.1 (by simp)
            (fun i : Fin n ↦ deletionDiscrepancy p q i S.1)).symm
        _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)),
            deletionDiscrepancy p q i S.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S.1)
            (fun i _hi _hnot ↦ deletionDiscrepancy_nonneg p q i S.1)
        _ = _ := by simp
    have hcontra := hsmall S.1 hnonempty hproper
    have hmin :
        (((min S.1.card (n - S.1.card) : ℕ) : ℝ) / (2 * (n : ℝ))) ≤
          (k : ℝ) / (2 * (n : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (min_le_left S.1.card (n - S.1.card)).trans_eq S.2
    exact lt_of_le_of_lt hins (lt_of_lt_of_le hcontra hmin)
  have hsum :
      (∑ S : Layer n k,
          ∑ i : {i : Fin n // i ∈ S.1}, deletionDiscrepancy p q i.1 S.1) <
        ∑ _S : Layer n k, ((k : ℝ) / (2 * (n : ℝ))) := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun S _hS ↦ hfiber S)
  unfold insideMean typeMean
  rw [Fintype.sum_sigma, card_inside]
  push_cast
  have hden : (0 : ℝ) < (k : ℝ) * Fintype.card (Layer n k) :=
    mul_pos hkR hlayerCard
  apply (div_lt_iff₀ hden).2
  calc
    (∑ S : Layer n k,
        ∑ i : {i : Fin n // i ∈ S.1}, deletionDiscrepancy p q i.1 S.1) <
        ∑ _S : Layer n k, ((k : ℝ) / (2 * (n : ℝ))) := hsum
    _ = (1 / (2 * (n : ℝ))) *
        ((k : ℝ) * Fintype.card (Layer n k)) := by
      simp [div_eq_mul_inv]
      ring

theorem outside_discrepancy_mean_lt_half {n k : ℕ} (hn : 1 ≤ n)
    (hk0 : 0 < k) (hkN : k < n)
    (p : Finset (Fin n) → ℝ) (q : Fin n → Finset (Fin n) → ℝ)
    (hsmall : AllProperDeletionDiscrepanciesSmall p q) :
    outsideMean n k
        (fun x ↦ deletionDiscrepancy p q x.2.1 x.1.1) <
      1 / (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hnk : 0 < n - k := Nat.sub_pos_of_lt hkN
  have hnkR : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk
  have hlayer : Nonempty (Layer n k) := layer_nonempty hkN.le
  have hlayerCard : (0 : ℝ) < Fintype.card (Layer n k) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Layer n k))
  have hfiber (S : Layer n k) :
      (∑ i : {i : Fin n // i ∉ S.1}, deletionDiscrepancy p q i.1 S.1) <
        ((n - k : ℕ) : ℝ) / (2 * (n : ℝ)) := by
    have hnonempty : S.1.Nonempty := Finset.card_pos.mp (by omega)
    have hproper : S.1 ≠ Finset.univ := by
      intro hS
      have := S.2
      rw [hS] at this
      simp at this
      omega
    have hout :
        (∑ i : {i : Fin n // i ∉ S.1}, deletionDiscrepancy p q i.1 S.1) ≤
          ∑ i : Fin n, deletionDiscrepancy p q i S.1 := by
      calc
        _ = ∑ i ∈ (Finset.univ \ S.1), deletionDiscrepancy p q i S.1 :=
          (Finset.sum_subtype (Finset.univ \ S.1) (by intro i; simp)
            (fun i : Fin n ↦ deletionDiscrepancy p q i S.1)).symm
        _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)),
            deletionDiscrepancy p q i S.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (show (Finset.univ \ S.1) ⊆ (Finset.univ : Finset (Fin n)) from
              Finset.sdiff_subset)
            (fun i _hi _hnot ↦ deletionDiscrepancy_nonneg p q i S.1)
        _ = _ := by simp
    have hcontra := hsmall S.1 hnonempty hproper
    have hmin :
        (((min S.1.card (n - S.1.card) : ℕ) : ℝ) / (2 * (n : ℝ))) ≤
          ((n - k : ℕ) : ℝ) / (2 * (n : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (min_le_right S.1.card (n - S.1.card)).trans_eq
        (congrArg (n - ·) S.2)
    exact lt_of_le_of_lt hout (lt_of_lt_of_le hcontra hmin)
  have hsum :
      (∑ S : Layer n k,
          ∑ i : {i : Fin n // i ∉ S.1}, deletionDiscrepancy p q i.1 S.1) <
        ∑ _S : Layer n k, (((n - k : ℕ) : ℝ) / (2 * (n : ℝ))) := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun S _hS ↦ hfiber S)
  unfold outsideMean typeMean
  rw [Fintype.sum_sigma, card_outside]
  push_cast
  have hden : (0 : ℝ) < ((n - k : ℕ) : ℝ) * Fintype.card (Layer n k) :=
    mul_pos hnkR hlayerCard
  apply (div_lt_iff₀ hden).2
  calc
    (∑ S : Layer n k,
        ∑ i : {i : Fin n // i ∉ S.1}, deletionDiscrepancy p q i.1 S.1) <
        ∑ _S : Layer n k,
          (((n - k : ℕ) : ℝ) / (2 * (n : ℝ))) := hsum
    _ = (1 / (2 * (n : ℝ))) *
        (((n - k : ℕ) : ℝ) * Fintype.card (Layer n k)) := by
      simp [div_eq_mul_inv]
      ring

theorem inside_nonempty {n k : ℕ} (hk0 : 1 ≤ k) (hkN : k ≤ n) :
    Nonempty (Inside n k) := by
  rw [← Fintype.card_pos_iff, card_inside]
  exact Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hk0)
    (Fintype.card_pos_iff.mpr (layer_nonempty hkN))

theorem outside_nonempty {n k : ℕ} (hkN : k < n) :
    Nonempty (Outside n k) := by
  rw [← Fintype.card_pos_iff, card_outside]
  exact Nat.mul_pos (Nat.sub_pos_of_lt hkN)
    (Fintype.card_pos_iff.mpr (layer_nonempty hkN.le))

theorem inside_discrepancy_mean_full_eq_zero {n : ℕ}
    (p : Finset (Fin n) → ℝ) (q : Fin n → Finset (Fin n) → ℝ)
    (hfull : ∀ i : Fin n, deletionDiscrepancy p q i Finset.univ = 0) :
    insideMean n n (fun x ↦ deletionDiscrepancy p q x.2.1 x.1.1) = 0 := by
  have hx (x : Inside n n) : deletionDiscrepancy p q x.2.1 x.1.1 = 0 := by
    rcases x with ⟨⟨S, hcard⟩, ⟨i, hi⟩⟩
    change deletionDiscrepancy p q i S = 0
    have hS : S = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa using hcard
    subst S
    exact hfull i
  unfold insideMean typeMean
  simp_rw [hx]
  simp

theorem outside_discrepancy_mean_empty_eq_zero {n : ℕ}
    (p : Finset (Fin n) → ℝ) (q : Fin n → Finset (Fin n) → ℝ)
    (hempty : ∀ i : Fin n, deletionDiscrepancy p q i ∅ = 0) :
    outsideMean n 0 (fun x ↦ deletionDiscrepancy p q x.2.1 x.1.1) = 0 := by
  have hx (x : Outside n 0) : deletionDiscrepancy p q x.2.1 x.1.1 = 0 := by
    rcases x with ⟨⟨S, hcard⟩, ⟨i, hi⟩⟩
    change deletionDiscrepancy p q i S = 0
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst S
    exact hempty i
  unfold outsideMean typeMean
  simp_rw [hx]
  simp

/-- One adjacent pair of Boolean-lattice layer means moves by less than
`1/n` under the contradiction hypothesis. -/
theorem layerMean_step_lt_inv {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (p : Finset (Fin n) → ℝ) (q : Fin n → Finset (Fin n) → ℝ)
    (hempty : ∀ i : Fin n, deletionDiscrepancy p q i ∅ = 0)
    (hfull : ∀ i : Fin n, deletionDiscrepancy p q i Finset.univ = 0)
    (hsmall : AllProperDeletionDiscrepanciesSmall p q) :
    |layerMean n (k + 1) p - layerMean n k p| < 1 / (n : ℝ) := by
  letI : Nonempty (Inside n (k + 1)) := inside_nonempty (by omega) (by omega)
  letI : Nonempty (Outside n k) := outside_nonempty hk
  have hupper :
      |insideMean n (k + 1) (fun x ↦ p x.1.1) -
          insideMean n (k + 1) (fun x ↦ q x.2.1 (x.1.1.erase x.2.1))| ≤
        insideMean n (k + 1)
          (fun x ↦ deletionDiscrepancy p q x.2.1 x.1.1) := by
    exact abs_typeMean_sub_le _ _
  have hlower :
      |outsideMean n k (fun x ↦ q x.2.1 x.1.1) -
          outsideMean n k (fun x ↦ p x.1.1)| ≤
        outsideMean n k
          (fun x ↦ deletionDiscrepancy p q x.2.1 x.1.1) := by
    have h := abs_typeMean_sub_le
      (fun x : Outside n k ↦ q x.2.1 x.1.1)
      (fun x : Outside n k ↦ p x.1.1)
    apply h.trans_eq
    congr 1
    funext x
    rw [deletionDiscrepancy, Finset.erase_eq_of_notMem x.2.2, abs_sub_comm]
  have htransition :
      |layerMean n (k + 1) p - layerMean n k p| ≤
        insideMean n (k + 1)
            (fun x ↦ deletionDiscrepancy p q x.2.1 x.1.1) +
          outsideMean n k
            (fun x ↦ deletionDiscrepancy p q x.2.1 x.1.1) := by
    rw [← insideMean_base_eq_layerMean (k := k + 1) (by omega) (by omega),
      ← outsideMean_base_eq_layerMean hk]
    calc
      |insideMean n (k + 1) (fun x ↦ p x.1.1) -
          outsideMean n k (fun x ↦ p x.1.1)| ≤
          |insideMean n (k + 1) (fun x ↦ p x.1.1) -
            insideMean n (k + 1) (fun x ↦ q x.2.1 (x.1.1.erase x.2.1))| +
          |insideMean n (k + 1) (fun x ↦ q x.2.1 (x.1.1.erase x.2.1)) -
            outsideMean n k (fun x ↦ p x.1.1)| := abs_sub_le _ _ _
      _ = |insideMean n (k + 1) (fun x ↦ p x.1.1) -
            insideMean n (k + 1) (fun x ↦ q x.2.1 (x.1.1.erase x.2.1))| +
          |outsideMean n k (fun x ↦ q x.2.1 x.1.1) -
            outsideMean n k (fun x ↦ p x.1.1)| := by
        rw [inside_deleted_mean_eq_outside_mean]
      _ ≤ _ := add_le_add hupper hlower
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hn)
  have hhalf : (1 / (2 * (n : ℝ)) : ℝ) + 1 / (2 * (n : ℝ)) = 1 / n := by
    field_simp
    ring
  have hhalfPos : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  have hhalfLt : (1 / (2 * (n : ℝ)) : ℝ) < 1 / n := by
    rw [← hhalf]
    linarith
  by_cases hk0 : k = 0
  · subst k
    have hu := inside_discrepancy_mean_lt_half (n := n) (k := 1)
      (by omega) (by omega) (by omega) p q hsmall
    have hl := outside_discrepancy_mean_empty_eq_zero p q hempty
    rw [hl, add_zero] at htransition
    exact htransition.trans_lt (hu.trans hhalfLt)
  · by_cases hlast : k + 1 = n
    · have hu := inside_discrepancy_mean_full_eq_zero p q hfull
      have hl := outside_discrepancy_mean_lt_half (n := n) (k := k)
        (by omega) (by omega) hk p q hsmall
      rw [hlast] at htransition ⊢
      rw [hu, zero_add] at htransition
      exact htransition.trans_lt (hl.trans hhalfLt)
    · have hu := inside_discrepancy_mean_lt_half (n := n) (k := k + 1)
        (by omega) (by omega) (by omega) p q hsmall
      have hl := outside_discrepancy_mean_lt_half (n := n) (k := k)
        (by omega) (by omega) hk p q hsmall
      exact htransition.trans_lt (by rw [← hhalf]; exact add_lt_add hu hl)

theorem layerMean_zero {n : ℕ} (p : Finset (Fin n) → ℝ) (hp : p ∅ = 0) :
    layerMean n 0 p = 0 := by
  have hS (S : Layer n 0) : S.1 = ∅ := Finset.card_eq_zero.mp S.2
  unfold layerMean typeMean
  simp_rw [hS, hp]
  simp

theorem layerMean_top {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp : p Finset.univ = 1) :
    layerMean n n p = 1 := by
  have hS (S : Layer n n) : S.1 = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa using S.2
  unfold layerMean typeMean
  simp_rw [hS, hp]
  simp

/-- Abstract Boolean-lattice form of the universal lower bound. -/
theorem exists_proper_subset_large_deletionDiscrepancy
    {n : ℕ} (hn : 2 ≤ n)
    (p : Finset (Fin n) → ℝ) (q : Fin n → Finset (Fin n) → ℝ)
    (hp0 : p ∅ = 0) (hp1 : p Finset.univ = 1)
    (hempty : ∀ i : Fin n, deletionDiscrepancy p q i ∅ = 0)
    (hfull : ∀ i : Fin n, deletionDiscrepancy p q i Finset.univ = 0) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      ((min S.card (n - S.card) : ℕ) : ℝ) / (2 * (n : ℝ)) ≤
        ∑ i : Fin n, deletionDiscrepancy p q i S := by
  by_contra hexists
  have hsmall : AllProperDeletionDiscrepanciesSmall p q := by
    intro S hS0 hS1
    have hnot : ¬(((min S.card (n - S.card) : ℕ) : ℝ) /
        (2 * (n : ℝ)) ≤ ∑ i : Fin n, deletionDiscrepancy p q i S) := by
      intro hle
      exact hexists ⟨S, hS0, hS1, hle⟩
    exact lt_of_not_ge hnot
  let A : ℕ → ℝ := fun k ↦ layerMean n k p
  have hstep (k : ℕ) (hk : k < n) : |A (k + 1) - A k| < 1 / (n : ℝ) :=
    layerMean_step_lt_inv hn hk p q hempty hfull hsmall
  have hsumlt :
      (∑ k ∈ Finset.range n, |A (k + 1) - A k|) <
        ∑ _k ∈ Finset.range n, (1 / (n : ℝ)) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.nonempty_range_iff.mpr (by omega)
    · intro k hk
      exact hstep k (Finset.mem_range.mp hk)
  have htel :
      |A n - A 0| ≤ ∑ k ∈ Finset.range n, |A (k + 1) - A k| := by
    rw [← Finset.sum_range_sub A n]
    exact Finset.abs_sum_le_sum_abs (fun k ↦ A (k + 1) - A k) (Finset.range n)
  have hend : |A n - A 0| = 1 := by
    rw [show A n = 1 from layerMean_top p hp1,
      show A 0 = 0 from layerMean_zero p hp0]
    norm_num
  have hone : (∑ _k ∈ Finset.range n, (1 / (n : ℝ))) = 1 := by
    simp
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    field_simp
  rw [hend] at htel
  rw [hone] at hsumlt
  linarith

/-! ## Two-candidate subset profiles -/

/-- The profile in which exactly the voters in `S` rank `true` above
`false`. -/
@[reducible]
def subsetProfile (n : ℕ) (S : Finset (Fin n)) : Profile (Fin n) Bool :=
  fun i ↦ if i ∈ S then TwoCandidate.reverseBoolOrder else inferInstance

/-- The corresponding profile on the literal subtype left after deleting
`i`.  The set parameter still uses the original voter labels. -/
@[reducible]
def deletedSubsetProfile (n : ℕ) (i : Fin n) (T : Finset (Fin n)) :
    Profile {v : Fin n // v ≠ i} Bool :=
  fun v ↦ if v.1 ∈ T then TwoCandidate.reverseBoolOrder else inferInstance

theorem subsetProfile_delete_eq (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    (subsetProfile n S).delete i = deletedSubsetProfile n i (S.erase i) := by
  funext v
  simp [deletedSubsetProfile, Finset.mem_erase, v.2]

theorem subsetProfile_empty_unanimous (n : ℕ) (v : Fin n) :
    (subsetProfile n ∅).RanksAbove v false true := by
  change Preference.ranksAbove
    (if v ∈ (∅ : Finset (Fin n)) then TwoCandidate.reverseBoolOrder else inferInstance)
    false true
  simp
  rfl

theorem subsetProfile_univ_unanimous (n : ℕ) (v : Fin n) :
    (subsetProfile n Finset.univ).RanksAbove v true false := by
  change Preference.ranksAbove
    (if v ∈ (Finset.univ : Finset (Fin n)) then
      TwoCandidate.reverseBoolOrder else inferInstance) true false
  simp
  rfl

theorem deletedSubsetProfile_empty_unanimous (n : ℕ) (i : Fin n)
    (v : {v : Fin n // v ≠ i}) :
    (deletedSubsetProfile n i ∅).RanksAbove v false true := by
  change Preference.ranksAbove
    (if v.1 ∈ (∅ : Finset (Fin n)) then TwoCandidate.reverseBoolOrder else inferInstance)
    false true
  simp
  rfl

theorem deletedSubsetProfile_full_unanimous (n : ℕ) (i : Fin n)
    (v : {v : Fin n // v ≠ i}) :
    (deletedSubsetProfile n i ((Finset.univ : Finset (Fin n)).erase i)).RanksAbove
      v true false := by
  change Preference.ranksAbove
    (if v.1 ∈ (Finset.univ : Finset (Fin n)).erase i then
      TwoCandidate.reverseBoolOrder else inferInstance) true false
  simp [v.2]
  rfl

/-- Probability of candidate `true` on a full `n`-voter subset profile. -/
def fullTrueProbability (F : RuleFamily Bool) (n : ℕ)
    [Nonempty (Fin n)] (S : Finset (Fin n)) : ℝ :=
  Lottery.realMass (F.outcome (subsetProfile n S)) true

/-- Probability of candidate `true` after deleting voter `i`. -/
def deletedTrueProbability (F : RuleFamily Bool) (n : ℕ) (hn : 2 ≤ n)
    (i : Fin n) (T : Finset (Fin n)) : ℝ :=
  Lottery.realMass
    (@F.outcome {v : Fin n // v ≠ i}
      (DeterministicSensitivity.deletionFintype i)
      (DeterministicSensitivity.deletionNonempty (by simpa using hn) i)
      inferInstance inferInstance (deletedSubsetProfile n i T)) true

theorem deletedTrueProbability_erase_eq (F : RuleFamily Bool) (n : ℕ)
    [Nonempty (Fin n)] (hn : 2 ≤ n) (S : Finset (Fin n)) (i : Fin n) :
    deletedTrueProbability F n hn i (S.erase i) =
      Lottery.realMass
        (DeterministicSensitivity.deletionOutcome F (by simpa using hn)
          (subsetProfile n S) i) true := by
  unfold deletedTrueProbability DeterministicSensitivity.deletionOutcome
  rw [subsetProfile_delete_eq]

theorem endpoint_probabilities_of_finite_distortion
    (F : RuleFamily Bool) (hfinite : DeterministicSensitivity.HasFiniteDistortion F)
    (n : ℕ) [Nonempty (Fin n)] (hn : 2 ≤ n) :
    fullTrueProbability F n ∅ = 0 ∧
      fullTrueProbability F n Finset.univ = 1 ∧
      (∀ i : Fin n, deletedTrueProbability F n hn i ∅ = 0) ∧
      (∀ i : Fin n,
        deletedTrueProbability F n hn i ((Finset.univ : Finset (Fin n)).erase i) = 1) := by
  have hfullFalse : F.outcome (subsetProfile n ∅) = PMF.pure false := by
    exact TwoCandidate.unanimity_from_finite_distortion
      (RuleFamily.fixed (V := Fin n) F) (hfinite (V := Fin n))
      false true (by decide) (fun c ↦ by cases c <;> simp)
      (subsetProfile n ∅) (subsetProfile_empty_unanimous n)
  have hfullTrue : F.outcome (subsetProfile n Finset.univ) = PMF.pure true := by
    exact TwoCandidate.unanimity_from_finite_distortion
      (RuleFamily.fixed (V := Fin n) F) (hfinite (V := Fin n))
      true false (by decide) (fun c ↦ by cases c <;> simp)
      (subsetProfile n Finset.univ) (subsetProfile_univ_unanimous n)
  constructor
  · simp [fullTrueProbability, hfullFalse, Lottery.realMass]
  constructor
  · simp [fullTrueProbability, hfullTrue, Lottery.realMass]
  constructor
  · intro i
    letI : Fintype {v : Fin n // v ≠ i} :=
      DeterministicSensitivity.deletionFintype i
    letI : Nonempty {v : Fin n // v ≠ i} :=
      DeterministicSensitivity.deletionNonempty (by simpa using hn) i
    have hout :
        F.outcome (deletedSubsetProfile n i ∅) = PMF.pure false := by
      exact TwoCandidate.unanimity_from_finite_distortion
        (RuleFamily.fixed (V := {v : Fin n // v ≠ i}) F)
        (hfinite (V := {v : Fin n // v ≠ i}))
        false true (by decide) (fun c ↦ by cases c <;> simp)
        (deletedSubsetProfile n i ∅) (deletedSubsetProfile_empty_unanimous n i)
    simp [deletedTrueProbability, hout, Lottery.realMass]
  · intro i
    letI : Fintype {v : Fin n // v ≠ i} :=
      DeterministicSensitivity.deletionFintype i
    letI : Nonempty {v : Fin n // v ≠ i} :=
      DeterministicSensitivity.deletionNonempty (by simpa using hn) i
    have hout : F.outcome
        (deletedSubsetProfile n i ((Finset.univ : Finset (Fin n)).erase i)) =
          PMF.pure true := by
      exact TwoCandidate.unanimity_from_finite_distortion
        (RuleFamily.fixed (V := {v : Fin n // v ≠ i}) F)
        (hfinite (V := {v : Fin n // v ≠ i}))
        true false (by decide) (fun c ↦ by cases c <;> simp)
        (deletedSubsetProfile n i ((Finset.univ : Finset (Fin n)).erase i))
        (deletedSubsetProfile_full_unanimous n i)
    simp [deletedTrueProbability, hout, Lottery.realMass]

/-! ## The normalized two-location instance -/

/-- Coordinate placing each voter at the candidate ranked first in its
subset profile. -/
def subsetCoordinate (n : ℕ) (S : Finset (Fin n)) (x : Fin n ⊕ Bool) : ℝ :=
  match x with
  | Sum.inl v => if v ∈ S then 1 else 0
  | Sum.inr c => if c then 1 else 0

@[reducible]
def subsetPseudoMetricSpace (n : ℕ) (S : Finset (Fin n)) :
    PseudoMetricSpace (Fin n ⊕ Bool) :=
  PseudoMetricSpace.induced (subsetCoordinate n S) inferInstance

@[simp]
theorem pseudoDistance_subset (n : ℕ) (S : Finset (Fin n))
    (x y : Fin n ⊕ Bool) :
    pseudoDistance (subsetPseudoMetricSpace n S) x y =
      dist (subsetCoordinate n S x) (subsetCoordinate n S y) :=
  rfl

theorem subset_consistent (n : ℕ) (S : Finset (Fin n)) :
    PseudoMetricConsistent (subsetProfile n S) (subsetPseudoMetricSpace n S) := by
  intro v a b hab
  cases a <;> cases b
  · exact (Preference.ranksAbove_irrefl _ _ hab).elim
  · rw [pseudoDistance_subset, pseudoDistance_subset]
    change dist (if v ∈ S then (1 : ℝ) else 0) 0 ≤
      dist (if v ∈ S then 1 else 0) 1
    change @LT.lt Bool
      (if v ∈ S then TwoCandidate.reverseBoolOrder else inferInstance).toLT
      false true at hab
    by_cases hv : v ∈ S
    · rw [if_pos hv] at hab
      exact ((show ¬(@LT.lt Bool TwoCandidate.reverseBoolOrder.toLT false true) by decide)
        hab).elim
    · norm_num [hv]
  · rw [pseudoDistance_subset, pseudoDistance_subset]
    change dist (if v ∈ S then (1 : ℝ) else 0) 1 ≤
      dist (if v ∈ S then 1 else 0) 0
    change @LT.lt Bool
      (if v ∈ S then TwoCandidate.reverseBoolOrder else inferInstance).toLT
      true false at hab
    by_cases hv : v ∈ S
    · norm_num [hv]
    · rw [if_neg hv] at hab
      exact ((show ¬(@LT.lt Bool (inferInstance : LinearOrder Bool).toLT true false) by
        decide) hab).elim
  · exact (Preference.ranksAbove_irrefl _ _ hab).elim

/-- Consistent two-location metric for an arbitrary subset profile. -/
def subsetMetric (n : ℕ) (S : Finset (Fin n)) :
    ConsistentPseudoMetric (subsetProfile n S) where
  space := subsetPseudoMetricSpace n S
  consistent := subset_consistent n S

@[simp]
theorem subset_candidateDistance_false_true (n : ℕ) (S : Finset (Fin n)) :
    (subsetMetric n S).candidateDistance false true = 1 := by
  change pseudoDistance (subsetPseudoMetricSpace n S) (Sum.inr false) (Sum.inr true) = 1
  rw [pseudoDistance_subset]
  norm_num [subsetCoordinate]

@[simp]
theorem subset_voterCandidateDistance_false (n : ℕ) (S : Finset (Fin n))
    (v : Fin n) :
    (subsetMetric n S).voterCandidateDistance v false = if v ∈ S then 1 else 0 := by
  change pseudoDistance (subsetPseudoMetricSpace n S) (Sum.inl v) (Sum.inr false) = _
  rw [pseudoDistance_subset]
  by_cases hv : v ∈ S <;> simp [subsetCoordinate, hv]

@[simp]
theorem subset_voterCandidateDistance_true (n : ℕ) (S : Finset (Fin n))
    (v : Fin n) :
    (subsetMetric n S).voterCandidateDistance v true = if v ∈ S then 0 else 1 := by
  change pseudoDistance (subsetPseudoMetricSpace n S) (Sum.inl v) (Sum.inr true) = _
  rw [pseudoDistance_subset]
  by_cases hv : v ∈ S <;> simp [subsetCoordinate, hv]

theorem sum_mem_subset (n : ℕ) (S : Finset (Fin n)) :
    ∑ v : Fin n, (if v ∈ S then (1 : ℝ) else 0) = S.card := by
  classical
  rw [← Finset.sum_filter]
  simp

theorem sum_not_mem_subset (n : ℕ) (S : Finset (Fin n)) :
    ∑ v : Fin n, (if v ∈ S then (0 : ℝ) else 1) =
      ((n - S.card : ℕ) : ℝ) := by
  have hsum :
      (∑ v : Fin n, (if v ∈ S then (1 : ℝ) else 0)) +
          (∑ v : Fin n, (if v ∈ S then (0 : ℝ) else 1)) = n := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _v : Fin n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro v _hv
        split <;> norm_num
      _ = n := by simp
  have hcard : S.card ≤ n := by simpa using S.card_le_univ
  rw [sum_mem_subset] at hsum
  rw [Nat.cast_sub hcard]
  linarith

@[simp]
theorem subset_candidateSocialCost_false (n : ℕ) [Nonempty (Fin n)]
    (S : Finset (Fin n)) :
    candidateSocialCost (subsetMetric n S) false = (S.card : ℝ) / n := by
  unfold candidateSocialCost
  rw [show Fintype.card (Fin n) = n by simp]
  simp_rw [subset_voterCandidateDistance_false]
  rw [sum_mem_subset]

@[simp]
theorem subset_candidateSocialCost_true (n : ℕ) [Nonempty (Fin n)]
    (S : Finset (Fin n)) :
    candidateSocialCost (subsetMetric n S) true = ((n - S.card : ℕ) : ℝ) / n := by
  unfold candidateSocialCost
  rw [show Fintype.card (Fin n) = n by simp]
  simp_rw [subset_voterCandidateDistance_true]
  rw [sum_not_mem_subset]

/-- Exact optimum of the manuscript's two-location lower-bound instance. -/
theorem subset_optimalSocialCost (n : ℕ) [Nonempty (Fin n)]
    (S : Finset (Fin n)) :
    optimalSocialCost (subsetMetric n S) =
      min ((S.card : ℝ) / n) (((n - S.card : ℕ) : ℝ) / n) := by
  apply le_antisymm
  · rcases le_total ((S.card : ℝ) / n) (((n - S.card : ℕ) : ℝ) / n) with h | h
    · rw [min_eq_left h, ← subset_candidateSocialCost_false]
      exact optimalSocialCost_le (subsetMetric n S) false
    · rw [min_eq_right h, ← subset_candidateSocialCost_true]
      exact optimalSocialCost_le (subsetMetric n S) true
  · obtain ⟨c, hc⟩ := exists_optimalCandidate (subsetMetric n S)
    rw [← hc]
    cases c
    · rw [subset_candidateSocialCost_false]
      exact min_le_left _ _
    · rw [subset_candidateSocialCost_true]
      exact min_le_right _ _

/-- The optimum written in the single-fraction form used in
`eq:lower-instance-sensitivity`. -/
theorem subset_optimalSocialCost_eq_min_card_div (n : ℕ) [Nonempty (Fin n)]
    (S : Finset (Fin n)) :
    optimalSocialCost (subsetMetric n S) =
      ((min S.card (n - S.card) : ℕ) : ℝ) / n := by
  rw [subset_optimalSocialCost]
  rw [min_div_div_right (by positivity)]
  norm_cast

theorem subset_optimalSocialCost_pos (n : ℕ) [Nonempty (Fin n)]
    (S : Finset (Fin n)) (hS0 : S.Nonempty) (hS1 : S ≠ Finset.univ) :
    0 < optimalSocialCost (subsetMetric n S) := by
  rw [subset_optimalSocialCost_eq_min_card_div]
  have hn : 0 < n := by
    simpa using (Fintype.card_pos : 0 < Fintype.card (Fin n))
  have hcard0 : 0 < S.card := Finset.card_pos.mpr hS0
  have hcardN : S.card < n := by
    have hle : S.card ≤ n := by simpa using S.card_le_univ
    exact lt_of_le_of_ne hle (fun h ↦ hS1 (Finset.eq_univ_of_card S (by simpa using h)))
  have hsub : 0 < n - S.card := Nat.sub_pos_of_lt hcardN
  positivity

/-- Exact two-point Wasserstein formula on the subset metric. -/
theorem subset_candidateEMD (n : ℕ) (S : Finset (Fin n))
    (r s : Lottery Bool) :
    Transport.candidateEMD (subsetMetric n S) r s =
      |Lottery.realMass r true - Lottery.realMass s true| := by
  letI : PseudoMetricSpace Bool := Transport.candidatePseudoMetric (subsetMetric n S)
  unfold Transport.candidateEMD
  rw [Transport.emd_bool]
  have hdist : dist false true = 1 := subset_candidateDistance_false_true n S
  rw [hdist, mul_one]
  rfl

theorem subset_deletionDiscrepancy_eq_candidateEMD
    (F : RuleFamily Bool) (n : ℕ) [Nonempty (Fin n)] (hn : 2 ≤ n)
    (S : Finset (Fin n)) (i : Fin n) :
    deletionDiscrepancy (fullTrueProbability F n)
        (deletedTrueProbability F n hn) i S =
      Transport.candidateEMD (subsetMetric n S)
        (F.outcome (subsetProfile n S))
        (DeterministicSensitivity.deletionOutcome F (by simpa using hn)
          (subsetProfile n S) i) := by
  rw [deletionDiscrepancy, subset_candidateEMD, fullTrueProbability,
    deletedTrueProbability_erase_eq]

/-- `eq:lower-instance-sensitivity`: exact normalized average deletion
movement of the two-location subset instance. -/
theorem lower_instance_sensitivity
    (F : RuleFamily Bool) (n : ℕ) [Nonempty (Fin n)] (hn : 2 ≤ n)
    (S : Finset (Fin n)) (hS0 : S.Nonempty) (hS1 : S ≠ Finset.univ) :
    (((∑ i : Fin n,
          Transport.candidateEMD (subsetMetric n S)
            (F.outcome (subsetProfile n S))
            (DeterministicSensitivity.deletionOutcome F (by simpa using hn)
              (subsetProfile n S) i)) / (n : ℝ)) /
        optimalSocialCost (subsetMetric n S)) =
      (∑ i : Fin n,
          deletionDiscrepancy (fullTrueProbability F n)
            (deletedTrueProbability F n hn) i S) /
        ((min S.card (n - S.card) : ℕ) : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hminNat : 0 < min S.card (n - S.card) := by
    rw [lt_min_iff]
    constructor
    · exact Finset.card_pos.mpr hS0
    · apply Nat.sub_pos_of_lt
      have hle : S.card ≤ n := by simpa using S.card_le_univ
      exact lt_of_le_of_ne hle (fun h ↦ hS1 (Finset.eq_univ_of_card S (by simpa using h)))
  have hminR : (0 : ℝ) < ((min S.card (n - S.card) : ℕ) : ℝ) := by
    exact_mod_cast hminNat
  simp_rw [← subset_deletionDiscrepancy_eq_candidateEMD F n hn S]
  rw [subset_optimalSocialCost_eq_min_card_div]
  field_simp

/-- Named form of `eq:lower-contradiction-assumption`. -/
theorem lower_contradiction_assumption
    {n : ℕ} {p : Finset (Fin n) → ℝ}
    {q : Fin n → Finset (Fin n) → ℝ}
    (hsmall : AllProperDeletionDiscrepanciesSmall p q)
    (S : Finset (Fin n)) (hS0 : S.Nonempty) (hS1 : S ≠ Finset.univ) :
    (∑ i : Fin n, deletionDiscrepancy p q i S) <
      ((min S.card (n - S.card) : ℕ) : ℝ) / (2 * (n : ℝ)) :=
  hsmall S hS0 hS1

theorem exists_large_subset_for_rule
    (F : RuleFamily Bool) (hfinite : DeterministicSensitivity.HasFiniteDistortion F)
    (n : ℕ) [Nonempty (Fin n)] (hn : 2 ≤ n) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      ((min S.card (n - S.card) : ℕ) : ℝ) / (2 * (n : ℝ)) ≤
        ∑ i : Fin n,
          deletionDiscrepancy (fullTrueProbability F n)
            (deletedTrueProbability F n hn) i S := by
  obtain ⟨hp0, hp1, hq0, hq1⟩ :=
    endpoint_probabilities_of_finite_distortion F hfinite n hn
  apply exists_proper_subset_large_deletionDiscrepancy hn
    (fullTrueProbability F n) (deletedTrueProbability F n hn) hp0 hp1
  · intro i
    simp [deletionDiscrepancy, hp0, hq0 i]
  · intro i
    simp [deletionDiscrepancy, hp1, hq1 i]

/-- Average-sensitivity half of `prop:universal-one-over-n-lower`. -/
theorem universal_averageSensitivity_lower
    (F : RuleFamily Bool) (hfinite : DeterministicSensitivity.HasFiniteDistortion F)
    (n : ℕ) (hn : 2 ≤ n) :
    ENNReal.ofReal (1 / (2 * (n : ℝ))) ≤
      DeterministicSensitivity.averageSensitivity F n hn := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨S, hS0, hS1, hlarge⟩ := exists_large_subset_for_rule F hfinite n hn
  have hopt : 0 < optimalSocialCost (subsetMetric n S) :=
    subset_optimalSocialCost_pos n S hS0 hS1
  have hmin : (0 : ℝ) < ((min S.card (n - S.card) : ℕ) : ℝ) := by
    have hcardN : S.card < n := by
      have hle : S.card ≤ n := by simpa using S.card_le_univ
      exact lt_of_le_of_ne hle (fun h ↦ hS1 (Finset.eq_univ_of_card S (by simpa using h)))
    exact_mod_cast (by
      rw [lt_min_iff]
      exact ⟨Finset.card_pos.mpr hS0, Nat.sub_pos_of_lt hcardN⟩)
  have hratio : (1 : ℝ) / (2 * n) ≤
      (((∑ i : Fin n,
          Transport.candidateEMD (subsetMetric n S)
            (F.outcome (subsetProfile n S))
            (DeterministicSensitivity.deletionOutcome F (by simpa using hn)
              (subsetProfile n S) i)) / (n : ℝ)) /
        optimalSocialCost (subsetMetric n S)) := by
    rw [lower_instance_sensitivity F n hn S hS0 hS1]
    apply (le_div_iff₀ hmin).2
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hlarge
  unfold DeterministicSensitivity.averageSensitivity
  refine le_iSup_of_le (subsetProfile n S) ?_
  refine le_iSup_of_le ⟨subsetMetric n S, hopt⟩ ?_
  rw [extendedRatio_of_pos_denominator hopt]
  exact ENNReal.ofReal_le_ofReal hratio

theorem exists_average_le_value {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∃ i : Fin n, (∑ j : Fin n, f j) / (n : ℝ) ≤ f i := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_contra hexists
  push Not at hexists
  have hsum :
      (∑ i : Fin n, f i) < ∑ _i : Fin n, ((∑ j : Fin n, f j) / (n : ℝ)) := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _hi ↦ hexists i)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have heq : (n : ℝ) * ((∑ j : Fin n, f j) / (n : ℝ)) = ∑ j : Fin n, f j := by
    field_simp
  linarith

/-- Worst-case-sensitivity half of `prop:universal-one-over-n-lower`. -/
theorem universal_worstCaseSensitivity_lower
    (F : RuleFamily Bool) (hfinite : DeterministicSensitivity.HasFiniteDistortion F)
    (n : ℕ) (hn : 2 ≤ n) :
    ENNReal.ofReal (1 / (2 * (n : ℝ))) ≤
      DeterministicSensitivity.worstCaseSensitivity F n hn := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨S, hS0, hS1, hlarge⟩ := exists_large_subset_for_rule F hfinite n hn
  let D : Fin n → ℝ := fun i ↦
    deletionDiscrepancy (fullTrueProbability F n)
      (deletedTrueProbability F n hn) i S
  obtain ⟨i, hi⟩ := exists_average_le_value (by omega : 1 ≤ n) D
  have hopt : 0 < optimalSocialCost (subsetMetric n S) :=
    subset_optimalSocialCost_pos n S hS0 hS1
  have hmin : (0 : ℝ) < ((min S.card (n - S.card) : ℕ) : ℝ) := by
    have hcardN : S.card < n := by
      have hle : S.card ≤ n := by simpa using S.card_le_univ
      exact lt_of_le_of_ne hle (fun h ↦ hS1 (Finset.eq_univ_of_card S (by simpa using h)))
    exact_mod_cast (by
      rw [lt_min_iff]
      exact ⟨Finset.card_pos.mpr hS0, Nat.sub_pos_of_lt hcardN⟩)
  have havgratio : (1 : ℝ) / (2 * n) ≤
      (((∑ j : Fin n,
          Transport.candidateEMD (subsetMetric n S)
            (F.outcome (subsetProfile n S))
            (DeterministicSensitivity.deletionOutcome F (by simpa using hn)
              (subsetProfile n S) j)) / (n : ℝ)) /
        optimalSocialCost (subsetMetric n S)) := by
    rw [lower_instance_sensitivity F n hn S hS0 hS1]
    apply (le_div_iff₀ hmin).2
    simpa [D, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hlarge
  have hDi :
      ((∑ j : Fin n,
          Transport.candidateEMD (subsetMetric n S)
            (F.outcome (subsetProfile n S))
            (DeterministicSensitivity.deletionOutcome F (by simpa using hn)
              (subsetProfile n S) j)) / (n : ℝ)) ≤
        Transport.candidateEMD (subsetMetric n S)
          (F.outcome (subsetProfile n S))
          (DeterministicSensitivity.deletionOutcome F (by simpa using hn)
            (subsetProfile n S) i) := by
    simpa only [D, subset_deletionDiscrepancy_eq_candidateEMD F n hn S] using hi
  have hiratio : (1 : ℝ) / (2 * n) ≤
      Transport.candidateEMD (subsetMetric n S)
          (F.outcome (subsetProfile n S))
          (DeterministicSensitivity.deletionOutcome F (by simpa using hn)
            (subsetProfile n S) i) /
        optimalSocialCost (subsetMetric n S) := by
    exact havgratio.trans (div_le_div_of_nonneg_right hDi hopt.le)
  unfold DeterministicSensitivity.worstCaseSensitivity
  refine le_iSup_of_le (subsetProfile n S) ?_
  refine le_iSup_of_le ⟨subsetMetric n S, hopt⟩ ?_
  refine le_iSup_of_le i ?_
  unfold DeterministicSensitivity.normalizedDeletionDistance
  rw [extendedRatio_of_pos_denominator hopt]
  exact ENNReal.ofReal_le_ofReal hiratio

/-- `prop:universal-one-over-n-lower`, with the paper's exact extended-real
constant and both sensitivity notions. -/
theorem universal_one_over_n_lower
    (F : RuleFamily Bool) (hfinite : DeterministicSensitivity.HasFiniteDistortion F)
    (n : ℕ) (hn : 2 ≤ n) :
    (1 : ENNReal) / (2 * (n : ENNReal)) ≤
        DeterministicSensitivity.averageSensitivity F n hn ∧
      (1 : ENNReal) / (2 * (n : ENNReal)) ≤
        DeterministicSensitivity.worstCaseSensitivity F n hn := by
  have hconst :
      ENNReal.ofReal (1 / (2 * (n : ℝ))) =
        (1 : ENNReal) / (2 * (n : ENNReal)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    simp
  constructor
  · rw [← hconst]
    exact universal_averageSensitivity_lower F hfinite n hn
  · rw [← hconst]
    exact universal_worstCaseSensitivity_lower F hfinite n hn

end UniversalSensitivity

end

end MetricVoting



-- Prove2me | Definitions.hex_4d.hex_39.Def_MetricVoting_Upstream_ListMixing
-- name    : MetricVoting_Upstream_ListMixing
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:37:13.874049+00:00
-- url     : https://prove2.me/theorems/4d39019c-1157-56ee-9adb-3c7bec663a91
-- title:
--   Uniform-list realization and rational mixing
-- statement:
--   The bounded-randomness argument first obtains two uniform multisets, repeats
--   them to a common length, and then concatenates an integer number of copies.
--   This file proves that bookkeeping exactly, without floating-point arithmetic.

import Definitions.hex_a7.hex_ba.Def_MetricVoting_SocialChoice_Metric

/-!
# Uniform-list realization and rational mixing

The bounded-randomness argument first obtains two uniform multisets, repeats
them to a common length, and then concatenates an integer number of copies.
This file proves that bookkeeping exactly, without floating-point arithmetic.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal

noncomputable section

universe u v

/-- The multiset of entries of an ordered list. -/
def listEntries {C : Type v} {K : Nat} (L : KList K C) : Multiset C :=
  Multiset.map L Finset.univ.val

@[simp]
theorem card_listEntries {C : Type v} {K : Nat} (L : KList K C) :
    (listEntries L).card = K := by
  simp [listEntries]

theorem listEntries_ne_zero {C : Type v} {K : Nat}
    (L : KList K C) (hK : 0 < K) : listEntries L ≠ 0 := by
  apply Multiset.card_pos.mp
  simpa using hK

/-- `KList.toLottery` is exactly uniform sampling from its entry multiset. -/
theorem toLottery_eq_ofMultiset_entries {C : Type v} {K : Nat}
    (L : KList K C) (hK : 0 < K) :
    L.toLottery hK = PMF.ofMultiset (listEntries L) (listEntries_ne_zero L hK) := by
  classical
  apply PMF.ext
  intro c
  rw [KList.toLottery_apply, PMF.ofMultiset_apply]
  unfold listEntries
  rw [Multiset.count_map]
  rw [Multiset.card_map, ← Finset.card_def, Fintype.card_fin]
  rw [ENNReal.div_eq_inv_mul, mul_comm]
  rw [← Finset.filter_val, ← Finset.card_def]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  simp only [Set.indicator_apply]
  rw [Finset.sum_filter]
  simp

/-- A canonical ordered list enumerating a finite multiset. -/
def listOfMultiset {C : Type v} (s : Multiset C) : KList s.card C :=
  fun i => s.toList.get ⟨i, by simpa using i.isLt⟩

theorem ofFn_listOfMultiset {C : Type v} (s : Multiset C) :
    List.ofFn (listOfMultiset s) = s.toList := by
  apply List.ext_get
  · simp [listOfMultiset]
  · intro n hleft hright
    simp [listOfMultiset]

@[simp]
theorem listEntries_listOfMultiset {C : Type v} (s : Multiset C) :
    listEntries (listOfMultiset s) = s := by
  rw [listEntries, Fin.univ_val_map, ofFn_listOfMultiset,
    Multiset.coe_toList]

/-- Every nonempty finite multiset is represented by a `KList` of exactly
its cardinality, with the same uniform lottery. -/
theorem toLottery_listOfMultiset {C : Type v} (s : Multiset C) (hs : s ≠ 0) :
    (listOfMultiset s).toLottery (by
      simpa using (Multiset.card_pos.mpr hs)) = PMF.ofMultiset s hs := by
  rw [toLottery_eq_ofMultiset_entries]
  apply PMF.ext
  intro c
  simp only [listEntries_listOfMultiset]

/-- A nonempty multiset whose cardinal is identified with `N` gives an
ordered `N`-list with exactly the same lottery. -/
theorem exists_list_ofMultiset {C : Type v} (s : Multiset C) (hs : s ≠ 0)
    (N : Nat) (hcard : s.card = N) (hN : 0 < N) :
    ∃ L : KList N C, L.toLottery hN = PMF.ofMultiset s hs := by
  subst N
  exact ⟨listOfMultiset s, toLottery_listOfMultiset s hs⟩

/-- Repeating every entry of a nonempty multiset the same positive number of
times does not change its uniform lottery. -/
theorem ofMultiset_nsmul {C : Type v} (t : Nat) (ht : 0 < t)
    (s : Multiset C) (hs : s ≠ 0) :
    PMF.ofMultiset (t • s) (by
      apply Multiset.card_pos.mp
      simp [ht, Multiset.card_pos.mpr hs]) =
      PMF.ofMultiset s hs := by
  classical
  apply PMF.ext
  intro c
  simp only [PMF.ofMultiset_apply, Multiset.count_nsmul,
    Multiset.card_nsmul]
  have htENN : (t : ENNReal) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Nat.cast_mul, Nat.cast_mul]
  exact ENNReal.mul_div_mul_left _ _ htENN (by simp)

/-- Repeating a whole `K`-list `t` times gives a `t*K`-list with exactly the
same induced lottery. -/
theorem exists_repeatList {C : Type v} {K : Nat}
    (t : Nat) (ht : 0 < t) (L : KList K C) (hK : 0 < K) :
    ∃ R : KList (t * K) C,
      R.toLottery (Nat.mul_pos ht hK) = L.toLottery hK := by
  let s := listEntries L
  let w := t • s
  have hs : s ≠ 0 := listEntries_ne_zero L hK
  have hw : w ≠ 0 := by
    apply Multiset.card_pos.mp
    simp [w, ht, Multiset.card_pos.mpr hs]
  have hwcard : w.card = t * K := by
    simp only [w, Multiset.card_nsmul]
    rw [show s.card = K from card_listEntries L]
  obtain ⟨R, hR⟩ := exists_list_ofMultiset w hw (t * K) hwcard
    (Nat.mul_pos ht hK)
  refine ⟨R, ?_⟩
  rw [hR, ofMultiset_nsmul t ht s hs,
    ← toLottery_eq_ofMultiset_entries L hK]

/-- `r` copies of `s` followed by `q-r` copies of `t`. -/
def rationalMixMultiset {C : Type v}
    (r q : Nat) (s t : Multiset C) : Multiset C :=
  r • s + (q - r) • t

/-- The exact length of the concatenated multiset when both components have
the same length. -/
theorem card_rationalMixMultiset {C : Type v}
    (r q K : Nat) (hrq : r ≤ q) (s t : Multiset C)
    (hs : s.card = K) (ht : t.card = K) :
    (rationalMixMultiset r q s t).card = q * K := by
  simp only [rationalMixMultiset, Multiset.card_add,
    Multiset.card_nsmul, hs, ht]
  rw [← Nat.add_mul, Nat.add_sub_of_le hrq]

theorem rationalMixMultiset_ne_zero {C : Type v}
    (r q K : Nat) (hrq : r ≤ q) (hq : 0 < q) (hK : 0 < K)
    (s t : Multiset C) (hs : s.card = K) (ht : t.card = K) :
    rationalMixMultiset r q s t ≠ 0 := by
  apply Multiset.card_pos.mp
  rw [card_rationalMixMultiset r q K hrq s t hs ht]
  positivity

/-- Point masses of the concatenated uniform multiset are the rational
mixture of the two component point masses. -/
theorem realMass_rationalMixMultiset {C : Type v}
    (r q K : Nat) (hrq : r ≤ q) (hq : 0 < q) (hK : 0 < K)
    (s t : Multiset C) (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (hs : s.card = K) (ht : t.card = K) (c : C) :
    Lottery.realMass
        (PMF.ofMultiset (rationalMixMultiset r q s t)
          (rationalMixMultiset_ne_zero r q K hrq hq hK s t hs ht)) c =
      (r : Real) / q * Lottery.realMass (PMF.ofMultiset s hs0) c +
        ((q - r : Nat) : Real) / q *
          Lottery.realMass (PMF.ofMultiset t ht0) c := by
  classical
  unfold Lottery.realMass
  simp only [PMF.ofMultiset_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast]
  unfold rationalMixMultiset
  rw [Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul,
    Multiset.card_add, Multiset.card_nsmul, Multiset.card_nsmul, hs, ht]
  rw [← Nat.add_mul, Nat.add_sub_of_le hrq]
  push_cast
  field_simp

/-- The list obtained from rationally concatenating two equal-length entry
multisets.  Its length is definitionally the multiset cardinal; the next
theorem identifies that length with `q*K`. -/
def rationalMixList {C : Type v} {K : Nat}
    (r q : Nat) (L M : KList K C) :
    KList (rationalMixMultiset r q (listEntries L) (listEntries M)).card C :=
  listOfMultiset (rationalMixMultiset r q (listEntries L) (listEntries M))

theorem rationalMixList_length {C : Type v} {K : Nat}
    (r q : Nat) (hrq : r ≤ q) (L M : KList K C) :
    (rationalMixMultiset r q (listEntries L) (listEntries M)).card = q * K :=
  card_rationalMixMultiset r q K hrq _ _
    (card_listEntries L) (card_listEntries M)

/-- Exact uniform-list realization of a rational mixture.  This is the
formal counterpart of the concatenation argument in `app:br-consequence`.
The output length `q*K` is independent of the candidate and voter counts. -/
theorem exists_rationalMixList {C : Type v} {K : Nat}
    (r q : Nat) (hrq : r ≤ q) (hq : 0 < q) (hK : 0 < K)
    (L M : KList K C) :
    ∃ U : KList (q * K) C,
      ∀ c : C,
        Lottery.realMass (U.toLottery (Nat.mul_pos hq hK)) c =
          (r : Real) / q * Lottery.realMass (L.toLottery hK) c +
            ((q - r : Nat) : Real) / q *
              Lottery.realMass (M.toLottery hK) c := by
  let s := listEntries L
  let t := listEntries M
  let w := rationalMixMultiset r q s t
  have hs : s.card = K := card_listEntries L
  have ht : t.card = K := card_listEntries M
  have hs0 : s ≠ 0 := listEntries_ne_zero L hK
  have ht0 : t ≠ 0 := listEntries_ne_zero M hK
  have hw0 : w ≠ 0 :=
    rationalMixMultiset_ne_zero r q K hrq hq hK s t hs ht
  have hwcard : w.card = q * K :=
    card_rationalMixMultiset r q K hrq s t hs ht
  obtain ⟨U, hU⟩ := exists_list_ofMultiset w hw0 (q * K) hwcard
    (Nat.mul_pos hq hK)
  refine ⟨U, ?_⟩
  intro c
  rw [hU]
  have hmass := realMass_rationalMixMultiset
    r q K hrq hq hK s t hs0 ht0 hs ht c
  rw [← toLottery_eq_ofMultiset_entries L hK,
    ← toLottery_eq_ofMultiset_entries M hK] at hmass
  exact hmass

/-- The point-mass identity for a rationally mixed list extends to every
real-valued finite expectation. -/
theorem expectation_rationalMixList {C : Type v} [Fintype C] {K : Nat}
    (r q : Nat) (hrq : r ≤ q) (hq : 0 < q) (hK : 0 < K)
    (L M : KList K C) :
    ∃ U : KList (q * K) C,
      ∀ f : C → Real,
        Lottery.expectation (U.toLottery (Nat.mul_pos hq hK)) f =
          (r : Real) / q * Lottery.expectation (L.toLottery hK) f +
            ((q - r : Nat) : Real) / q *
              Lottery.expectation (M.toLottery hK) f := by
  obtain ⟨U, hU⟩ := exists_rationalMixList r q hrq hq hK L M
  refine ⟨U, ?_⟩
  intro f
  unfold Lottery.expectation
  simp_rw [hU]
  calc
    ∑ c : C,
        ((r : Real) / q * Lottery.realMass (L.toLottery hK) c +
          ((q - r : Nat) : Real) / q *
            Lottery.realMass (M.toLottery hK) c) * f c =
        ∑ c : C,
          ((r : Real) / q *
              (Lottery.realMass (L.toLottery hK) c * f c) +
            ((q - r : Nat) : Real) / q *
              (Lottery.realMass (M.toLottery hK) c * f c)) := by
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = (r : Real) / q *
          ∑ c : C, Lottery.realMass (L.toLottery hK) c * f c +
        ((q - r : Nat) : Real) / q *
          ∑ c : C, Lottery.realMass (M.toLottery hK) c * f c := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Social cost is affine under the exact rational list mixture. -/
theorem lotterySocialCost_rationalMixList
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V] [Fintype C]
    {sigma : Profile V C} (d : ConsistentPseudoMetric sigma) {K : Nat}
    (r q : Nat) (hrq : r ≤ q) (hq : 0 < q) (hK : 0 < K)
    (L M : KList K C) :
    ∃ U : KList (q * K) C,
      lotterySocialCost d (U.toLottery (Nat.mul_pos hq hK)) =
        (r : Real) / q * lotterySocialCost d (L.toLottery hK) +
          ((q - r : Nat) : Real) / q *
            lotterySocialCost d (M.toLottery hK) := by
  obtain ⟨U, hU⟩ := expectation_rationalMixList r q hrq hq hK L M
  refine ⟨U, ?_⟩
  simpa only [lotterySocialCost] using hU (candidateSocialCost d)

/-- Exact rational mixing for lists of possibly different positive lengths.
Each list is repeated to the common length `K₁*K₂` before concatenation,
so the final length is the absolute expression `q*(K₁*K₂)`. -/
theorem exists_rationalMixLists {C : Type v} {K₁ K₂ : Nat}
    (r q : Nat) (hrq : r ≤ q) (hq : 0 < q)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (L : KList K₁ C) (M : KList K₂ C) :
    ∃ U : KList (q * (K₁ * K₂)) C,
      ∀ c : C,
        Lottery.realMass
            (U.toLottery (Nat.mul_pos hq (Nat.mul_pos hK₁ hK₂))) c =
          (r : Real) / q * Lottery.realMass (L.toLottery hK₁) c +
            ((q - r : Nat) : Real) / q *
              Lottery.realMass (M.toLottery hK₂) c := by
  let s₀ := listEntries L
  let t₀ := listEntries M
  let s := K₂ • s₀
  let t := K₁ • t₀
  let w := rationalMixMultiset r q s t
  have hs₀ : s₀ ≠ 0 := listEntries_ne_zero L hK₁
  have ht₀ : t₀ ≠ 0 := listEntries_ne_zero M hK₂
  have hs : s.card = K₁ * K₂ := by
    simp only [s, Multiset.card_nsmul]
    rw [show s₀.card = K₁ from card_listEntries L]
    exact Nat.mul_comm K₂ K₁
  have ht : t.card = K₁ * K₂ := by
    simp only [t, Multiset.card_nsmul]
    rw [show t₀.card = K₂ from card_listEntries M]
  have hs0 : s ≠ 0 := by
    apply Multiset.card_pos.mp
    rw [hs]
    exact Nat.mul_pos hK₁ hK₂
  have ht0 : t ≠ 0 := by
    apply Multiset.card_pos.mp
    rw [ht]
    exact Nat.mul_pos hK₁ hK₂
  have hw0 : w ≠ 0 :=
    rationalMixMultiset_ne_zero r q (K₁ * K₂) hrq hq
      (Nat.mul_pos hK₁ hK₂) s t hs ht
  have hwcard : w.card = q * (K₁ * K₂) :=
    card_rationalMixMultiset r q (K₁ * K₂) hrq s t hs ht
  obtain ⟨U, hU⟩ := exists_list_ofMultiset w hw0
    (q * (K₁ * K₂)) hwcard
    (Nat.mul_pos hq (Nat.mul_pos hK₁ hK₂))
  refine ⟨U, ?_⟩
  intro c
  rw [hU]
  have hmass := realMass_rationalMixMultiset
    r q (K₁ * K₂) hrq hq (Nat.mul_pos hK₁ hK₂)
      s t hs0 ht0 hs ht c
  have hsLottery : PMF.ofMultiset s hs0 = L.toLottery hK₁ := by
    calc
      PMF.ofMultiset s hs0 = PMF.ofMultiset s₀ hs₀ := by
        simpa [s] using ofMultiset_nsmul K₂ hK₂ s₀ hs₀
      _ = L.toLottery hK₁ :=
        (toLottery_eq_ofMultiset_entries L hK₁).symm
  have htLottery : PMF.ofMultiset t ht0 = M.toLottery hK₂ := by
    calc
      PMF.ofMultiset t ht0 = PMF.ofMultiset t₀ ht₀ := by
        simpa [t] using ofMultiset_nsmul K₁ hK₁ t₀ ht₀
      _ = M.toLottery hK₂ :=
        (toLottery_eq_ofMultiset_entries M hK₂).symm
  rw [hsLottery, htLottery] at hmass
  simpa [w] using hmass

/-- Finite-expectation form of `exists_rationalMixLists`. -/
theorem expectation_rationalMixLists {C : Type v} [Fintype C]
    {K₁ K₂ : Nat}
    (r q : Nat) (hrq : r ≤ q) (hq : 0 < q)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (L : KList K₁ C) (M : KList K₂ C) :
    ∃ U : KList (q * (K₁ * K₂)) C,
      ∀ f : C → Real,
        Lottery.expectation
            (U.toLottery (Nat.mul_pos hq (Nat.mul_pos hK₁ hK₂))) f =
          (r : Real) / q * Lottery.expectation (L.toLottery hK₁) f +
            ((q - r : Nat) : Real) / q *
              Lottery.expectation (M.toLottery hK₂) f := by
  obtain ⟨U, hU⟩ := exists_rationalMixLists
    r q hrq hq hK₁ hK₂ L M
  refine ⟨U, ?_⟩
  intro f
  unfold Lottery.expectation
  simp_rw [hU]
  calc
    ∑ c : C,
        ((r : Real) / q * Lottery.realMass (L.toLottery hK₁) c +
          ((q - r : Nat) : Real) / q *
            Lottery.realMass (M.toLottery hK₂) c) * f c =
        ∑ c : C,
          ((r : Real) / q *
              (Lottery.realMass (L.toLottery hK₁) c * f c) +
            ((q - r : Nat) : Real) / q *
              (Lottery.realMass (M.toLottery hK₂) c * f c)) := by
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = (r : Real) / q *
          ∑ c : C, Lottery.realMass (L.toLottery hK₁) c * f c +
        ((q - r : Nat) : Real) / q *
          ∑ c : C, Lottery.realMass (M.toLottery hK₂) c * f c := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

end

end MetricVoting.Upstream



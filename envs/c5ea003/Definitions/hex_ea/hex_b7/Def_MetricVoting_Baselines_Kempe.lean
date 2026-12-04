-- Prove2me | Definitions.hex_ea.hex_b7.Def_MetricVoting_Baselines_Kempe
-- name    : MetricVoting_Baselines_Kempe
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:39:30.878023+00:00
-- url     : https://prove2.me/theorems/eab7f4ca-1cf4-588d-a8e1-0fee47f83ea7
-- title:
--   Kempe's randomized rule
-- statement:
--   The squared-plurality component assigns mass proportional to the square of
--   each first-choice count.  Kempe's rule mixes it with Random Dictatorship with
--   respective weights `1 / (m - 1)` and `1 - 1 / (m - 1)`.

import Definitions.hex_22.hex_61.Def_MetricVoting_Baselines_RandomDictatorshipGuarantees
import Mathlib.Algebra.Order.Chebyshev

/-!
# Kempe's randomized rule

The squared-plurality component assigns mass proportional to the square of
each first-choice count.  Kempe's rule mixes it with Random Dictatorship with
respective weights `1 / (m - 1)` and `1 - 1 / (m - 1)`.
-/

set_option autoImplicit false

namespace MetricVoting.Kempe

open scoped BigOperators ENNReal Classical NNReal

noncomputable section

universe u v

/-- Number of voters whose first choice is `c`. -/
def topCount {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    [Nonempty C] (sigma : Profile V C) (c : C) : ℕ :=
  ∑ voter : V, if RandomDictatorship.topChoice sigma voter = c then 1 else 0

/-- Sum of squared first-choice counts. -/
def squareTotal {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    [Nonempty C] (sigma : Profile V C) : ℕ :=
  ∑ c : C, topCount sigma c ^ 2

theorem sum_topCount {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C] (sigma : Profile V C) :
    ∑ c : C, topCount sigma c = Fintype.card V := by
  classical
  unfold topCount
  rw [Finset.sum_comm]
  simp

theorem topCount_pos_at_top {V : Type u} {C : Type v}
    [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) :
    0 < topCount sigma (RandomDictatorship.topChoice sigma voter) := by
  classical
  unfold topCount
  have hle := Finset.single_le_sum (s := (Finset.univ : Finset V))
    (f := fun u : V ↦
      if RandomDictatorship.topChoice sigma u =
        RandomDictatorship.topChoice sigma voter then 1 else 0)
    (fun u _ ↦ Nat.zero_le _) (Finset.mem_univ voter)
  have : 1 ≤ ∑ u : V,
      if RandomDictatorship.topChoice sigma u =
        RandomDictatorship.topChoice sigma voter then 1 else 0 := by
    simpa using hle
  omega

theorem squareTotal_pos {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) : 0 < squareTotal sigma := by
  classical
  let voter : V := Classical.choice inferInstance
  let c := RandomDictatorship.topChoice sigma voter
  have hc : 0 < topCount sigma c := topCount_pos_at_top sigma voter
  unfold squareTotal
  have hle : topCount sigma c ^ 2 ≤ ∑ x : C, topCount sigma x ^ 2 := by
    exact Finset.single_le_sum (fun x _ ↦ Nat.zero_le (topCount sigma x ^ 2))
      (Finset.mem_univ c)
  exact lt_of_lt_of_le (Nat.pow_pos hc) hle

/-- The normalized squared first-choice weight, as an `NNReal`. -/
def squaredWeight {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    [Nonempty C] (sigma : Profile V C) (c : C) : ℝ≥0 :=
  (topCount sigma c ^ 2 : ℝ≥0) / (squareTotal sigma : ℝ≥0)

theorem sum_squaredWeight {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) :
    ∑ c : C, squaredWeight sigma c = 1 := by
  classical
  unfold squaredWeight
  rw [← Finset.sum_div]
  have hsum : (∑ c : C, (topCount sigma c ^ 2 : ℝ≥0)) =
      (squareTotal sigma : ℝ≥0) := by
    norm_cast
  rw [hsum]
  exact div_self (by exact_mod_cast (Nat.ne_of_gt (squareTotal_pos sigma)))

/-- Squared plurality: candidate `c` has mass `N_c^2 / sum_x N_x^2`. -/
def squaredPlurality {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
  (sigma : Profile V C) : Lottery C :=
  PMF.ofFintype (fun c ↦ (squaredWeight sigma c : ENNReal)) (by
    rw [← ENNReal.coe_finsetSum]
    simp only [sum_squaredWeight, ENNReal.coe_one])

@[simp]
theorem squaredPlurality_apply {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (c : C) :
    squaredPlurality sigma c = (squaredWeight sigma c : ENNReal) := by
  rfl

theorem realMass_squaredPlurality {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (c : C) :
    Lottery.realMass (squaredPlurality sigma) c =
      (topCount sigma c : ℝ) ^ 2 / (squareTotal sigma : ℝ) := by
  unfold Lottery.realMass squaredPlurality squaredWeight
  rw [PMF.ofFintype_apply]
  simp only [ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_natCast]
  norm_num

/-- Weight of the squared-plurality component in Kempe's rule. -/
def componentWeight (C : Type v) [Fintype C] : ℝ≥0 :=
  ((Fintype.card C - 1 : ℕ) : ℝ≥0)⁻¹

theorem componentWeight_le_one (C : Type v) [Fintype C]
    (hC : 2 ≤ Fintype.card C) : componentWeight C ≤ 1 := by
  unfold componentWeight
  rw [inv_le_one_iff₀]
  exact Or.inr (by exact_mod_cast (show 1 ≤ Fintype.card C - 1 by omega))

theorem componentWeight_real (C : Type v) [Fintype C]
    (hC : 2 ≤ Fintype.card C) :
    (componentWeight C : ℝ) = 1 / (Fintype.card C - 1 : ℕ) := by
  unfold componentWeight
  simp only [NNReal.coe_inv, NNReal.coe_natCast]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card C)]
  norm_num

/-- Kempe's mixture of squared plurality and Random Dictatorship. -/
def outcome {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (sigma : Profile V C) : Lottery C :=
  Transport.mixPMF (componentWeight C) (componentWeight_le_one C hC)
    (squaredPlurality sigma) (RandomDictatorship.outcome sigma)

theorem probabilityMass_outcome {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (sigma : Profile V C) (c : C) :
    Transport.probabilityMass (outcome hC sigma) c =
      (componentWeight C : ℝ) *
          Transport.probabilityMass (squaredPlurality sigma) c +
        ((1 - componentWeight C : ℝ≥0) : ℝ) *
          Transport.probabilityMass (RandomDictatorship.outcome sigma) c := by
  exact Transport.probabilityMass_mixPMF _ _ _ _ _

theorem topCount_delete_decomposition
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) (c : C) :
    topCount sigma c =
      (if RandomDictatorship.topChoice sigma voter = c then 1 else 0) +
        topCount (sigma.delete voter) c := by
  classical
  unfold topCount
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun u : V ↦ if RandomDictatorship.topChoice sigma u = c then 1 else 0)
    voter]
  congr 1

theorem topCount_delete_at_top
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) :
    topCount sigma (RandomDictatorship.topChoice sigma voter) =
      topCount (sigma.delete voter) (RandomDictatorship.topChoice sigma voter) + 1 := by
  have h := topCount_delete_decomposition sigma voter
    (RandomDictatorship.topChoice sigma voter)
  simp at h
  omega

theorem topCount_delete_of_ne
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) (c : C)
    (hc : c ≠ RandomDictatorship.topChoice sigma voter) :
    topCount sigma c = topCount (sigma.delete voter) c := by
  have h := topCount_delete_decomposition sigma voter c
  simpa [Ne.symm hc] using h

/-- `r_a = 2 N_a - 1`, the squared mass removed with one voter. -/
def deletionMass {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    [Nonempty C] (sigma : Profile V C) (voter : V) : ℕ :=
  2 * topCount sigma (RandomDictatorship.topChoice sigma voter) - 1

theorem deletionMass_eq
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) :
    deletionMass sigma voter =
      2 * topCount (sigma.delete voter)
        (RandomDictatorship.topChoice sigma voter) + 1 := by
  unfold deletionMass
  rw [topCount_delete_at_top]
  omega

theorem squareTotal_delete_add
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) :
    squareTotal sigma = squareTotal (sigma.delete voter) + deletionMass sigma voter := by
  classical
  let a := RandomDictatorship.topChoice sigma voter
  rw [squareTotal, squareTotal]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun c : C ↦ topCount sigma c ^ 2) a]
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun c : C ↦ topCount (sigma.delete voter) c ^ 2) a]
  have hrest :
      (∑ c : {c : C // c ≠ a}, topCount sigma c.1 ^ 2) =
        ∑ c : {c : C // c ≠ a}, topCount (sigma.delete voter) c.1 ^ 2 := by
    apply Finset.sum_congr rfl
    intro c _
    rw [topCount_delete_of_ne sigma voter c.1 c.2]
  have htop : topCount sigma a = topCount (sigma.delete voter) a + 1 := by
    simpa [a] using topCount_delete_at_top sigma voter
  have hr : deletionMass sigma voter =
      2 * topCount (sigma.delete voter) a + 1 := by
    simpa [a] using deletionMass_eq sigma voter
  rw [hrest, htop, hr]
  ring

/-- P089: the squared-count total removed by deleting a voter is exactly
`r_a = S - S' = 2 N_a - 1`, with `a` that voter's top candidate. -/
theorem deletionMass_squareTotal_difference
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) :
    squareTotal sigma - squareTotal (sigma.delete voter) =
        deletionMass sigma voter ∧
      deletionMass sigma voter =
        2 * topCount sigma (RandomDictatorship.topChoice sigma voter) - 1 := by
  constructor
  · calc
      squareTotal sigma - squareTotal (sigma.delete voter) =
          (squareTotal (sigma.delete voter) + deletionMass sigma voter) -
            squareTotal (sigma.delete voter) := by
        rw [squareTotal_delete_add sigma voter]
      _ = deletionMass sigma voter := Nat.add_sub_cancel_left _ _
  · rfl

theorem deletionMass_pos
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) : 0 < deletionMass sigma voter := by
  rw [deletionMass_eq]
  omega

theorem deletionMass_le_squareTotal
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) :
    deletionMass sigma voter ≤ squareTotal sigma := by
  rw [squareTotal_delete_add sigma voter]
  omega

/-- Fraction `r_a / S` in the exact deletion decomposition of squared plurality. -/
def deletionWeight {V : Type u} {C : Type v} [Fintype V] [Fintype C]
    [Nonempty C] (sigma : Profile V C) (voter : V) : ℝ≥0 :=
  (deletionMass sigma voter : ℝ≥0) / (squareTotal sigma : ℝ≥0)

theorem deletionWeight_le_one
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
  (sigma : Profile V C) (voter : V) : deletionWeight sigma voter ≤ 1 := by
  letI : Nonempty V := ⟨voter⟩
  unfold deletionWeight
  rw [div_le_one (by
    exact_mod_cast (squareTotal_pos sigma))]
  exact_mod_cast deletionMass_le_squareTotal sigma voter

theorem deletionWeight_real
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) :
    (deletionWeight sigma voter : ℝ) =
      (deletionMass sigma voter : ℝ) / (squareTotal sigma : ℝ) := by
  unfold deletionWeight
  simp

theorem one_sub_deletionWeight_real
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) :
    ((1 - deletionWeight sigma voter : ℝ≥0) : ℝ) =
      (squareTotal (sigma.delete voter) : ℝ) / (squareTotal sigma : ℝ) := by
  rw [NNReal.coe_sub (deletionWeight_le_one sigma voter)]
  rw [deletionWeight_real]
  have hS : (squareTotal sigma : ℝ) =
      squareTotal (sigma.delete voter) + deletionMass sigma voter := by
    exact_mod_cast squareTotal_delete_add sigma voter
  have hSpos : (squareTotal sigma : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (squareTotal_pos sigma))
  rw [hS]
  have hden :
      (squareTotal (sigma.delete voter) : ℝ) + deletionMass sigma voter ≠ 0 := by
    have hr : (0 : ℝ) < deletionMass sigma voter := by
      exact_mod_cast deletionMass_pos sigma voter
    positivity
  field_simp [hden]
  norm_num

/-- Exact deletion mixture used in the sensitivity proof. -/
theorem squaredPlurality_deletion_mixture
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {u : V // u ≠ voter} :=
      SensitivityBoundary.remainingVotersNonempty voter hV
    squaredPlurality sigma =
      Transport.mixPMF (deletionWeight sigma voter)
        (deletionWeight_le_one sigma voter)
        (PMF.pure (RandomDictatorship.topChoice sigma voter))
        (squaredPlurality (sigma.delete voter)) := by
  letI : Nonempty {u : V // u ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter hV
  classical
  apply PMF.ext
  intro c
  apply (ENNReal.toReal_eq_toReal_iff'
    ((squaredPlurality sigma).apply_ne_top c)
    ((Transport.mixPMF (deletionWeight sigma voter)
      (deletionWeight_le_one sigma voter)
      (PMF.pure (RandomDictatorship.topChoice sigma voter))
      (squaredPlurality (sigma.delete voter))).apply_ne_top c)).mp
  change Transport.probabilityMass (squaredPlurality sigma) c =
    Transport.probabilityMass
      (Transport.mixPMF (deletionWeight sigma voter)
        (deletionWeight_le_one sigma voter)
        (PMF.pure (RandomDictatorship.topChoice sigma voter))
        (squaredPlurality (sigma.delete voter))) c
  rw [Transport.probabilityMass_mixPMF]
  change Lottery.realMass (squaredPlurality sigma) c =
    (deletionWeight sigma voter : ℝ) *
        Lottery.realMass
          (PMF.pure (RandomDictatorship.topChoice sigma voter)) c +
      ((1 - deletionWeight sigma voter : ℝ≥0) : ℝ) *
        Lottery.realMass (squaredPlurality (sigma.delete voter)) c
  rw [realMass_squaredPlurality, realMass_squaredPlurality,
    deletionWeight_real, one_sub_deletionWeight_real]
  have hS : (squareTotal sigma : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (squareTotal_pos sigma))
  have hS' : (squareTotal (sigma.delete voter) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (squareTotal_pos (sigma.delete voter)))
  let a := RandomDictatorship.topChoice sigma voter
  by_cases hc : c = a
  · subst c
    rw [Lottery.realMass_pure_self]
    have hN : (topCount sigma a : ℝ) = topCount (sigma.delete voter) a + 1 := by
      exact_mod_cast topCount_delete_at_top sigma voter
    have hr : (deletionMass sigma voter : ℝ) =
        2 * topCount (sigma.delete voter) a + 1 := by
      exact_mod_cast deletionMass_eq sigma voter
    rw [hN, hr]
    field_simp
    ring
  · have hpure : Lottery.realMass (PMF.pure a) c = 0 :=
      Lottery.realMass_pure_of_ne hc
    rw [hpure, mul_zero, zero_add]
    have hN : (topCount sigma c : ℝ) = topCount (sigma.delete voter) c := by
      exact_mod_cast topCount_delete_of_ne sigma voter c hc
    rw [hN]
    field_simp

/-- Squared-count double counting: summing a candidate statistic once for
each voter choosing that candidate equals weighting it by first-choice count. -/
theorem sum_topCount_mul
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (f : C → ℝ) :
    ∑ c : C, (topCount sigma c : ℝ) * f c =
      ∑ voter : V, f (RandomDictatorship.topChoice sigma voter) := by
  classical
  simp only [topCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  calc
    ∑ c : C, (∑ voter : V,
        if RandomDictatorship.topChoice sigma voter = c then (1 : ℝ) else 0) * f c =
        ∑ c : C, ∑ voter : V,
          if RandomDictatorship.topChoice sigma voter = c then f c else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro voter _
      by_cases h : RandomDictatorship.topChoice sigma voter = c
      · simp [h]
      · simp [h]
    _ = ∑ voter : V, ∑ c : C,
          if RandomDictatorship.topChoice sigma voter = c then f c else 0 :=
      Finset.sum_comm
    _ = ∑ voter : V, f (RandomDictatorship.topChoice sigma voter) := by
      apply Finset.sum_congr rfl
      intro voter _
      simp

theorem sum_topCount_at_top
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) :
    ∑ voter : V,
        (topCount sigma (RandomDictatorship.topChoice sigma voter) : ℝ) =
      squareTotal sigma := by
  have h := sum_topCount_mul sigma (fun c ↦ (topCount sigma c : ℝ))
  rw [← h]
  unfold squareTotal
  norm_num [pow_two]

theorem topCount_le_card
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (c : C) : topCount sigma c ≤ Fintype.card V := by
  classical
  unfold topCount
  calc
    (∑ voter : V,
        if RandomDictatorship.topChoice sigma voter = c then 1 else 0) ≤
        ∑ _voter : V, 1 := by
      apply Finset.sum_le_sum
      intro voter _
      split <;> omega
    _ = Fintype.card V := by simp

/-- `S ≥ n²/m`, in denominator-free form. -/
theorem card_sq_le_card_mul_squareTotal
    {V : Type u} {C : Type v} [Fintype V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) :
    (Fintype.card V : ℝ) ^ 2 ≤
      (Fintype.card C : ℝ) * (squareTotal sigma : ℝ) := by
  have h := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset C))
    (f := fun c ↦ (topCount sigma c : ℝ))
  have hsum : ∑ c : C, (topCount sigma c : ℝ) = Fintype.card V := by
    exact_mod_cast sum_topCount sigma
  rw [hsum] at h
  simpa [squareTotal, Nat.cast_sum, Nat.cast_pow] using h

/-- Pointwise form `N_c²/S ≤ m N_c/n`. -/
theorem realMass_squaredPlurality_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (c : C) :
    Lottery.realMass (squaredPlurality sigma) c ≤
      ((Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        (topCount sigma c : ℝ) := by
  rw [realMass_squaredPlurality]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < squareTotal sigma := by
    exact_mod_cast squareTotal_pos sigma
  have hcount : (topCount sigma c : ℝ) ≤ Fintype.card V := by
    exact_mod_cast topCount_le_card sigma c
  have hcount0 : (0 : ℝ) ≤ topCount sigma c := by positivity
  have hNS :
      (Fintype.card V : ℝ) * (topCount sigma c : ℝ) ≤
        (Fintype.card C : ℝ) * (squareTotal sigma : ℝ) := by
    calc
      (Fintype.card V : ℝ) * (topCount sigma c : ℝ) ≤
          (Fintype.card V : ℝ) ^ 2 := by
        nlinarith
      _ ≤ (Fintype.card C : ℝ) * (squareTotal sigma : ℝ) :=
        card_sq_le_card_mul_squareTotal sigma
  rw [div_le_iff₀ hS]
  have hshape :
      ((Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
          (topCount sigma c : ℝ) * (squareTotal sigma : ℝ) =
        ((Fintype.card C : ℝ) * (topCount sigma c : ℝ) *
          (squareTotal sigma : ℝ)) / Fintype.card V := by ring
  rw [hshape, le_div_iff₀ hn]
  have hmul := mul_le_mul_of_nonneg_right hNS hcount0
  nlinarith

/-- Squared plurality expectation is controlled by the uniform first-choice
sum with the manuscript factor `m/n`. -/
theorem squaredPlurality_expectation_le
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (f : C → ℝ) (hf : ∀ c, 0 ≤ f c) :
    Lottery.expectation (squaredPlurality sigma) f ≤
      ((Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        ∑ voter : V, f (RandomDictatorship.topChoice sigma voter) := by
  unfold Lottery.expectation
  calc
    (∑ c : C, Lottery.realMass (squaredPlurality sigma) c * f c) ≤
        ∑ c : C,
          (((Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
            (topCount sigma c : ℝ)) * f c := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_right (realMass_squaredPlurality_le sigma c) (hf c)
    _ = ((Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
          ∑ c : C, (topCount sigma c : ℝ) * f c := by
      rw [Finset.mul_sum]
      ring
    _ = ((Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
          ∑ voter : V, f (RandomDictatorship.topChoice sigma voter) := by
      rw [sum_topCount_mul]

/-- The removed squared mass is at most `2m/n` of the total. -/
theorem deletionWeight_le_two_card_ratio
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) (voter : V) :
    (deletionWeight sigma voter : ℝ) ≤
      2 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ) := by
  rw [deletionWeight_real]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < squareTotal sigma := by
    exact_mod_cast squareTotal_pos sigma
  have hrN : (deletionMass sigma voter : ℝ) ≤
      2 * topCount sigma (RandomDictatorship.topChoice sigma voter) := by
    unfold deletionMass
    exact_mod_cast Nat.sub_le _ _
  have hNS :
      (Fintype.card V : ℝ) *
          (topCount sigma (RandomDictatorship.topChoice sigma voter) : ℝ) ≤
        (Fintype.card C : ℝ) * (squareTotal sigma : ℝ) := by
    have hcount :
        (topCount sigma (RandomDictatorship.topChoice sigma voter) : ℝ) ≤
          Fintype.card V := by
      exact_mod_cast topCount_le_card sigma _
    have hbase := card_sq_le_card_mul_squareTotal sigma
    nlinarith
  rw [div_le_iff₀ hS]
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  nlinarith

theorem sum_deletionWeight_le_two
    {V : Type u} {C : Type v} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (sigma : Profile V C) :
    ∑ voter : V, (deletionWeight sigma voter : ℝ) ≤ 2 := by
  have hS : (0 : ℝ) < squareTotal sigma := by
    exact_mod_cast squareTotal_pos sigma
  have hsum :
      ∑ voter : V, (deletionMass sigma voter : ℝ) ≤
        ∑ voter : V,
          2 * (topCount sigma (RandomDictatorship.topChoice sigma voter) : ℝ) := by
    apply Finset.sum_le_sum
    intro voter _
    unfold deletionMass
    exact_mod_cast Nat.sub_le _ _
  simp_rw [deletionWeight_real]
  rw [← Finset.sum_div]
  calc
    (∑ voter : V, (deletionMass sigma voter : ℝ)) /
        (squareTotal sigma : ℝ) ≤
      (∑ voter : V,
          2 * (topCount sigma (RandomDictatorship.topChoice sigma voter) : ℝ)) /
        (squareTotal sigma : ℝ) :=
      (div_le_div_iff_of_pos_right hS).2 hsum
    _ = 2 := by
      rw [← Finset.mul_sum, sum_topCount_at_top]
      field_simp

/-- Per-deletion EMD bound obtained from the exact mixture. -/
theorem squaredPlurality_deletion_emd_le
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (voter : V)
    (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {u : V // u ≠ voter} :=
      SensitivityBoundary.remainingVotersNonempty voter hV
    Transport.candidateEMD d (squaredPlurality sigma)
        (squaredPlurality (sigma.delete voter)) ≤
      (deletionWeight sigma voter : ℝ) *
        Lottery.expectation (squaredPlurality (sigma.delete voter))
          (fun c ↦ d.candidateDistance
            (RandomDictatorship.topChoice sigma voter) c) := by
  letI : Nonempty {u : V // u ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter hV
  let q : Lottery C := squaredPlurality (sigma.delete voter)
  let t : ℝ≥0 := deletionWeight sigma voter
  have ht : t ≤ 1 := deletionWeight_le_one sigma voter
  letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
  change Transport.emd (squaredPlurality sigma) q ≤ _
  rw [squaredPlurality_deletion_mixture sigma voter hV]
  rw [← RandomDictatorship.mixPMF_self t ht q]
  calc
    Transport.emd
        (Transport.mixPMF t ht
          (PMF.pure (RandomDictatorship.topChoice sigma voter)) q)
        (Transport.mixPMF t ht q q) ≤
      (t : ℝ) * Transport.emd
          (PMF.pure (RandomDictatorship.topChoice sigma voter)) q +
        ((1 - t : ℝ≥0) : ℝ) * Transport.emd q q :=
      Transport.emd_mix_le t ht _ _ _ _
    _ = (t : ℝ) * Transport.emd
          (PMF.pure (RandomDictatorship.topChoice sigma voter)) q := by
      rw [Transport.emd_self, mul_zero, add_zero]
    _ ≤ (t : ℝ) * Transport.candidateExpectedDistance d q
          (RandomDictatorship.topChoice sigma voter) := by
      exact mul_le_mul_of_nonneg_left
        (Transport.emd_le_pure_left q _) (by positivity)
    _ = (deletionWeight sigma voter : ℝ) *
        Lottery.expectation (squaredPlurality (sigma.delete voter))
          (fun c ↦ d.candidateDistance
            (RandomDictatorship.topChoice sigma voter) c) := by
      unfold Transport.candidateExpectedDistance Lottery.expectation
      apply congrArg ((deletionWeight sigma voter : ℝ) * ·)
      apply Finset.sum_congr rfl
      intro c _
      rw [d.candidateDistance_comm]

end

end MetricVoting.Kempe



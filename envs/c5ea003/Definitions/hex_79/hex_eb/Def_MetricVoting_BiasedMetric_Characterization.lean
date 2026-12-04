-- Prove2me | Definitions.hex_79.hex_eb.Def_MetricVoting_BiasedMetric_Characterization
-- name    : MetricVoting_BiasedMetric_Characterization
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:50:46.149671+00:00
-- url     : https://prove2.me/theorems/79ebff88-53c8-54b8-a1e4-94a53e455a5a
-- title:
--   Interface to the biased-metric ratio characterization
-- statement:
--   In the first verification stage, the cited characterization is supplied as a
--   theorem argument.  This module proves the consequences needed downstream,
--   including the zero-optimum case, without declaring an axiom.  The second stage
--   will prove the characterization itself and discharge this argument.

import Definitions.hex_3a.hex_fc.Def_MetricVoting_BiasedMetric_Definitions

/-!
# Interface to the biased-metric ratio characterization

In the first verification stage, the cited characterization is supplied as a
theorem argument.  This module proves the consequences needed downstream,
including the zero-optimum case, without declaring an axiom.  The second stage
will prove the characterization itself and discharge this argument.
-/

set_option autoImplicit false

namespace MetricVoting.BiasedMetric

open scoped ENNReal

noncomputable section

universe u v

variable {V : Type u} {C : Type v} {σ : Profile V C}

/-- The exact fixed-profile content of `prop:biased-ratio`. -/
def CharacterizationAt
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) : Prop :=
  ∀ p : Lottery C, profileDistortion σ p = 1 + 2 * lambda σ p

/-- A fixed-vector extended ratio is at most a finite real parameter exactly
when the numerator-denominator inequality is valid.  This theorem exposes the
cross-multiplied family `L_σ(p;x) ≤ Λ R_σ(x)` used in the source
translation of the biased-metric characterization, including the `R = 0`
cases. -/
theorem fixedVectorLambda_le_ofReal_iff_crossMultiplication
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (x : NormalizedVector C)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    fixedVectorLambda sigma p x ≤ ENNReal.ofReal Λ ↔
      biasedNumerator sigma p x ≤ Λ * biasedDenominator sigma x := by
  constructor
  · intro hratio
    by_cases hRzero : biasedDenominator sigma x = 0
    · have hLzero : biasedNumerator sigma p x = 0 := by
        apply le_antisymm
        · by_contra hnot
          have hLpos : 0 < biasedNumerator sigma p x :=
            lt_of_not_ge hnot
          have htop := fixedVectorLambda_eq_top sigma p x hLpos hRzero
          rw [htop] at hratio
          exact (ENNReal.not_top_le_coe hratio).elim
        · exact biasedNumerator_nonnegative sigma p x
      simp [hLzero, hRzero]
    · have hRpos : 0 < biasedDenominator sigma x :=
        lt_of_le_of_ne (biasedDenominator_nonnegative sigma x) (Ne.symm hRzero)
      rw [fixedVectorLambda_of_pos_denominator sigma p x hRpos] at hratio
      have hquotient :
          biasedNumerator sigma p x / biasedDenominator sigma x ≤ Λ :=
        (ENNReal.ofReal_le_ofReal_iff hΛ).mp hratio
      exact (div_le_iff₀ hRpos).mp hquotient
  · intro hcross
    by_cases hRzero : biasedDenominator sigma x = 0
    · have hLzero : biasedNumerator sigma p x = 0 := by
        apply le_antisymm
        · simpa [hRzero] using hcross
        · exact biasedNumerator_nonnegative sigma p x
      simp [fixedVectorLambda, hLzero, hRzero]
    · have hRpos : 0 < biasedDenominator sigma x :=
        lt_of_le_of_ne (biasedDenominator_nonnegative sigma x) (Ne.symm hRzero)
      rw [fixedVectorLambda_of_pos_denominator sigma p x hRpos]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hRpos).2 hcross)

/-- The supremum energy is at most `Λ` exactly when the cross-multiplied
inequality holds for every normalized vector. -/
theorem lambda_le_ofReal_iff_crossMultiplication
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (p : Lottery C) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    lambda sigma p ≤ ENNReal.ofReal Λ ↔
      ∀ x : NormalizedVector C,
        biasedNumerator sigma p x ≤ Λ * biasedDenominator sigma x := by
  constructor
  · intro hlambda x
    apply (fixedVectorLambda_le_ofReal_iff_crossMultiplication
      sigma p x Λ hΛ).1
    exact (le_iSup
      (fun y : NormalizedVector C ↦ fixedVectorLambda sigma p y) x).trans hlambda
  · intro hfamily
    apply iSup_le
    intro x
    exact (fixedVectorLambda_le_ofReal_iff_crossMultiplication
      sigma p x Λ hΛ).2 (hfamily x)

/-- Arbitrary-parameter form of the biased-metric characterization: the
distortion bound `1 + 2Λ` is equivalent to the full cross-multiplied family
`L_σ(p;x) ≤ Λ R_σ(x)`. -/
theorem profileDistortion_le_one_add_two_iff_crossMultiplication
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hchar : CharacterizationAt σ) (p : Lottery C)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    profileDistortion σ p ≤ ENNReal.ofReal (1 + 2 * Λ) ↔
      ∀ x : NormalizedVector C,
        biasedNumerator σ p x ≤ Λ * biasedDenominator σ x := by
  have htarget : ENNReal.ofReal (1 + 2 * Λ) =
      (1 : ENNReal) + 2 * ENNReal.ofReal Λ := by
    rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1)
        (mul_nonneg (by norm_num) hΛ),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hchar p, htarget,
    ENNReal.add_le_add_iff_left (by norm_num : (1 : ENNReal) ≠ ⊤),
    ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ⊤),
    lambda_le_ofReal_iff_crossMultiplication σ p Λ hΛ]

/-- A finite biased-metric value makes the characterized profile distortion
finite. -/
theorem profileDistortion_ne_top_of_characterization
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hchar : CharacterizationAt σ) (p : Lottery C)
    (hLambda : lambda σ p ≠ ⊤) :
    profileDistortion σ p ≠ ⊤ := by
  rw [hchar p]
  apply ENNReal.add_ne_top.mpr
  exact ⟨by norm_num, ENNReal.mul_ne_top (by norm_num) hLambda⟩

/-- The characterized ratio gives the real listwise cost inequality used by
the convex Gibbs-mixture calculation. -/
theorem lotterySocialCost_le_of_characterization
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hchar : CharacterizationAt σ) (p : Lottery C)
    (hLambda : lambda σ p ≠ ⊤) (d : ConsistentPseudoMetric σ) :
    lotterySocialCost d p ≤
      (1 + 2 * (lambda σ p).toReal) * optimalSocialCost d := by
  have hratio : distortionRatio d p ≤ profileDistortion σ p :=
    le_iSup (fun d' : ConsistentPseudoMetric σ ↦ distortionRatio d' p) d
  by_cases hoptzero : optimalSocialCost d = 0
  · have hcostzero : lotterySocialCost d p = 0 := by
      by_contra hcost
      have hcostpos : 0 < lotterySocialCost d p :=
        lt_of_le_of_ne (lotterySocialCost_nonneg d p) (Ne.symm hcost)
      have hratioTop : distortionRatio d p = ⊤ := by
        rw [distortionRatio, hoptzero]
        exact extendedRatio_pos_zero hcostpos
      have hprofileTop : profileDistortion σ p = ⊤ := by
        rw [hratioTop] at hratio
        exact top_unique hratio
      exact (profileDistortion_ne_top_of_characterization hchar p hLambda) hprofileTop
    rw [hcostzero, hoptzero, mul_zero]
  · have hopt : 0 < optimalSocialCost d :=
      lt_of_le_of_ne (optimalSocialCost_nonneg d) (Ne.symm hoptzero)
    have hratio' :
        distortionRatio d p ≤ 1 + 2 * lambda σ p := by
      simpa only [hchar p] using hratio
    have hmul : (2 * lambda σ p : ENNReal) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) hLambda
    have htop : (1 + 2 * lambda σ p : ENNReal) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨by norm_num, hmul⟩
    have hreal := ENNReal.toReal_mono htop hratio'
    rw [ENNReal.toReal_add (by norm_num) hmul, ENNReal.toReal_mul] at hreal
    norm_num at hreal
    have hquot :
        lotterySocialCost d p / optimalSocialCost d ≤
          1 + 2 * (lambda σ p).toReal := by
      simpa [distortionRatio, extendedRatio_of_pos_denominator hopt,
        ENNReal.toReal_ofReal, div_nonneg (lotterySocialCost_nonneg d p) hopt.le,
        hLambda] using hreal
    exact (div_le_iff₀ hopt).mp hquot

/-- List-specialized real cost consequence of `prop:biased-ratio`. -/
theorem listSocialCost_le_of_characterization
    {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (hchar : CharacterizationAt σ) (L : KList K C) (hK : 0 < K)
    (hfinite : listLambda σ L hK ≠ ⊤)
    (d : ConsistentPseudoMetric σ) :
    lotterySocialCost d (L.toLottery hK) ≤
      (1 + 2 * (listLambda σ L hK).toReal) * optimalSocialCost d := by
  exact lotterySocialCost_le_of_characterization
    hchar (L.toLottery hK) hfinite d

end

end MetricVoting.BiasedMetric



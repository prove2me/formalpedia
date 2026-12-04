-- Prove2me | Definitions.hex_12.hex_4a.Def_MetricVoting_Gibbs_Distortion
-- name    : MetricVoting_Gibbs_Distortion
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:59:36.463586+00:00
-- url     : https://prove2.me/theorems/124aab89-1258-58f8-bb92-b5ac0a7168b3
-- title:
--   Distortion bounds for Gibbs mixtures of list lotteries
-- statement:
--   This module isolates the convexity calculation used in the distortion part of
--   the main theorem.  The listwise biased-metric characterization is supplied as
--   an explicit theorem argument, so this result introduces no axiom while the
--   upstream characterization is formalized separately.

import Definitions.hex_79.hex_eb.Def_MetricVoting_BiasedMetric_Characterization
import Definitions.hex_51.hex_26.Def_MetricVoting_Gibbs_Rule
import Definitions.hex_4a.hex_72.Def_MetricVoting_Gibbs_Variational

/-!
# Distortion bounds for Gibbs mixtures of list lotteries

This module isolates the convexity calculation used in the distortion part of
the main theorem.  The listwise biased-metric characterization is supplied as
an explicit theorem argument, so this result introduces no axiom while the
upstream characterization is formalized separately.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped BigOperators ENNReal

noncomputable section

universe u v

variable {V : Type u} {C : Type v} {σ : Profile V C} {K : ℕ}

/-- The manuscript inverse temperature on ordered `K`-lists over `m`
candidates. -/
def listInverseTemperature (K m : ℕ) (γ u : ℝ) : ℝ :=
  (8 / γ) * (K * Real.log m + u + 1)

/-- The state space of ordered `K`-lists has logarithmic cardinality
`K * log m`. -/
theorem log_card_kList [Fintype C] :
    Real.log (Fintype.card (KList K C)) =
      K * Real.log (Fintype.card C) := by
  rw [Fintype.card_pi_const, Nat.cast_pow, Real.log_pow]

theorem listInverseTemperature_pos [Fintype C] [Nonempty C]
    (γ u : ℝ) (hγ : 0 < γ) (hu : 1 ≤ u) :
    0 < listInverseTemperature K (Fintype.card C) γ u := by
  have hlog : 0 ≤ Real.log (Fintype.card C) :=
    Real.log_natCast_nonneg _
  have hrate : 0 < (K : ℝ) * Real.log (Fintype.card C) + u + 1 := by
    positivity
  unfold listInverseTemperature
  positivity

/-- At the manuscript temperature, the entropy penalty is at most `γ / 8`. -/
theorem log_card_div_listInverseTemperature_le [Fintype C] [Nonempty C]
    (γ u : ℝ) (hγ : 0 < γ) (hu : 1 ≤ u) :
    Real.log (Fintype.card (KList K C)) /
        listInverseTemperature K (Fintype.card C) γ u ≤ γ / 8 := by
  rw [log_card_kList]
  have hlog : 0 ≤ Real.log (Fintype.card C) :=
    Real.log_natCast_nonneg _
  have hterm : 0 ≤ (K : ℝ) * Real.log (Fintype.card C) := by positivity
  have hrate : 0 < (K : ℝ) * Real.log (Fintype.card C) + u + 1 := by
    positivity
  have hη : 0 < listInverseTemperature K (Fintype.card C) γ u :=
    listInverseTemperature_pos γ u hγ hu
  rw [div_le_iff₀ hη]
  unfold listInverseTemperature
  field_simp
  nlinarith

/-- The exact two-step expected-list-energy bound displayed in the distortion
proof of `thm:gibbs-over-lists`. -/
theorem listEnergyExpectation_at_manuscriptTemperature_twoStep
    [Fintype C] [Nonempty C]
    (γ u : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ u)
    (E : KList K C → ENNReal)
    (hfinite : ∃ L, E L ≠ ⊤)
    (hB : ∃ L, E L ≠ ⊤ ∧ (E L).toReal ≤ 1 - γ) :
    let η := listInverseTemperature K (Fintype.card C) γ u
    energyExpectation η E hfinite ≤
        1 - γ + K * Real.log (Fintype.card C) / η ∧
      1 - γ + K * Real.log (Fintype.card C) / η ≤
        1 - 7 * γ / 8 := by
  dsimp only
  let η := listInverseTemperature K (Fintype.card C) γ u
  have hη : 0 < η := listInverseTemperature_pos γ u hγ.1 hu
  have hvar := gibbs_variational_inequality η (1 - γ) E hη hfinite hB
  have hfirst : energyExpectation η E hfinite ≤
      1 - γ + K * Real.log (Fintype.card C) / η := by
    simpa [log_card_kList] using hvar
  have hpenalty : K * Real.log (Fintype.card C) / η ≤ γ / 8 := by
    simpa [η, log_card_kList] using
      (log_card_div_listInverseTemperature_le (K := K) (C := C) γ u hγ.1 hu)
  exact ⟨hfirst, by linarith⟩

/-- Convexity calculation for the Gibbs mixture.  Infinite-energy lists have
zero Gibbs mass and therefore require no listwise cost hypothesis. -/
theorem lotterySocialCost_listCandidateLottery_le
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ)
    (η : ℝ) (E : KList K C → ENNReal)
    (hfinite : ∃ L, E L ≠ ⊤) (hK : 0 < K)
    (hlist : ∀ L, E L ≠ ⊤ →
      lotterySocialCost d (L.toLottery hK) ≤
        (1 + 2 * (E L).toReal) * optimalSocialCost d) :
    lotterySocialCost d (listCandidateLottery η E hfinite hK) ≤
      (1 + 2 * energyExpectation η E hfinite) * optimalSocialCost d := by
  rw [lotterySocialCost_listCandidateLottery]
  calc
    (∑ L : KList K C, probability η E hfinite L *
        lotterySocialCost d (L.toLottery hK)) ≤
        ∑ L : KList K C, probability η E hfinite L *
          ((1 + 2 * finiteEnergy E L) * optimalSocialCost d) := by
      apply Finset.sum_le_sum
      intro L _
      by_cases hL : E L = ⊤
      · have hp : probability η E hfinite L = 0 :=
          probability_apply_of_infinite η E hfinite L hL
        rw [hp]
        norm_num
      · exact mul_le_mul_of_nonneg_left (hlist L hL)
          (probability_nonneg η E hfinite L)
    _ = (1 + 2 * energyExpectation η E hfinite) *
        optimalSocialCost d := by
      calc
        (∑ L : KList K C, probability η E hfinite L *
            ((1 + 2 * finiteEnergy E L) * optimalSocialCost d)) =
            (∑ L : KList K C, probability η E hfinite L *
              (1 + 2 * finiteEnergy E L)) * optimalSocialCost d := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro L _
          ring
        _ = ((∑ L : KList K C, probability η E hfinite L) +
              2 * ∑ L : KList K C,
                probability η E hfinite L * finiteEnergy E L) *
              optimalSocialCost d := by
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro L _
          ring
        _ = (1 + 2 * energyExpectation η E hfinite) *
            optimalSocialCost d := by
          rw [sum_probability_eq_one]
          rfl

/-- Profile-wise convex-mixture bound before the manuscript temperature is
inserted.  This is the first inequality in the displayed chain for
`ρ_σ(Q)`; zero-optimum metrics are included. -/
theorem profileDistortion_listCandidateLottery_le_energyExpectation
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (η : ℝ) (E : KList K C → ENNReal)
    (hfinite : ∃ L, E L ≠ ⊤) (hK : 0 < K)
    (hlist : ∀ d : ConsistentPseudoMetric σ, ∀ L, E L ≠ ⊤ →
      lotterySocialCost d (L.toLottery hK) ≤
        (1 + 2 * (E L).toReal) * optimalSocialCost d) :
    profileDistortion σ (listCandidateLottery η E hfinite hK) ≤
      ENNReal.ofReal (1 + 2 * energyExpectation η E hfinite) := by
  rw [profileDistortion]
  refine iSup_le fun d ↦ ?_
  by_cases hoptzero : optimalSocialCost d = 0
  · have hcostle := lotterySocialCost_listCandidateLottery_le
      d η E hfinite hK (hlist d)
    have hcostzero :
        lotterySocialCost d (listCandidateLottery η E hfinite hK) = 0 := by
      apply le_antisymm
      · simpa [hoptzero] using hcostle
      · exact lotterySocialCost_nonneg d _
    rw [distortionRatio, hcostzero, hoptzero, extendedRatio_zero_zero]
    exact bot_le
  · have hopt : 0 < optimalSocialCost d :=
      lt_of_le_of_ne (optimalSocialCost_nonneg d) (Ne.symm hoptzero)
    rw [distortionRatio, extendedRatio_of_pos_denominator hopt]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hopt).2
    exact lotterySocialCost_listCandidateLottery_le
      d η E hfinite hK (hlist d)

/-- For the actual biased-metric list energy, the expected list distortion is
exactly `1 + 2 E[λ]`, and profile distortion of the Gibbs mixture is bounded
by this expectation.  Together the conjuncts expose the first two relations
in the manuscript's convexity display. -/
theorem profileDistortion_listCandidateLottery_convex_and_energyIdentity
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (sigma : Profile V C) (η : ℝ) (hK : 0 < K)
    (hchar : BiasedMetric.CharacterizationAt sigma)
    (hfinite : ∃ L : KList K C,
      BiasedMetric.listLambda sigma L hK ≠ ⊤) :
    let E : KList K C → ENNReal :=
      fun L ↦ BiasedMetric.listLambda sigma L hK
    profileDistortion sigma (listCandidateLottery η E hfinite hK) ≤
        ENNReal.ofReal
          (∑ L : KList K C, probability η E hfinite L *
            (profileDistortion sigma (L.toLottery hK)).toReal) ∧
      (∑ L : KList K C, probability η E hfinite L *
          (profileDistortion sigma (L.toLottery hK)).toReal) =
        1 + 2 * energyExpectation η E hfinite := by
  dsimp only
  let E : KList K C → ENNReal :=
    fun L ↦ BiasedMetric.listLambda sigma L hK
  have hidentity :
      (∑ L : KList K C, probability η E hfinite L *
          (profileDistortion sigma (L.toLottery hK)).toReal) =
        1 + 2 * energyExpectation η E hfinite := by
    calc
      (∑ L : KList K C, probability η E hfinite L *
          (profileDistortion sigma (L.toLottery hK)).toReal) =
          ∑ L : KList K C, probability η E hfinite L *
            (1 + 2 * finiteEnergy E L) := by
        apply Finset.sum_congr rfl
        intro L _
        by_cases hL : E L = ⊤
        · rw [probability_apply_of_infinite η E hfinite L hL]
          simp
        · rw [hchar (L.toLottery hK)]
          have hLambda : BiasedMetric.lambda sigma (L.toLottery hK) ≠ ⊤ := by
            simpa [E, BiasedMetric.listLambda] using hL
          have hmul :
              (2 * BiasedMetric.lambda sigma (L.toLottery hK) : ENNReal) ≠ ⊤ :=
            ENNReal.mul_ne_top (by norm_num) hLambda
          rw [ENNReal.toReal_add (by norm_num) hmul, ENNReal.toReal_mul]
          norm_num [finiteEnergy, E, BiasedMetric.listLambda]
      _ = (∑ L : KList K C, probability η E hfinite L) +
          2 * ∑ L : KList K C,
            probability η E hfinite L * finiteEnergy E L := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro L _
        ring
      _ = 1 + 2 * energyExpectation η E hfinite := by
        rw [sum_probability_eq_one]
        rfl
  have hconvex :
      profileDistortion sigma (listCandidateLottery η E hfinite hK) ≤
        ENNReal.ofReal (1 + 2 * energyExpectation η E hfinite) := by
    apply profileDistortion_listCandidateLottery_le_energyExpectation
    intro d L hL
    exact BiasedMetric.listSocialCost_le_of_characterization
      hchar L hK hL d
  refine ⟨?_, hidentity⟩
  rwa [hidentity]

/-- Positive-optimum ratio form of
`lotterySocialCost_listCandidateLottery_le`. -/
theorem distortionRatio_listCandidateLottery_le
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ)
    (η : ℝ) (E : KList K C → ENNReal)
    (hfinite : ∃ L, E L ≠ ⊤) (hK : 0 < K)
    (hopt : 0 < optimalSocialCost d)
    (hlist : ∀ L, E L ≠ ⊤ →
      lotterySocialCost d (L.toLottery hK) ≤
        (1 + 2 * (E L).toReal) * optimalSocialCost d) :
    distortionRatio d (listCandidateLottery η E hfinite hK) ≤
      ENNReal.ofReal (1 + 2 * energyExpectation η E hfinite) := by
  rw [distortionRatio, extendedRatio_of_pos_denominator hopt]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hopt).2
  exact lotterySocialCost_listCandidateLottery_le
    d η E hfinite hK hlist

/-- Variational specialization: a single state of energy at most `B` gives
the standard Gibbs-mixture distortion bound. -/
theorem distortionRatio_listCandidateLottery_variational
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ)
    (η B : ℝ) (E : KList K C → ENNReal)
    (hη : 0 < η) (hfinite : ∃ L, E L ≠ ⊤)
    (hB : ∃ L, E L ≠ ⊤ ∧ (E L).toReal ≤ B)
    (hK : 0 < K) (hopt : 0 < optimalSocialCost d)
    (hlist : ∀ L, E L ≠ ⊤ →
      lotterySocialCost d (L.toLottery hK) ≤
        (1 + 2 * (E L).toReal) * optimalSocialCost d) :
    distortionRatio d (listCandidateLottery η E hfinite hK) ≤
      ENNReal.ofReal
        (1 + 2 * (B + Real.log (Fintype.card (KList K C)) / η)) := by
  refine (distortionRatio_listCandidateLottery_le
    d η E hfinite hK hopt hlist).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hvar := gibbs_variational_inequality η B E hη hfinite hB
  linarith

/-- Exact distortion constant in `thm:gibbs-over-lists`, for one consistent
pseudometric.  The listwise biased-metric inequality remains an explicit
theorem argument. -/
theorem distortionRatio_listCandidateLottery_at_manuscript_temperature
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ)
    (γ u : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ u)
    (E : KList K C → ENNReal)
    (hfinite : ∃ L, E L ≠ ⊤)
    (hB : ∃ L, E L ≠ ⊤ ∧ (E L).toReal ≤ 1 - γ)
    (hK : 0 < K)
    (hlist : ∀ L, E L ≠ ⊤ →
      lotterySocialCost d (L.toLottery hK) ≤
        (1 + 2 * (E L).toReal) * optimalSocialCost d) :
    distortionRatio d
        (listCandidateLottery
          (listInverseTemperature K (Fintype.card C) γ u)
          E hfinite hK) ≤
      ENNReal.ofReal (3 - 7 * γ / 4) := by
  let η := listInverseTemperature K (Fintype.card C) γ u
  have hη : 0 < η := listInverseTemperature_pos γ u hγ.1 hu
  by_cases hoptzero : optimalSocialCost d = 0
  · have hcostle := lotterySocialCost_listCandidateLottery_le
      d η E hfinite hK hlist
    have hcostzero :
        lotterySocialCost d (listCandidateLottery η E hfinite hK) = 0 := by
      apply le_antisymm
      · simpa [hoptzero] using hcostle
      · exact lotterySocialCost_nonneg d _
    change distortionRatio d (listCandidateLottery η E hfinite hK) ≤ _
    rw [distortionRatio, hcostzero, hoptzero, extendedRatio_zero_zero]
    exact bot_le
  · have hopt : 0 < optimalSocialCost d :=
      lt_of_le_of_ne (optimalSocialCost_nonneg d) (Ne.symm hoptzero)
    have hvar := distortionRatio_listCandidateLottery_variational
      d η (1 - γ) E hη hfinite hB hK hopt hlist
    refine hvar.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hentropy :=
      log_card_div_listInverseTemperature_le (K := K) (C := C) γ u hγ.1 hu
    dsimp [η] at hentropy ⊢
    linarith

/-- Profile-wise convexity and variational argument for the exact manuscript
constant.  This is the conditional first-stage distortion theorem: the cited
biased-metric characterization is represented only by `hlist`. -/
theorem profileDistortion_listCandidateLottery_at_manuscript_temperature
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (γ u : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ u)
    (E : KList K C → ENNReal)
    (hfinite : ∃ L, E L ≠ ⊤)
    (hB : ∃ L, E L ≠ ⊤ ∧ (E L).toReal ≤ 1 - γ)
    (hK : 0 < K)
    (hlist : ∀ d : ConsistentPseudoMetric σ, ∀ L, E L ≠ ⊤ →
      lotterySocialCost d (L.toLottery hK) ≤
        (1 + 2 * (E L).toReal) * optimalSocialCost d) :
    profileDistortion σ
        (listCandidateLottery
          (listInverseTemperature K (Fintype.card C) γ u)
          E hfinite hK) ≤
      ENNReal.ofReal (3 - 7 * γ / 4) := by
  rw [profileDistortion]
  refine iSup_le fun d ↦ ?_
  exact distortionRatio_listCandidateLottery_at_manuscript_temperature
    d γ u hγ hu E hfinite hB hK (hlist d)

/-- Distortion part of `thm:gibbs-over-lists`, specialized to the manuscript's
biased-metric list energy.  In the first stage, `hchar` is the cited theorem
argument and `hgood` is the profile-wise bounded-list hypothesis. -/
theorem profileDistortion_biasedMetricGibbs
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (K : ℕ) (hK : 0 < K)
    (γ u : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ u)
    (hchar : BiasedMetric.CharacterizationAt σ)
    (hgood : ∃ L : KList K C,
      BiasedMetric.listLambda σ L hK ≠ ⊤ ∧
        (BiasedMetric.listLambda σ L hK).toReal ≤ 1 - γ) :
    let E : KList K C → ENNReal :=
      fun L ↦ BiasedMetric.listLambda σ L hK
    let hfinite : ∃ L, E L ≠ ⊤ := ⟨hgood.choose, hgood.choose_spec.1⟩
    profileDistortion σ
        (listCandidateLottery
          (listInverseTemperature K (Fintype.card C) γ u)
          E hfinite hK) ≤
      ENNReal.ofReal (3 - 7 * γ / 4) := by
  dsimp only
  let E : KList K C → ENNReal :=
    fun L ↦ BiasedMetric.listLambda σ L hK
  have hfinite : ∃ L, E L ≠ ⊤ :=
    ⟨hgood.choose, hgood.choose_spec.1⟩
  have hB : ∃ L, E L ≠ ⊤ ∧ (E L).toReal ≤ 1 - γ := hgood
  apply profileDistortion_listCandidateLottery_at_manuscript_temperature
    γ u hγ hu E hfinite hB hK
  intro d L hL
  exact BiasedMetric.listSocialCost_le_of_characterization
    hchar L hK hL d

end

end MetricVoting.Gibbs



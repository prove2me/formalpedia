-- Prove2me | Definitions.hex_a3.hex_94.Def_MetricVoting_Gibbs_Family
-- name    : MetricVoting_Gibbs_Family
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:06:23.76478+00:00
-- url     : https://prove2.me/theorems/a3940bee-f633-5c65-bade-fa6e47f034f5
-- title:
--   The manuscript Gibbs rule as a universe-polymorphic rule family
-- statement:
--   The first-stage interfaces keep the two cited inputs explicit: the
--   biased-metric characterization and the existence of a uniformly good list.

import Definitions.hex_79.hex_eb.Def_MetricVoting_BiasedMetric_Characterization
import Definitions.hex_12.hex_4a.Def_MetricVoting_Gibbs_Distortion

/-!
# The manuscript Gibbs rule as a universe-polymorphic rule family

The first-stage interfaces keep the two cited inputs explicit: the
biased-metric characterization and the existence of a uniformly good list.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped ENNReal

noncomputable section

universe u v

/-- A profile has a finite `K`-list energy at most `1 - γ`. -/
def GoodListAt
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (K : ℕ) (hK : 0 < K) (γ : ℝ) : Prop :=
  ∃ L : KList K C,
    BiasedMetric.listLambda σ L hK ≠ ⊤ ∧
      (BiasedMetric.listLambda σ L hK).toReal ≤ 1 - γ

/-- The bounded-list hypothesis uniformly over finite nonempty voter types in
one universe, for a fixed candidate type. -/
def UniformGoodListHypothesis
    (C : Type v) (K : ℕ) (hK : 0 < K) (γ : ℝ) : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C],
    ∀ σ : Profile V C, GoodListAt σ K hK γ

/-- The cited biased-metric characterization, uniformly over the same
profile family. -/
def UniformCharacterizationHypothesis (C : Type v) : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C],
    ∀ σ : Profile V C, BiasedMetric.CharacterizationAt σ

/-- The energy landscape of ordered lists at a profile. -/
def listEnergy
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (K : ℕ) (hK : 0 < K) : KList K C → ENNReal :=
  fun L ↦ BiasedMetric.listLambda σ L hK

theorem exists_finite_listEnergy_of_good
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (K : ℕ) (hK : 0 < K) (γ : ℝ)
    (hgood : GoodListAt σ K hK γ) :
    ∃ L, listEnergy σ K hK L ≠ ⊤ :=
  ⟨hgood.choose, hgood.choose_spec.1⟩

/-- The manuscript's Gibbs lottery at one profile. -/
def biasedMetricGibbsOutcome
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (K : ℕ) (hK : 0 < K)
    (γ uParam : ℝ) (hgood : GoodListAt σ K hK γ) : Lottery C :=
  listCandidateLottery
    (listInverseTemperature K (Fintype.card C) γ uParam)
    (listEnergy σ K hK)
    (exists_finite_listEnergy_of_good σ K hK γ hgood)
    hK

/-- A rule family evaluating the same Gibbs construction on every finite
nonempty voter type. -/
def biasedMetricGibbsFamily
    (C : Type v) (K : ℕ) (hK : 0 < K) (γ uParam : ℝ)
    (hgood : UniformGoodListHypothesis.{u, v} C K hK γ) :
    RuleFamily.{u, v} C where
  outcome := fun σ ↦ biasedMetricGibbsOutcome σ K hK γ uParam (hgood σ)

@[simp]
theorem biasedMetricGibbsFamily_outcome
    {C : Type v} (K : ℕ) (hK : 0 < K) (γ uParam : ℝ)
    (hgood : UniformGoodListHypothesis.{u, v} C K hK γ)
    {V : Type u} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) :
    (biasedMetricGibbsFamily C K hK γ uParam hgood).outcome σ =
      biasedMetricGibbsOutcome σ K hK γ uParam (hgood σ) :=
  rfl

/-- Real social-cost form of the manuscript distortion bound. -/
theorem lotterySocialCost_biasedMetricGibbsOutcome_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (d : ConsistentPseudoMetric σ)
    (K : ℕ) (hK : 0 < K) (γ uParam : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hchar : BiasedMetric.CharacterizationAt σ)
    (hgood : GoodListAt σ K hK γ) :
    lotterySocialCost d
        (biasedMetricGibbsOutcome σ K hK γ uParam hgood) ≤
      (3 - 7 * γ / 4) * optimalSocialCost d := by
  let E := listEnergy σ K hK
  let hfinite : ∃ L, E L ≠ ⊤ :=
    exists_finite_listEnergy_of_good σ K hK γ hgood
  let η := listInverseTemperature K (Fintype.card C) γ uParam
  have hη : 0 < η := listInverseTemperature_pos γ uParam hγ.1 hu
  have hB : ∃ L, E L ≠ ⊤ ∧ (E L).toReal ≤ 1 - γ := hgood
  have hlist : ∀ L, E L ≠ ⊤ →
      lotterySocialCost d (L.toLottery hK) ≤
        (1 + 2 * (E L).toReal) * optimalSocialCost d := by
    intro L hL
    exact BiasedMetric.listSocialCost_le_of_characterization
      hchar L hK hL d
  have hmix := lotterySocialCost_listCandidateLottery_le
    d η E hfinite hK hlist
  have hvar := gibbs_variational_inequality η (1 - γ) E hη hfinite hB
  have hentropy :=
    log_card_div_listInverseTemperature_le (K := K) (C := C)
      γ uParam hγ.1 hu
  have hexpect : energyExpectation η E hfinite ≤ 1 - 7 * γ / 8 := by
    dsimp [η] at hvar hentropy
    linarith
  have hcoefficient :
      1 + 2 * energyExpectation η E hfinite ≤ 3 - 7 * γ / 4 := by
    linarith
  change lotterySocialCost d (listCandidateLottery η E hfinite hK) ≤ _
  exact hmix.trans (mul_le_mul_of_nonneg_right hcoefficient
    (optimalSocialCost_nonneg d))

/-- Fixed-size distortion part of `thm:gibbs-over-lists` for the rule family. -/
theorem ruleDistortion_biasedMetricGibbsFamily_le
    {C : Type v} (K : ℕ) (hK : 0 < K) (γ uParam : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hgood : UniformGoodListHypothesis.{u, v} C K hK γ)
    (hchar : UniformCharacterizationHypothesis.{u, v} C)
    {V : Type u} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C] :
    ruleDistortion
        (RuleFamily.fixed
          (biasedMetricGibbsFamily C K hK γ uParam hgood) : VotingRule V C) ≤
      ENNReal.ofReal (3 - 7 * γ / 4) := by
  rw [ruleDistortion]
  refine iSup_le fun σ ↦ ?_
  simpa [biasedMetricGibbsFamily, biasedMetricGibbsOutcome] using
    profileDistortion_biasedMetricGibbs σ K hK γ uParam hγ hu
      (hchar σ) (hgood σ)

end

end MetricVoting.Gibbs



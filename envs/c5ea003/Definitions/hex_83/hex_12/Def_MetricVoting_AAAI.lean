-- Prove2me | Definitions.hex_83.hex_12.Def_MetricVoting_AAAI
-- name    : MetricVoting_AAAI
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:28:32.849481+00:00
-- url     : https://prove2.me/theorems/83129353-fbda-5725-8934-3260b76dbd4c
-- title:
--   Paper-facing theorems
-- statement:
--   This module is the stable interface from TeX claim labels to Lean declarations.
--   Only declarations corresponding to entries in `claims/claims.json` belong here.

import Definitions.hex_42.hex_75.Def_MetricVoting_BiasedMetric_CharacterizationProof
import Definitions.hex_fb.hex_3c.Def_MetricVoting_BiasedMetric_LocalStability
import Definitions.hex_a2.hex_f3.Def_MetricVoting_Baselines_KempeWorstCase
import Definitions.hex_22.hex_61.Def_MetricVoting_Baselines_RandomDictatorshipGuarantees
import Definitions.hex_7b.hex_aa.Def_MetricVoting_Computation_GibbsRangeApproximation
import Definitions.hex_c1.hex_5b.Def_MetricVoting_Gibbs_AbsoluteCorollaries
import Definitions.hex_18.hex_70.Def_MetricVoting_Gibbs_BoundedRandomness
import Definitions.hex_a3.hex_94.Def_MetricVoting_Gibbs_Family
import Definitions.hex_04.hex_a8.Def_MetricVoting_Gibbs_Moments
import Definitions.hex_5e.hex_5a.Def_MetricVoting_Gibbs_PrivacyComparison
import Definitions.hex_47.hex_33.Def_MetricVoting_Gibbs_WeightedStability
import Definitions.hex_5e.hex_2b.Def_MetricVoting_LowerBounds_DeterministicSensitivity
import Definitions.hex_76.hex_ed.Def_MetricVoting_LowerBounds_TwoCandidate
import Definitions.hex_69.hex_8e.Def_MetricVoting_LowerBounds_UniversalPrivacy
import Definitions.hex_a7.hex_f4.Def_MetricVoting_LowerBounds_UniversalSensitivity
import Definitions.hex_1d.hex_45.Def_MetricVoting_LP_ComputedEnergy
import Definitions.hex_17.hex_a0.Def_MetricVoting_LP_RealTemperatureApproximation
import Definitions.hex_0f.hex_13.Def_MetricVoting_Privacy_Main
import Definitions.hex_25.hex_f5.Def_MetricVoting_Sensitivity_KDeletionGibbs
import Definitions.hex_65.hex_50.Def_MetricVoting_Sensitivity_Main
import Definitions.hex_2f.hex_ac.Def_MetricVoting_Transport_MetricBound
import Definitions.hex_dd.hex_0d.Def_MetricVoting_Upstream_AbsoluteClosure

/-!
# Paper-facing theorems

This module is the stable interface from TeX claim labels to Lean declarations.
Only declarations corresponding to entries in `claims/claims.json` belong here.
-/

set_option autoImplicit false

namespace MetricVoting.AAAI

open scoped ENNReal

noncomputable section

universe v

/-- `prop:biased-ratio` (source line 359). -/
theorem biasedMetricRatioCharacterization
    {V C : Type*}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (p : Lottery C) :
    profileDistortion σ p = 1 + 2 * BiasedMetric.lambda σ p :=
  BiasedMetric.characterizationAt σ p

/-- `prop:br-uniform-list`: one list length and one positive distortion gap
work uniformly for every finite nonempty candidate type and every profile.
The second conjunct is the ratio-gap consequence used by the Gibbs rule. -/
theorem boundedRandomnessUniformList :
    ∃ (K : ℕ) (hK : 1 ≤ K) (ε : ℝ),
      ε ∈ Set.Ioc (0 : ℝ) 2 ∧
      ∀ (C : Type v) [Fintype C] [Nonempty C],
        Gibbs.UniformBoundedRandomnessHypothesis.{0, v}
            C K (Nat.zero_lt_of_lt hK) ε ∧
          Gibbs.UniformGoodListHypothesis.{0, v}
            C K (Nat.zero_lt_of_lt hK) (ε / 2) ∧
          ∀ {V : Type} [Fintype V] [Nonempty V],
            ∀ σ : Profile V C, ∃ L : KList K C,
              profileDistortion σ
                  (L.toLottery (Nat.zero_lt_of_lt hK)) ≤
                ENNReal.ofReal (3 - ε) ∧
              BiasedMetric.listLambda σ L (Nat.zero_lt_of_lt hK) ≠ ⊤ ∧
              (BiasedMetric.listLambda σ L
                (Nat.zero_lt_of_lt hK)).toReal ≤ 1 - ε / 2 := by
  let data : Gibbs.AbsoluteBoundedRandomnessData.{0, v} :=
    Upstream.absoluteBoundedRandomnessData
  refine ⟨data.listLength, data.listLength_pos,
    data.distortionGap, data.distortionGap_mem, ?_⟩
  intro C _ _
  let hbr : Gibbs.UniformBoundedRandomnessHypothesis.{0, v}
      C data.listLength data.listLength_pos data.distortionGap :=
    data.guarantee C
  let hgood : Gibbs.UniformGoodListHypothesis.{0, v}
      C data.listLength data.listLength_pos (data.distortionGap / 2) :=
    data.toGoodListData.guarantee C
  refine ⟨hbr, hgood, ?_⟩
  intro V _ _ σ
  obtain ⟨L, hdist⟩ := hbr σ
  refine ⟨L, hdist, ?_⟩
  let lam : ENNReal := BiasedMetric.listLambda σ L data.listLength_pos
  have hsum : (1 + 2 * lam : ENNReal) ≤
      ENNReal.ofReal (3 - data.distortionGap) := by
    rw [BiasedMetric.characterizationAt σ
      (L.toLottery data.listLength_pos)] at hdist
    simpa [lam, BiasedMetric.listLambda] using hdist
  have hsumFinite : (1 + 2 * lam : ENNReal) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum
  have hmulFinite : (2 * lam : ENNReal) ≠ ⊤ :=
    (ENNReal.add_ne_top.mp hsumFinite).2
  have hlamFinite : lam ≠ ⊤ := by
    intro htop
    simp [htop] at hmulFinite
  have hright : 0 ≤ 3 - data.distortionGap := by
    linarith [data.distortionGap_mem.2]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [ENNReal.toReal_add (by norm_num) hmulFinite,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hright] at hreal
  norm_num at hreal
  refine ⟨by simpa [lam] using hlamFinite, ?_⟩
  change lam.toReal ≤ 1 - data.distortionGap / 2
  linarith

/-- `lem:support-normalized-reduction` (source line 415). -/
theorem supportNormalizedReduction
    {V C : Type*} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (L : KList K C) (hK : 0 < K) :
    BiasedMetric.listLambda σ L hK =
      BiasedMetric.listSupportNormalizedLambda σ L hK :=
  BiasedMetric.supportNormalizedReduction σ L hK

/-- `lem:denominator-lower-bound` (source line 436), including the exact
constant `1 / (2 * (K * D + 1))`. -/
theorem denominatorLowerBound
    {V C : Type*} {K : ℕ}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (L : KList K C) (hK : 1 ≤ K)
    (D : ℝ) (hD : 0 ≤ D) :
    (∀ x : BiasedMetric.NormalizedVector C,
      x ∈ BiasedMetric.ListSupportNormalized L hK →
      BiasedMetric.fixedVectorLambda σ (L.toLottery hK) x ≤
          ENNReal.ofReal D →
      1 / (2 * ((K : ℝ) * D + 1)) ≤
        BiasedMetric.biasedDenominator σ x) ∧
    (BiasedMetric.listLambda σ L hK ≤ ENNReal.ofReal D →
      ∀ y ∈ BiasedMetric.ListSupportNormalized L hK,
        1 / (2 * ((K : ℝ) * D + 1)) ≤
          BiasedMetric.biasedDenominator σ y) := by
  constructor
  · intro x hx hratio
    exact BiasedMetric.denominatorLowerBound σ L hK x hx D hD hratio
  · intro hglobal y hy
    exact BiasedMetric.denominatorLowerBound_of_listLambda_le
      σ L hK D hD hglobal y hy

/-- `prop:local-profile-ratio-change` (source line 535), with both directions
of the symmetric local-drift implication and the stated one-voter replacement
and subtype-preserving deletion instances at `Delta = 1 / |V|`. -/
theorem localProfileRatioChangeBound
    {V W C : Type*} {K : ℕ}
    [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W]
    [Fintype C] [Nonempty C]
    (σ : Profile V C) (τ : Profile W C)
    (L : KList K C) (hK : 1 ≤ K) (Δ : ℝ) (hΔ : 0 < Δ)
    (hdrift : BiasedMetric.LocalListAverageDrift σ τ L hK Δ) :
    (BiasedMetric.listLambda σ L hK ≠ ⊤ →
      Δ ≤ 1 / (4 * ((K : ℝ) *
        (BiasedMetric.listLambda σ L hK).toReal + 1)) →
      BiasedMetric.listLambda τ L hK ≠ ⊤ ∧
        |(BiasedMetric.listLambda τ L hK).toReal -
          (BiasedMetric.listLambda σ L hK).toReal| ≤
            BiasedMetric.ratioChangeCoefficient K
              (BiasedMetric.listLambda σ L hK).toReal * Δ) ∧
    (BiasedMetric.listLambda τ L hK ≠ ⊤ →
      Δ ≤ 1 / (4 * ((K : ℝ) *
        (BiasedMetric.listLambda τ L hK).toReal + 1)) →
      BiasedMetric.listLambda σ L hK ≠ ⊤ ∧
        |(BiasedMetric.listLambda τ L hK).toReal -
          (BiasedMetric.listLambda σ L hK).toReal| ≤
            BiasedMetric.ratioChangeCoefficient K
              (BiasedMetric.listLambda τ L hK).toReal * Δ) ∧
    (∀ τr : Profile V C, Profile.ReplacementAdjacent σ τr →
      ((BiasedMetric.listLambda σ L hK ≠ ⊤ →
        1 / (Fintype.card V : ℝ) ≤ 1 / (4 * ((K : ℝ) *
          (BiasedMetric.listLambda σ L hK).toReal + 1)) →
        BiasedMetric.listLambda τr L hK ≠ ⊤ ∧
          |(BiasedMetric.listLambda τr L hK).toReal -
            (BiasedMetric.listLambda σ L hK).toReal| ≤
              BiasedMetric.ratioChangeCoefficient K
                (BiasedMetric.listLambda σ L hK).toReal /
                  (Fintype.card V : ℝ)) ∧
       (BiasedMetric.listLambda τr L hK ≠ ⊤ →
        1 / (Fintype.card V : ℝ) ≤ 1 / (4 * ((K : ℝ) *
          (BiasedMetric.listLambda τr L hK).toReal + 1)) →
        BiasedMetric.listLambda σ L hK ≠ ⊤ ∧
          |(BiasedMetric.listLambda τr L hK).toReal -
            (BiasedMetric.listLambda σ L hK).toReal| ≤
              BiasedMetric.ratioChangeCoefficient K
                (BiasedMetric.listLambda τr L hK).toReal /
                  (Fintype.card V : ℝ)))) ∧
    (∀ (v : V) (hV : 2 ≤ Fintype.card V),
      letI : DecidableEq V := Classical.decEq V
      letI : Fintype {u : V // u ≠ v} := Fintype.ofFinite _
      letI : Nonempty {u : V // u ≠ v} :=
        Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
      ((BiasedMetric.listLambda σ L hK ≠ ⊤ →
        1 / (Fintype.card V : ℝ) ≤ 1 / (4 * ((K : ℝ) *
          (BiasedMetric.listLambda σ L hK).toReal + 1)) →
        BiasedMetric.listLambda (Profile.delete σ v) L hK ≠ ⊤ ∧
          |(BiasedMetric.listLambda (Profile.delete σ v) L hK).toReal -
            (BiasedMetric.listLambda σ L hK).toReal| ≤
              BiasedMetric.ratioChangeCoefficient K
                (BiasedMetric.listLambda σ L hK).toReal /
                  (Fintype.card V : ℝ)) ∧
       (BiasedMetric.listLambda (Profile.delete σ v) L hK ≠ ⊤ →
        1 / (Fintype.card V : ℝ) ≤ 1 / (4 * ((K : ℝ) *
          (BiasedMetric.listLambda (Profile.delete σ v) L hK).toReal + 1)) →
        BiasedMetric.listLambda σ L hK ≠ ⊤ ∧
          |(BiasedMetric.listLambda (Profile.delete σ v) L hK).toReal -
            (BiasedMetric.listLambda σ L hK).toReal| ≤
              BiasedMetric.ratioChangeCoefficient K
                (BiasedMetric.listLambda (Profile.delete σ v) L hK).toReal /
                  (Fintype.card V : ℝ)))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hfinite hsmall
    exact BiasedMetric.localProfileRatioChange
      σ τ L hK Δ hΔ hdrift hfinite hsmall
  · intro hfinite hsmall
    exact BiasedMetric.localProfileRatioChange_symmetric
      σ τ L hK Δ hΔ hdrift hfinite hsmall
  · intro τr hadj
    letI : DecidableEq V := Classical.decEq V
    constructor
    · intro hfinite hsmall
      exact BiasedMetric.localProfileRatioChange_replacement
        L hK hadj hfinite hsmall
    · intro hfinite hsmall
      exact BiasedMetric.localProfileRatioChange_replacement_symmetric
        L hK hadj hfinite hsmall
  · intro v hV
    letI : DecidableEq V := Classical.decEq V
    letI : Fintype {u : V // u ≠ v} := Fintype.ofFinite _
    letI : Nonempty {u : V // u ≠ v} :=
      Fintype.card_pos_iff.mp (by rw [card_subtype_ne]; omega)
    constructor
    · intro hfinite hsmall
      exact BiasedMetric.localProfileRatioChange_delete
        σ L hK v hV hfinite hsmall
    · exact BiasedMetric.localProfileRatioChange_delete_symmetric
        σ L hK v hV

/-- `lem:gibbs-variational` (source line 1055).

The proof parameter `hfinite` carries no mathematical information beyond `hB`;
it only supplies the witness required to construct `PMF.normalize`.  Proof
irrelevance makes the resulting distribution independent of this choice. -/
theorem gibbsVariationalInequality {Ω : Type*} [Fintype Ω]
    (η B : ℝ) (E : Ω → ENNReal) (hη : 0 < η)
    (hfinite : ∃ ω, E ω ≠ ⊤)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B) :
    Gibbs.energyExpectation η E hfinite ≤
      B + Real.log (Fintype.card Ω) / η :=
  Gibbs.gibbs_variational_inequality η B E hη hfinite hB

/-- `lem:gibbs-moments` (source line 1079), with the explicit admissible
constant `2 * (1 + B + r + 2)^r`. -/
theorem gibbsMomentAndTailBounds {Ω : Type*} [Fintype Ω]
    (η B : ℝ) (r : ℕ) (E : Ω → ENNReal)
    (hη : 1 ≤ η) (hB0 : 0 ≤ B)
    (hfinite : ∃ ω, E ω ≠ ⊤)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hcard : Real.log (Fintype.card Ω) ≤ η) :
    Gibbs.shiftedEnergyMoment η E hfinite r ≤ Gibbs.momentConstant r B ∧
      ∀ M : ℝ, 0 ≤ M →
        AntitoneOn (Gibbs.weightedKernel η r) (Set.Ici M) →
        Gibbs.weightedTail η E hfinite r M ≤
          (Fintype.card Ω : ℝ) * (1 + M) ^ r *
            Real.exp (-η * (M - B)) := by
  constructor
  · exact Gibbs.gibbs_shifted_energy_moment_bound η B r E hη hB0 hfinite hB hcard
  · intro M hM hanti
    exact Gibbs.gibbs_weighted_tail_bound η B M r E hη hM hfinite hB hanti

/-- `lem:gibbs-privacy-comparison` (source line 706), for arbitrary events and
including both directions of the comparison. -/
theorem gibbsPrivacyComparisonLemma {Ω : Type*} [Fintype Ω]
    (η B D a Δ : ℝ) (E E' : Ω → ENNReal)
    (hη : 1 ≤ η) (hB0 : 0 ≤ B) (hDB : B < D)
    (hEB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hE'B : ∃ ω, E' ω ≠ ⊤ ∧ (E' ω).toReal ≤ B)
    (hlocal : ∀ ω, min (E ω) (E' ω) ≤ ENNReal.ofReal D →
      E ω ≠ ⊤ ∧ E' ω ≠ ⊤ ∧
        |(E ω).toReal - (E' ω).toReal| ≤ a * Δ)
    (S : Set Ω) :
    (Gibbs.setProbability η E (Gibbs.finiteStateOfEnergyBound E B hEB) S ≤
      Real.exp (2 * Gibbs.privacyTheta η a Δ) *
          Gibbs.setProbability η E'
            (Gibbs.finiteStateOfEnergyBound E' B hE'B) S +
        (1 + Real.exp (Gibbs.privacyTheta η a Δ)) *
          Gibbs.privacyKappa Ω η D B) ∧
    (Gibbs.setProbability η E'
          (Gibbs.finiteStateOfEnergyBound E' B hE'B) S ≤
      Real.exp (2 * Gibbs.privacyTheta η a Δ) *
          Gibbs.setProbability η E (Gibbs.finiteStateOfEnergyBound E B hEB) S +
        (1 + Real.exp (Gibbs.privacyTheta η a Δ)) *
          Gibbs.privacyKappa Ω η D B) :=
  Gibbs.gibbs_privacy_comparison η B D a Δ E E'
    hη hB0 hDB hEB hE'B hlocal S

/-- `lem:energy-dependent-gibbs` and
`eq:energy-weighted-positive-part-bound` (source lines 622 and 637), with
explicit positive constants depending only on `K` and `B`. -/
theorem energyDependentWeightedGibbsStability {Ω : Type*} [Fintype Ω]
    (K : ℕ) (B η Δ : ℝ) (E E' : Ω → ENNReal)
    (hK : 1 ≤ K) (hB0 : 0 ≤ B) (hη : 1 ≤ η)
    (hΔ : Δ ∈ Set.Ioc (0 : ℝ) 1)
    (hfinite : ∃ ω, E ω ≠ ⊤) (hfinite' : ∃ ω, E' ω ≠ ⊤)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B)
    (hB' : ∃ ω, E' ω ≠ ⊤ ∧ (E' ω).toReal ≤ B)
    (hcard : Real.log (Fintype.card Ω) ≤ η)
    (hscale : η * Δ ≤ Gibbs.weightedStabilityThreshold K B)
    (hlocal : Gibbs.LocalEnergyDrift K Δ E E')
    (hlocal' : Gibbs.LocalEnergyDrift K Δ E' E) :
    0 < Gibbs.weightedStabilityThreshold K B ∧
      0 < Gibbs.weightedStabilityConstant K B ∧
      Gibbs.weightedPositiveDiscrepancy η E E' hfinite hfinite' +
        Gibbs.weightedPositiveDiscrepancy η E' E hfinite' hfinite ≤
        Gibbs.weightedStabilityConstant K B * η * Δ := by
  exact ⟨Gibbs.weightedStabilityThreshold_pos K B hK hB0,
    Gibbs.weightedStabilityConstant_pos K B,
    Gibbs.energyDependentWeightedGibbsStability K B η Δ E E'
      hK hB0 hη hΔ hfinite hfinite' hB hB' hcard hscale hlocal hlocal'⟩

/-- `lem:transport-through-opt` (source line 1314), including the general
through-candidate estimate and its optimum specialization. -/
theorem transportThroughOptimum
    {V C : Type*} {σ : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) (p q : Lottery C) (o : C) :
    Transport.candidateEMD d p q ≤
        Transport.candidateExpectedDistance d p o +
          Transport.candidateExpectedDistance d q o ∧
      Transport.candidateExpectedDistance d p o ≤
        lotterySocialCost d p + candidateSocialCost d o ∧
      (candidateSocialCost d o = optimalSocialCost d →
        Transport.candidateExpectedDistance d p o ≤
          lotterySocialCost d p + optimalSocialCost d) := by
  constructor
  · letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
    exact Transport.emd_le_through_point p q o
  · constructor
    · exact Transport.candidateExpectedDistance_le d p o
    · intro ho
      simpa [ho] using Transport.candidateExpectedDistance_le d p o

/-- `thm:gibbs-over-lists`.  The first conjunct is the theorem for every
uniform good-list hypothesis and every `u >= 1`.  The second conjunct
instantiates the unconditional absolute data at `u = 1`, giving one fixed
sub-three rule and an explicit absolute sensitivity constant. -/
theorem averageSensitivityUniformListTheorem
    {C : Type v} [Fintype C] [Nonempty C]
    (n : ℕ) (hn : 2 ≤ n) :
    (∀ (K : ℕ) (hK : 1 ≤ K) (γ uParam : ℝ),
      γ ∈ Set.Ioc (0 : ℝ) 1 → 1 ≤ uParam →
      ∀ hgood : Gibbs.UniformGoodListHypothesis.{0, v} C K
          (Nat.zero_lt_of_lt hK) γ,
        letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        let F := Gibbs.biasedMetricGibbsFamily C K
          (Nat.zero_lt_of_lt hK) γ uParam hgood
        ruleDistortion (RuleFamily.fixed F : VotingRule (Fin n) C) ≤
            ENNReal.ofReal (3 - 7 * γ / 4) ∧
          Sensitivity.averageSensitivity F n hn ≤
            Sensitivity.worstCaseSensitivity F n hn ∧
          Sensitivity.worstCaseSensitivity F n hn ≤
            ENNReal.ofReal
              (Gibbs.sensitivityConstant K γ *
                Gibbs.listSensitivityRate K (Fintype.card C) uParam / n) ∧
          Sensitivity.averageSensitivity F n hn ≤
            ENNReal.ofReal
              (Gibbs.sensitivityConstant K γ *
                Gibbs.listSensitivityRate K (Fintype.card C) uParam / n)) ∧
      (let data : Gibbs.AbsoluteGoodListData.{0, v} :=
          Upstream.absoluteGoodListData
       letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
       let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
         data.listLength_pos data.ratioGap := data.finGoodLists C
       let F : RuleFamily.{0, v} C :=
         Gibbs.biasedMetricGibbsFamily C data.listLength
         data.listLength_pos data.ratioGap 1 hgood
       0 < 7 * data.ratioGap / 4 ∧ 0 < data.sensitivityRateConstant ∧
         ruleDistortion (RuleFamily.fixed F : VotingRule (Fin n) C) ≤
             ENNReal.ofReal (3 - 7 * data.ratioGap / 4) ∧
           Sensitivity.averageSensitivity F n hn ≤
             Sensitivity.worstCaseSensitivity F n hn ∧
           Sensitivity.worstCaseSensitivity F n hn ≤
             ENNReal.ofReal
               (data.sensitivityRateConstant *
                 (Real.log (Fintype.card C) + 1) / n) ∧
           Sensitivity.averageSensitivity F n hn ≤
             ENNReal.ofReal
               (data.sensitivityRateConstant *
                 (Real.log (Fintype.card C) + 1) / n)) := by
  constructor
  · intro K hK γ uParam hγ hu hgood
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let F := Gibbs.biasedMetricGibbsFamily C K (Nat.zero_lt_of_lt hK)
      γ uParam hgood
    refine ⟨?_, Sensitivity.averageSensitivity_le_worstCaseSensitivity
      F n hn, ?_, ?_⟩
    · simpa [F] using
        (Gibbs.ruleDistortion_biasedMetricGibbsFamily_le
          K (Nat.zero_lt_of_lt hK) γ uParam hγ hu hgood
            (BiasedMetric.uniformCharacterization C)
          (V := Fin n))
    · simpa [F] using
        (Gibbs.worstCaseSensitivity_biasedMetricGibbsFamily_le
          K hK γ uParam hγ hu hgood
            (BiasedMetric.uniformCharacterization C) n hn)
    · simpa [F] using
        (Gibbs.averageSensitivity_biasedMetricGibbsFamily_le
          K hK γ uParam hγ hu hgood
            (BiasedMetric.uniformCharacterization C) n hn)
  · let data : Gibbs.AbsoluteGoodListData.{0, v} :=
      Upstream.absoluteGoodListData
    exact ⟨div_pos (mul_pos (by norm_num) data.ratioGap_mem.1) (by norm_num),
      data.sensitivityRateConstant_pos,
      (data.gibbsOneGuarantees n hn).1,
      Sensitivity.averageSensitivity_le_worstCaseSensitivity _ n hn,
      (data.gibbsOneGuarantees n hn).2⟩

/-- The constructed `u = 1` Gibbs rule has its actual distortion bounded by
`3 - 7 * ratioGap / 4`, and that certified improvement is strictly larger
than the manuscript's displayed `59 / 10^10`. -/
theorem explicitDistortionGap
    {C : Type v} [Fintype C] [Nonempty C]
    (n : ℕ) (hn : 2 ≤ n) :
    let data : Gibbs.AbsoluteGoodListData.{0, v} :=
      Upstream.absoluteGoodListData
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
      data.listLength_pos data.ratioGap := data.finGoodLists C
    let F : RuleFamily.{0, v} C :=
      Gibbs.biasedMetricGibbsFamily C data.listLength
        data.listLength_pos data.ratioGap 1 hgood
    ruleDistortion (RuleFamily.fixed F : VotingRule (Fin n) C) ≤
        ENNReal.ofReal (3 - 7 * data.ratioGap / 4) ∧
      (59 : ℝ) / 10000000000 < 7 * data.ratioGap / 4 ∧
      ruleDistortion (RuleFamily.fixed F : VotingRule (Fin n) C) <
        ENNReal.ofReal (3 - (59 : ℝ) / 10000000000) := by
  let data : Gibbs.AbsoluteGoodListData.{0, v} :=
    Upstream.absoluteGoodListData
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
    data.listLength_pos data.ratioGap := data.finGoodLists C
  let F : RuleFamily.{0, v} C :=
    Gibbs.biasedMetricGibbsFamily C data.listLength
      data.listLength_pos data.ratioGap 1 hgood
  have hdist := (data.gibbsOneGuarantees (C := C) n hn).1
  have hgap : (59 : ℝ) / 10000000000 < 7 * data.ratioGap / 4 := by
    simpa [data] using Upstream.absoluteGibbsGap_gt_displayedGap
  have hreal : 3 - 7 * data.ratioGap / 4 <
      3 - (59 : ℝ) / 10000000000 := by
    linarith
  have hpositive : 0 < 3 - (59 : ℝ) / 10000000000 := by
    norm_num
  have hofReal : ENNReal.ofReal (3 - 7 * data.ratioGap / 4) <
      ENNReal.ofReal (3 - (59 : ℝ) / 10000000000) :=
    (ENNReal.ofReal_lt_ofReal_iff hpositive).2 hreal
  exact ⟨hdist, hgap, hdist.trans_lt hofReal⟩

/-- `thm:gibbs-privacy`.  The privacy statement is for the released winner
under replacement adjacency, with the exact constants from the manuscript. -/
theorem approximatePrivacyUniformListTheorem
    {C : Type v} [Fintype C] [Nonempty C]
    (n : ℕ) (hn : 1 ≤ n) :
    (∀ (K : ℕ) (hK : 1 ≤ K) (γ uParam : ℝ),
      γ ∈ Set.Ioc (0 : ℝ) 1 → 1 ≤ uParam →
      ∀ hgood : Gibbs.UniformGoodListHypothesis.{0, v} C K
          (Nat.zero_lt_of_lt hK) γ,
        Gibbs.listPrivacySizeThreshold K γ ≤ (n : ℝ) →
        letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        let F := Gibbs.biasedMetricGibbsFamily C K
          (Nat.zero_lt_of_lt hK) γ uParam hgood
        ruleDistortion (RuleFamily.fixed (V := Fin n) F) ≤
            ENNReal.ofReal (3 - 7 * γ / 4) ∧
          ApproxDifferentiallyPrivate
            (RuleFamily.fixed (V := Fin n) F)
            (Gibbs.listPrivacyEpsilon K (Fintype.card C) n γ uParam)
            (Real.exp (-uParam))) ∧
      (let data : Gibbs.AbsoluteGoodListData.{0, v} :=
          Upstream.absoluteGoodListData
       let privacyConstant :=
         max data.privacySizeConstant data.privacyRateConstant
       0 < 7 * data.ratioGap / 4 ∧ 0 < privacyConstant ∧
         ∀ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) 1 →
           privacyConstant ≤ (n : ℝ) →
           letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
           let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
             data.listLength_pos data.ratioGap := data.finGoodLists C
           let F : RuleFamily.{0, v} C :=
             Gibbs.biasedMetricGibbsFamily C data.listLength
               data.listLength_pos data.ratioGap
                 (Gibbs.deltaTemperatureParameter δ) hgood
           ruleDistortion (RuleFamily.fixed (V := Fin n) F) ≤
               ENNReal.ofReal (3 - 7 * data.ratioGap / 4) ∧
             Gibbs.listPrivacyEpsilon data.listLength (Fintype.card C) n
                 data.ratioGap (Gibbs.deltaTemperatureParameter δ) ≤
               privacyConstant *
                 (Real.log (Fintype.card C) + Real.log (1 / δ) + 1) / n ∧
             ApproxDifferentiallyPrivate
               (RuleFamily.fixed (V := Fin n) F)
               (Gibbs.listPrivacyEpsilon data.listLength (Fintype.card C) n
                 data.ratioGap (Gibbs.deltaTemperatureParameter δ)) δ) := by
  constructor
  · intro K hK γ uParam hγ hu hgood hsize
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    simpa using
      (Gibbs.biasedMetricGibbs_distortion_and_approximatePrivacy
        K (Nat.zero_lt_of_lt hK) γ uParam hγ hu hgood
          (BiasedMetric.uniformCharacterization C) n
          (by omega) hsize)
  · let data : Gibbs.AbsoluteGoodListData.{0, v} :=
      Upstream.absoluteGoodListData
    let privacyConstant :=
      max data.privacySizeConstant data.privacyRateConstant
    refine ⟨div_pos (mul_pos (by norm_num) data.ratioGap_mem.1) (by norm_num),
      ?_, ?_⟩
    · exact data.privacySizeConstant_pos.trans_le (le_max_left _ _)
    intro δ hδ hcommon
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
      data.listLength_pos data.ratioGap := data.finGoodLists C
    let F : RuleFamily.{0, v} C :=
      Gibbs.biasedMetricGibbsFamily C data.listLength
        data.listLength_pos data.ratioGap
          (Gibbs.deltaTemperatureParameter δ) hgood
    have hbase :=
      Gibbs.biasedMetricGibbs_distortion_and_approximatePrivacy
        data.listLength data.listLength_pos data.ratioGap
          (Gibbs.deltaTemperatureParameter δ) data.ratioGap_mem
            (Gibbs.one_le_deltaTemperatureParameter δ) hgood
              (BiasedMetric.uniformCharacterization C) n (by omega)
                (by simpa [Gibbs.AbsoluteGoodListData.privacySizeConstant]
                  using hcommon.trans' (le_max_left _ _))
    have hrateBase := data.privacyEpsilon_delta_le
      (Fintype.card C) n (by omega) δ hδ
    have hlogm : 0 ≤ Real.log (Fintype.card C : ℝ) :=
      Real.log_natCast_nonneg _
    have honeDiv : 1 < 1 / δ := by
      rw [lt_div_iff₀ hδ.1]
      simpa using hδ.2
    have hlogδ : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg honeDiv.le
    have hfactor : 0 ≤
        Real.log (Fintype.card C : ℝ) + Real.log (1 / δ) + 1 := by
      positivity
    have hcoefficient : data.privacyRateConstant ≤ privacyConstant :=
      le_max_right _ _
    have hrate :
        data.privacyRateConstant *
              (Real.log (Fintype.card C) + Real.log (1 / δ) + 1) / n ≤
          privacyConstant *
              (Real.log (Fintype.card C) + Real.log (1 / δ) + 1) / n := by
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_div_iff_of_pos_right hnpos]
      exact mul_le_mul_of_nonneg_right hcoefficient hfactor
    have hDP :=
      Gibbs.approximateDifferentialPrivacy_biasedMetricGibbsFamily_delta
        data.listLength data.listLength_pos data.ratioGap δ
          data.ratioGap_mem hδ hgood n (by omega)
            (by simpa [Gibbs.AbsoluteGoodListData.privacySizeConstant]
              using hcommon.trans' (le_max_left _ _))
    exact ⟨hbase.1, hrateBase.trans hrate, hDP⟩

/-- The privacy-tuned rule `Q_δ` inherits the paper's worst-case sensitivity
bound, with `u_δ = max {1, log (1 / δ)}`. -/
theorem qDeltaSensitivity
    {C : Type v} [Fintype C] [Nonempty C]
    (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (hn : 2 ≤ n) :
    let data : Gibbs.AbsoluteGoodListData.{0, v} :=
      Upstream.absoluteGoodListData
    let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
      data.listLength_pos data.ratioGap := data.finGoodLists C
    let F : RuleFamily.{0, v} C :=
      Gibbs.biasedMetricGibbsFamily C data.listLength data.listLength_pos
        data.ratioGap (Gibbs.deltaTemperatureParameter δ) hgood
    0 < data.sensitivityRateConstant ∧
      Sensitivity.worstCaseSensitivity F n hn ≤
        ENNReal.ofReal
          (Gibbs.sensitivityConstant data.listLength data.ratioGap *
            Gibbs.listSensitivityRate data.listLength (Fintype.card C)
              (Gibbs.deltaTemperatureParameter δ) / n) ∧
      Sensitivity.worstCaseSensitivity F n hn ≤
        ENNReal.ofReal
          (data.sensitivityRateConstant *
            (Real.log (Fintype.card C) + Real.log (1 / δ) + 1) / n) := by
  let data : Gibbs.AbsoluteGoodListData.{0, v} :=
    Upstream.absoluteGoodListData
  let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
    data.listLength_pos data.ratioGap := data.finGoodLists C
  let F : RuleFamily.{0, v} C :=
    Gibbs.biasedMetricGibbsFamily C data.listLength data.listLength_pos
      data.ratioGap (Gibbs.deltaTemperatureParameter δ) hgood
  have hexact :=
    Gibbs.worstCaseSensitivity_biasedMetricGibbsFamily_delta_le
      data.listLength data.listLength_pos data.ratioGap δ
        data.ratioGap_mem hδ hgood (BiasedMetric.uniformCharacterization C) n hn
  have hrate := data.sensitivityCoefficient_delta_le
    (Fintype.card C) n (by omega) δ hδ
  exact ⟨data.sensitivityRateConstant_pos, hexact,
    hexact.trans (ENNReal.ofReal_le_ofReal hrate)⟩

/-- The `delta = 1 / n` specialization stated in the contribution summary:
the released winner is `(epsilon, 1 / n)`-DP and the same rule has the
corresponding worst-case sensitivity bound. -/
theorem inverseVoterCountPrivacyAndSensitivity
    {C : Type v} [Fintype C] [Nonempty C]
    (n : ℕ) (hn : 2 ≤ n) :
    let data : Gibbs.AbsoluteGoodListData.{0, v} :=
      Upstream.absoluteGoodListData
    0 < 7 * data.ratioGap / 4 ∧
      0 < data.sensitivityRateConstant ∧
      0 < data.privacyRateConstant ∧
      (data.privacySizeConstant ≤ (n : ℝ) →
      letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      let δ : ℝ := 1 / n
      let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
        data.listLength_pos data.ratioGap := data.finGoodLists C
      let F : RuleFamily.{0, v} C :=
        Gibbs.biasedMetricGibbsFamily C data.listLength data.listLength_pos
          data.ratioGap (Gibbs.deltaTemperatureParameter δ) hgood
      let sensitivityRate := data.sensitivityRateConstant *
        (Real.log (Fintype.card C) + Real.log n + 1) / n
      let privacyRate := data.privacyRateConstant *
        (Real.log (Fintype.card C) + Real.log n + 1) / n
      ruleDistortion (RuleFamily.fixed (V := Fin n) F) ≤
          ENNReal.ofReal (3 - 7 * data.ratioGap / 4) ∧
        Sensitivity.worstCaseSensitivity F n hn ≤
          ENNReal.ofReal sensitivityRate ∧
        Gibbs.listPrivacyEpsilon data.listLength (Fintype.card C) n
            data.ratioGap (Gibbs.deltaTemperatureParameter δ) ≤ privacyRate ∧
        ApproxDifferentiallyPrivate
          (RuleFamily.fixed (V := Fin n) F)
          (Gibbs.listPrivacyEpsilon data.listLength (Fintype.card C) n
            data.ratioGap (Gibbs.deltaTemperatureParameter δ)) δ) := by
  let data : Gibbs.AbsoluteGoodListData.{0, v} :=
    Upstream.absoluteGoodListData
  refine ⟨div_pos (mul_pos (by norm_num) data.ratioGap_mem.1) (by norm_num),
    data.sensitivityRateConstant_pos, data.privacyRateConstant_pos, ?_⟩
  intro hsize
  exact data.gibbsInverseVoterCountGuarantees (C := C) n hn hsize

/-- `cor:k-deletion-average-sensitivity`, with the exact telescoping sum and
the paper's `4k/n` simplification when `k ≤ n/2`.  Deleted voters are retained
as an explicit finite set and the remaining voter type is a subtype. -/
theorem kDeletionWorstCaseSensitivity
    {C : Type v} [Fintype C] [Nonempty C]
    (n k : ℕ) (hkpos : 0 < k) (hk : k < n) :
    (∀ (K : ℕ) (hK : 1 ≤ K) (γ uParam : ℝ),
      γ ∈ Set.Ioc (0 : ℝ) 1 → 1 ≤ uParam →
      ∀ hgood : Gibbs.UniformGoodListHypothesis.{0, v} C K
          (Nat.zero_lt_of_lt hK) γ,
        let F := Gibbs.biasedMetricGibbsFamily C K
          (Nat.zero_lt_of_lt hK) γ uParam hgood
        Sensitivity.kDeletionSensitivity F n k hk ≤
            ENNReal.ofReal
              ((Gibbs.sensitivityConstant K γ *
                  Gibbs.listSensitivityRate K (Fintype.card C) uParam) *
                Sensitivity.deletionTelescopingWeight n k) ∧
          (k ≤ n / 2 →
            Sensitivity.kDeletionSensitivity F n k hk ≤
              ENNReal.ofReal
                (4 * (Gibbs.sensitivityConstant K γ *
                  Gibbs.listSensitivityRate K (Fintype.card C) uParam) *
                    k / n))) ∧
      (let data : Gibbs.AbsoluteGoodListData.{0, v} :=
          Upstream.absoluteGoodListData
       let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
         data.listLength_pos data.ratioGap := data.finGoodLists C
       let F : RuleFamily.{0, v} C :=
         Gibbs.biasedMetricGibbsFamily C data.listLength data.listLength_pos
           data.ratioGap 1 hgood
       Sensitivity.kDeletionSensitivity F n k hk ≤
           ENNReal.ofReal
             ((Gibbs.sensitivityConstant data.listLength data.ratioGap *
                 Gibbs.listSensitivityRate data.listLength
                   (Fintype.card C) 1) *
               Sensitivity.deletionTelescopingWeight n k) ∧
         (k ≤ n / 2 →
           Sensitivity.kDeletionSensitivity F n k hk ≤
             ENNReal.ofReal
               (4 * (Gibbs.sensitivityConstant data.listLength
                   data.ratioGap * Gibbs.listSensitivityRate data.listLength
                     (Fintype.card C) 1) * k / n))) := by
  constructor
  · intro K hK γ uParam hγ hu hgood
    dsimp only
    constructor
    · exact Gibbs.kDeletionSensitivity_biasedMetricGibbsFamily_le
        K hK γ uParam hγ hu hgood
          (BiasedMetric.uniformCharacterization C) n k hk
    · intro hkhalf
      simpa only using
        (Gibbs.kDeletionSensitivity_biasedMetricGibbsFamily_le_four_mul_div
          K hK γ uParam hγ hu hgood
            (BiasedMetric.uniformCharacterization C) n k hkpos hkhalf)
  · exact Upstream.absoluteGoodListData.gibbsKDeletionGuarantees
      (C := C) 1 (by norm_num) n k hkpos hk

/-- The two unconditional upper-bound constructions stated in the abstract:
the `u = 1` rule has the absolute sub-three distortion and sensitivity rate
for every `n >= 2`, while the privacy-tuned rule has the corresponding
sensitivity and released-winner replacement-DP rates above one absolute
sample-size threshold. -/
theorem abstractMainGuarantees
    {C : Type v} [Fintype C] [Nonempty C]
    (n : ℕ) (hn : 2 ≤ n) :
    let data : Gibbs.AbsoluteGoodListData.{0, v} :=
      Upstream.absoluteGoodListData
    let privacyConstant :=
      max data.privacySizeConstant data.privacyRateConstant
    0 < 7 * data.ratioGap / 4 ∧
      0 < data.sensitivityRateConstant ∧
      0 < privacyConstant ∧
      (letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
       let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
         data.listLength_pos data.ratioGap := data.finGoodLists C
       let F : RuleFamily.{0, v} C :=
         Gibbs.biasedMetricGibbsFamily C data.listLength data.listLength_pos
           data.ratioGap 1 hgood
       ruleDistortion (RuleFamily.fixed (V := Fin n) F) ≤
           ENNReal.ofReal (3 - 7 * data.ratioGap / 4) ∧
         Sensitivity.worstCaseSensitivity F n hn ≤
           ENNReal.ofReal
             (data.sensitivityRateConstant *
               (Real.log (Fintype.card C) + 1) / n)) ∧
      (∀ δ : ℝ, δ ∈ Set.Ioo (0 : ℝ) 1 →
        privacyConstant ≤ (n : ℝ) →
        letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
          data.listLength_pos data.ratioGap := data.finGoodLists C
        let F : RuleFamily.{0, v} C :=
          Gibbs.biasedMetricGibbsFamily C data.listLength data.listLength_pos
            data.ratioGap (Gibbs.deltaTemperatureParameter δ) hgood
        let sensitivityRate := data.sensitivityRateConstant *
          (Real.log (Fintype.card C) + Real.log (1 / δ) + 1) / n
        let privacyRate := privacyConstant *
          (Real.log (Fintype.card C) + Real.log (1 / δ) + 1) / n
        ruleDistortion (RuleFamily.fixed (V := Fin n) F) ≤
            ENNReal.ofReal (3 - 7 * data.ratioGap / 4) ∧
          Sensitivity.worstCaseSensitivity F n hn ≤
            ENNReal.ofReal sensitivityRate ∧
          Gibbs.listPrivacyEpsilon data.listLength (Fintype.card C) n
              data.ratioGap (Gibbs.deltaTemperatureParameter δ) ≤
            privacyRate ∧
          ApproxDifferentiallyPrivate
            (RuleFamily.fixed (V := Fin n) F)
            (Gibbs.listPrivacyEpsilon data.listLength (Fintype.card C) n
              data.ratioGap (Gibbs.deltaTemperatureParameter δ)) δ) := by
  let data : Gibbs.AbsoluteGoodListData.{0, v} :=
    Upstream.absoluteGoodListData
  let privacyConstant :=
    max data.privacySizeConstant data.privacyRateConstant
  have hgap : 0 < 7 * data.ratioGap / 4 := by
    exact div_pos (mul_pos (by norm_num) data.ratioGap_mem.1) (by norm_num)
  have hsensitivity : 0 < data.sensitivityRateConstant :=
    data.sensitivityRateConstant_pos
  have hprivacy : 0 < privacyConstant :=
    data.privacySizeConstant_pos.trans_le (le_max_left _ _)
  refine ⟨hgap, hsensitivity, hprivacy, ?_, ?_⟩
  · have hone := data.gibbsOneGuarantees (C := C) n hn
    exact ⟨hone.1, hone.2.1⟩
  · intro δ hδ hcommon
    have hsize : data.privacySizeConstant ≤ (n : ℝ) :=
      (le_max_left _ _).trans hcommon
    have hbase := data.gibbsDeltaGuarantees (C := C) δ hδ n hn hsize
    have hlogm : 0 ≤ Real.log (Fintype.card C : ℝ) :=
      Real.log_natCast_nonneg _
    have honeDiv : 1 < 1 / δ := by
      rw [lt_div_iff₀ hδ.1]
      simpa using hδ.2
    have hlogδ : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg honeDiv.le
    have hfactor : 0 ≤
        Real.log (Fintype.card C : ℝ) + Real.log (1 / δ) + 1 := by
      positivity
    have hcoefficient : data.privacyRateConstant ≤ privacyConstant :=
      le_max_right _ _
    have hrate :
        data.privacyRateConstant *
              (Real.log (Fintype.card C) + Real.log (1 / δ) + 1) / n ≤
          privacyConstant *
              (Real.log (Fintype.card C) + Real.log (1 / δ) + 1) / n := by
      have hnpos : (0 : ℝ) < n := by
        exact_mod_cast (show 0 < n by omega)
      rw [div_le_div_iff_of_pos_right hnpos]
      exact mul_le_mul_of_nonneg_right hcoefficient hfactor
    exact ⟨hbase.1, hbase.2.1, hbase.2.2.1.trans hrate,
      hbase.2.2.2⟩

/-- `prop:rd`, including distortion, average sensitivity, the two-candidate
worst-case witness, and replacement differential privacy. -/
theorem randomDictatorshipGuarantees
    (C : Type*) [Fintype C] [Nonempty C] (n : ℕ) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) :=
      ⟨RandomDictatorship.firstVoter n (by omega)⟩
    ruleDistortion
        (fun σ : Profile (Fin n) C ↦ RandomDictatorship.outcome σ) ≤
      ENNReal.ofReal (3 - 2 / (n : ℝ)) ∧
    RandomDictatorship.averageSensitivity C n hn ≤
        ENNReal.ofReal (4 / (n : ℝ)) ∧
    1 ≤ RandomDictatorship.worstCaseSensitivity n hn ∧
    ApproxDifferentiallyPrivate
      (fun σ : Profile (Fin n) C ↦ RandomDictatorship.outcome σ)
      0 (1 / (n : ℝ)) :=
  RandomDictatorship.guarantees C n hn

/-- `prop:kempe`, including the size-fixed distortion and average-sensitivity
upper bounds, the three-candidate worst-case witness, and replacement
differential privacy. -/
theorem kempeRandomizedRuleGuarantees
    (C : Type*) [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (n : ℕ) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ruleDistortion
        (fun σ : Profile (Fin n) C ↦ Kempe.outcome hC σ) ≤
      ENNReal.ofReal (3 - 2 / (Fintype.card C : ℝ)) ∧
    Kempe.averageSensitivity C hC n hn ≤
        ENNReal.ofReal (28 / (n : ℝ)) ∧
    ENNReal.ofReal
        (1 / 2 + (n : ℝ) /
          (2 * (((n - 1 : ℕ) : ℝ) ^ 2 + 1))) ≤
      Kempe.worstCaseSensitivity n hn ∧
    ApproxDifferentiallyPrivate
      (fun σ : Profile (Fin n) C ↦ Kempe.outcome hC σ) 0
        (min 1 (9 / (n : ℝ))) :=
  Kempe.guarantees C hC n hn

/-- `prop:universal-one-over-n-lower`. -/
theorem universalOneOverNLowerBound
    (F : RuleFamily Bool)
    (hfinite : DeterministicSensitivity.HasFiniteDistortion F)
    (n : ℕ) (hn : 2 ≤ n) :
    (1 : ENNReal) / (2 * (n : ENNReal)) ≤
        DeterministicSensitivity.averageSensitivity F n hn ∧
      (1 : ENNReal) / (2 * (n : ENNReal)) ≤
        DeterministicSensitivity.worstCaseSensitivity F n hn :=
  UniversalSensitivity.universal_one_over_n_lower F hfinite n hn

/-- The `Q^{(1)}` row of Table 1. -/
theorem tableGibbsUOne
    {C : Type v} [Fintype C] [Nonempty C]
    (n : ℕ) (hn : 2 ≤ n) :
    let data : Gibbs.AbsoluteGoodListData.{0, v} :=
      Upstream.absoluteGoodListData
    0 < 7 * data.ratioGap / 4 ∧
      0 < data.sensitivityRateConstant ∧
      letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
        data.listLength_pos data.ratioGap := data.finGoodLists C
      let F : RuleFamily.{0, v} C :=
        Gibbs.biasedMetricGibbsFamily C data.listLength data.listLength_pos
          data.ratioGap 1 hgood
      ruleDistortion (RuleFamily.fixed F : VotingRule (Fin n) C) ≤
          ENNReal.ofReal (3 - 7 * data.ratioGap / 4) ∧
        Sensitivity.worstCaseSensitivity F n hn ≤
          ENNReal.ofReal
            (data.sensitivityRateConstant *
              (Real.log (Fintype.card C) + 1) / n) ∧
        Sensitivity.averageSensitivity F n hn ≤
          ENNReal.ofReal
            (data.sensitivityRateConstant *
              (Real.log (Fintype.card C) + 1) / n) := by
  let data : Gibbs.AbsoluteGoodListData.{0, v} :=
    Upstream.absoluteGoodListData
  exact ⟨div_pos (mul_pos (by norm_num) data.ratioGap_mem.1) (by norm_num),
    data.sensitivityRateConstant_pos, data.gibbsOneGuarantees n hn⟩

/-- The `Q_δ` row of Table 1, including its distortion, worst-case
sensitivity, and released-winner replacement-DP conclusions. -/
theorem tableGibbsDelta
    {C : Type v} [Fintype C] [Nonempty C]
    (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (hn : 2 ≤ n) :
    let data : Gibbs.AbsoluteGoodListData.{0, v} :=
      Upstream.absoluteGoodListData
    0 < 7 * data.ratioGap / 4 ∧
      0 < data.sensitivityRateConstant ∧
      0 < data.privacyRateConstant ∧
      (data.privacySizeConstant ≤ (n : ℝ) →
        letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        let hgood : Gibbs.UniformGoodListHypothesis.{0, v} C data.listLength
          data.listLength_pos data.ratioGap := data.finGoodLists C
        let F : RuleFamily.{0, v} C :=
          Gibbs.biasedMetricGibbsFamily C data.listLength data.listLength_pos
            data.ratioGap (Gibbs.deltaTemperatureParameter δ) hgood
        let sensitivityRate := data.sensitivityRateConstant *
          (Real.log (Fintype.card C) + Real.log (1 / δ) + 1) / n
        let privacyRate := data.privacyRateConstant *
          (Real.log (Fintype.card C) + Real.log (1 / δ) + 1) / n
        ruleDistortion (RuleFamily.fixed (V := Fin n) F) ≤
            ENNReal.ofReal (3 - 7 * data.ratioGap / 4) ∧
          Sensitivity.worstCaseSensitivity F n hn ≤
            ENNReal.ofReal sensitivityRate ∧
          Gibbs.listPrivacyEpsilon data.listLength (Fintype.card C) n
              data.ratioGap (Gibbs.deltaTemperatureParameter δ) ≤ privacyRate ∧
          ApproxDifferentiallyPrivate
            (RuleFamily.fixed (V := Fin n) F)
            (Gibbs.listPrivacyEpsilon data.listLength (Fintype.card C) n
              data.ratioGap
              (Gibbs.deltaTemperatureParameter δ)) δ) := by
  let data : Gibbs.AbsoluteGoodListData.{0, v} :=
    Upstream.absoluteGoodListData
  refine ⟨div_pos (mul_pos (by norm_num) data.ratioGap_mem.1) (by norm_num),
    data.sensitivityRateConstant_pos, data.privacyRateConstant_pos, ?_⟩
  intro hsize
  exact data.gibbsDeltaGuarantees δ hδ n hn hsize

/-- The Random Dictatorship row of Table 1 is a direct consequence of
`prop:rd`. -/
theorem tableRandomDictatorship
    (C : Type*) [Fintype C] [Nonempty C] (n : ℕ) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) :=
      ⟨RandomDictatorship.firstVoter n (by omega)⟩
    ruleDistortion
        (fun σ : Profile (Fin n) C ↦ RandomDictatorship.outcome σ) ≤
      ENNReal.ofReal (3 - 2 / (n : ℝ)) ∧
    RandomDictatorship.averageSensitivity C n hn ≤
        ENNReal.ofReal (4 / (n : ℝ)) ∧
    1 ≤ RandomDictatorship.worstCaseSensitivity n hn ∧
    ApproxDifferentiallyPrivate
      (fun σ : Profile (Fin n) C ↦ RandomDictatorship.outcome σ)
      0 (1 / (n : ℝ)) :=
  randomDictatorshipGuarantees C n hn

/-- The Kempe-rule row of Table 1 is a direct consequence of `prop:kempe`. -/
theorem tableKempe
    (C : Type*) [Fintype C] [Nonempty C]
    (hC : 2 ≤ Fintype.card C) (n : ℕ) (hn : 2 ≤ n) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ruleDistortion
        (fun σ : Profile (Fin n) C ↦ Kempe.outcome hC σ) ≤
      ENNReal.ofReal (3 - 2 / (Fintype.card C : ℝ)) ∧
    Kempe.averageSensitivity C hC n hn ≤
        ENNReal.ofReal (28 / (n : ℝ)) ∧
    ENNReal.ofReal
        (1 / 2 + (n : ℝ) /
          (2 * (((n - 1 : ℕ) : ℝ) ^ 2 + 1))) ≤
      Kempe.worstCaseSensitivity n hn ∧
    ApproxDifferentiallyPrivate
      (fun σ : Profile (Fin n) C ↦ Kempe.outcome hC σ) 0
        (min 1 (9 / (n : ℝ))) :=
  kempeRandomizedRuleGuarantees C hC n hn

/-- The universal-lower-bound row of Table 1, with its sensitivity and
privacy conclusions bundled for one rule family. -/
theorem tableUniversalLowerBounds
    (F : RuleFamily Bool)
    (hfinite : DeterministicSensitivity.HasFiniteDistortion F)
    (n : ℕ) (hn : 2 ≤ n) (ε δ : ℝ)
    (hDP : letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      ApproxDifferentiallyPrivate
        (RuleFamily.fixed (V := Fin n) F) ε δ) :
    letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    ((1 : ENNReal) / (2 * (n : ENNReal)) ≤
          DeterministicSensitivity.averageSensitivity F n hn ∧
        (1 : ENNReal) / (2 * (n : ENNReal)) ≤
          DeterministicSensitivity.worstCaseSensitivity F n hn) ∧
      ((LowerBounds.PrivacyRecurrence.exponentialSum n ε)⁻¹ ≤ δ ∧
        ∀ c : ℝ, 0 ≤ c → ε ≤ c / (n : ℝ) →
          Real.exp (-c) / (n : ℝ) ≤ δ) := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact ⟨UniversalSensitivity.universal_one_over_n_lower F hfinite n hn,
    universalApproximatePrivacyLowerBound n
      (RuleFamily.fixed (V := Fin n) F) hfinite ε δ hDP⟩

/-- The deterministic-lower-bound row of Table 1 bundles the three formal
claims used by that row. -/
theorem tableDeterministicLowerBounds
    (n : ℕ) (hn : 2 ≤ n) (F : RuleFamily Bool)
    (hdet : DeterministicSensitivity.IsDeterministic F)
    (hfinite : DeterministicSensitivity.HasFiniteDistortion F)
    (r : ℕ) (hr : 1 ≤ r) (Fmajority : RuleFamily Bool)
    (hdetMajority : DeterministicSensitivity.IsDeterministic Fmajority)
    (hfiniteMajority :
      DeterministicSensitivity.HasFiniteDistortion Fmajority)
    (hmajority : DeterministicSensitivity.SelectsStrictMajority Fmajority)
    (nDP : ℕ) [Nonempty (Fin nDP)]
    (winner : Profile (Fin nDP) Bool → Bool)
    (hfiniteWinner :
      ruleDistortion (TwoCandidate.deterministicRule winner) ≠ ⊤)
    (ε δ : ℝ)
    (hDP : ApproxDifferentiallyPrivate
      (TwoCandidate.deterministicRule winner) ε δ) :
    1 ≤ DeterministicSensitivity.worstCaseSensitivity F n hn ∧
      1 ≤ DeterministicSensitivity.averageSensitivity Fmajority
        (2 * r) (by omega) ∧
      1 ≤ δ := by
  exact ⟨deterministicWorstCaseSensitivityLowerBound n hn F hdet hfinite,
    deterministicStrictMajoritySensitivityLowerBound r hr Fmajority
      hdetMajority hfiniteMajority hmajority,
    deterministicPrivacyLowerBound nDP winner hfiniteWinner ε δ hDP⟩

/-- `prop:lp-computation`: certified solver semantics for every positive- and
zero-optimum program, the manuscript's exact finite counts, and arbitrary
precision range-reduced rational approximation from the actual LP-computed
energy table to the exact Gibbs distribution. -/
theorem finiteLPCharacterization
    {V : Type*} {C : Type*}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (K : ℕ) (hK : 0 < K) (L : KList K C) :
    profileDistortion σ (L.toLottery hK) =
        LP.finiteMetricProgramValue (σ := σ) (L.toLottery hK) ∧
      profileDistortion σ (L.toLottery hK) =
        1 + 2 * BiasedMetric.listLambda σ L hK ∧
      (∀ o : C, match LP.Optimization.solve
          (LP.MetricEncoding.positiveSystem σ o)
          (LP.MetricEncoding.listObjectiveCoeff (V := V) L) with
        | .infeasible =>
            ¬ ∃ d : LP.DistancePoint σ, LP.PositiveFeasible o d
        | .unbounded =>
            ∀ M : ℝ, ∃ d : LP.DistancePoint σ,
              LP.PositiveFeasible o d ∧
                M ≤ lotterySocialCost d.toConsistentPseudoMetric
                  (L.toLottery hK)
        | .optimal q =>
            (∃ d : LP.DistancePoint σ,
              LP.PositiveFeasible o d ∧
                lotterySocialCost d.toConsistentPseudoMetric
                  (L.toLottery hK) = q) ∧
            ∀ d : LP.DistancePoint σ, LP.PositiveFeasible o d →
              lotterySocialCost d.toConsistentPseudoMetric
                (L.toLottery hK) ≤ q) ∧
      (∀ o : C,
        (LP.MetricEncoding.zeroSystem σ o L).decideFeasible = true ↔
          ∃ d : LP.DistancePoint σ,
            LP.ZeroFeasible (L.toLottery hK) o d) ∧
      LP.listProgramCount (C := C) K =
        2 * Fintype.card C ^ (K + 1) ∧
      LP.MetricEncoding.variableCount V C =
        (Fintype.card V + Fintype.card C) ^ 2 ∧
      LP.triangleConstraintCount V C =
        (Fintype.card V + Fintype.card C) ^ 3 ∧
      (∀ o : C,
        Fintype.card (LP.MetricEncoding.positiveSystem σ o).Index =
            LP.MetricEncoding.metricConstraintCount V C + 2 +
              Fintype.card C ∧
          Fintype.card (LP.MetricEncoding.zeroSystem σ o L).Index =
            LP.MetricEncoding.metricConstraintCount V C + 3) ∧
      (∀ (η : ℚ)
          (E : KList K C → Computation.RationalExtendedEnergy)
          (hfinite : ∃ list energy, E list = some energy)
          (ε : ℝ), 0 < ε →
        ∃ precision : ℕ,
          (Computation.rationalGibbsLotteryGeneral η E precision hfinite).l1Distance
              (fun list ↦ Computation.rationalGibbsExactWeight η E list /
                ∑ other : KList K C,
                  Computation.rationalGibbsExactWeight η E other) < ε ∧
            ∀ list, E list = none →
              (Computation.rationalGibbsLotteryGeneral
                η E precision hfinite).mass list = 0) ∧
      (∀ (η : ℝ)
          (hfinite : ∃ list : KList K C,
            BiasedMetric.listLambda σ list hK ≠ ⊤)
          (ε : ℝ), 0 < ε →
        ∃ q : Computation.RationalLottery (KList K C),
          q.l1Distance (Gibbs.probability η
              (fun list ↦ BiasedMetric.listLambda σ list hK) hfinite) < ε ∧
            ∀ list, BiasedMetric.listLambda σ list hK = ⊤ →
              q.mass list = 0) ∧
      (∀ list : KList K C,
        LP.ComputedEnergy.toENNReal
            (LP.ComputedEnergy.listEnergy σ list) =
          BiasedMetric.listLambda σ list hK) ∧
      (∀ (η : ℚ)
          (hfinite : ∃ list : KList K C,
            BiasedMetric.listLambda σ list hK ≠ ⊤)
          (ε : ℝ), 0 < ε →
        let hcomputed :=
          LP.ComputedEnergy.exists_finite_listEnergyTable hK σ hfinite
        ∃ precision : ℕ,
          (Computation.rationalGibbsLotteryGeneral η
              (LP.ComputedEnergy.listEnergy σ) precision hcomputed).l1Distance
              (Gibbs.probability (η : ℝ)
                (fun list ↦ BiasedMetric.listLambda σ list hK) hfinite) < ε ∧
            ∀ list, BiasedMetric.listLambda σ list hK = ⊤ →
              (Computation.rationalGibbsLotteryGeneral η
                (LP.ComputedEnergy.listEnergy σ) precision hcomputed).mass
                  list = 0) ∧
      (∀ (η : ℝ)
          (hfinite : ∃ list : KList K C,
            BiasedMetric.listLambda σ list hK ≠ ⊤)
          (ε : ℝ), 0 < ε →
        let hcomputed :=
          LP.ComputedEnergy.exists_finite_listEnergyTable hK σ hfinite
        ∃ (q : ℚ) (precision : ℕ),
          (Computation.rationalGibbsLotteryGeneral q
              (LP.ComputedEnergy.listEnergy σ) precision hcomputed).l1Distance
              (Gibbs.probability η
                (fun list ↦ BiasedMetric.listLambda σ list hK) hfinite) < ε ∧
            ∀ list, BiasedMetric.listLambda σ list hK = ⊤ →
              (Computation.rationalGibbsLotteryGeneral q
                (LP.ComputedEnergy.listEnergy σ) precision hcomputed).mass
                  list = 0) := by
  obtain ⟨hsemantic, hpositive, hzero, hprograms, hvariables,
      htriangles, hrows⟩ :=
    LP.PropC1.finiteLPComputationCertified hK σ L
  refine ⟨hsemantic, ?_, hpositive, hzero, hprograms, hvariables,
    htriangles, hrows, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [BiasedMetric.listLambda] using
      (BiasedMetric.characterizationAt σ (L.toLottery hK))
  · intro η E hfinite ε hε
    exact Computation.exists_rationalGibbsLotteryGeneral_precision
      η E hfinite ε hε
  · intro η hfinite ε hε
    exact Computation.exists_rational_gibbs_approximation
      η (fun list ↦ BiasedMetric.listLambda σ list hK) hfinite ε hε
  · exact fun list ↦ LP.ComputedEnergy.toENNReal_listEnergy hK σ list
  · intro η hfinite ε hε
    exact LP.ComputedEnergy.exists_rationalGibbsLottery_listEnergy_precision
      hK σ η hfinite ε hε
  · intro η hfinite ε hε
    exact
      LP.ComputedEnergy.exists_rationalGibbsLottery_listEnergy_realTemperature_precision
        hK σ η hfinite ε hε

end

end MetricVoting.AAAI



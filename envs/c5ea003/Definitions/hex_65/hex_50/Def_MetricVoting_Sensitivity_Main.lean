-- Prove2me | Definitions.hex_65.hex_50.Def_MetricVoting_Sensitivity_Main
-- name    : MetricVoting_Sensitivity_Main
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:31:07.823945+00:00
-- url     : https://prove2.me/theorems/65505424-8773-5cae-85d0-977a3835de67
-- title:
--   Worst-case sensitivity of the biased-metric Gibbs rule
-- statement:
--   This module formalizes the complete small-scale / large-scale deletion
--   argument in `thm:gibbs-over-lists`.  The cited characterization and bounded
--   list theorem remain explicit theorem arguments in the first verification
--   stage.

import Definitions.hex_a3.hex_94.Def_MetricVoting_Gibbs_Family
import Definitions.hex_fb.hex_3c.Def_MetricVoting_BiasedMetric_LocalStability
import Definitions.hex_28.hex_f1.Def_MetricVoting_Sensitivity_Boundary
import Definitions.hex_cb.hex_7b.Def_MetricVoting_Sensitivity_Definitions
import Definitions.hex_3f.hex_b7.Def_MetricVoting_Sensitivity_Transport

/-!
# Worst-case sensitivity of the biased-metric Gibbs rule

This module formalizes the complete small-scale / large-scale deletion
argument in `thm:gibbs-over-lists`.  The cited characterization and bounded
list theorem remain explicit theorem arguments in the first verification
stage.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped BigOperators ENNReal Classical

noncomputable section

universe u v

/-- The rate appearing in the temperature and sensitivity bounds. -/
def listSensitivityRate (K m : ℕ) (uParam : ℝ) : ℝ :=
  K * Real.log m + uParam + 1

/-- Constant obtained from the weighted Gibbs estimate in the small-scale
case. -/
def smallSensitivityConstant (K : ℕ) (γ : ℝ) : ℝ :=
  (32 / γ) * weightedStabilityConstant K (1 - γ)

/-- Constant absorbing the crude distortion bound when the Gibbs scale is
larger than the stability threshold. -/
def largeSensitivityConstant (K : ℕ) (γ : ℝ) : ℝ :=
  24 * ((3 - 7 * γ / 4) + 1) /
    (γ * weightedStabilityThreshold K (1 - γ))

/-- Explicit admissible `C_{K,γ}` in `thm:gibbs-over-lists`. -/
def sensitivityConstant (K : ℕ) (γ : ℝ) : ℝ :=
  max (smallSensitivityConstant K γ) (largeSensitivityConstant K γ)

theorem listSensitivityRate_pos
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (uParam : ℝ) (hu : 1 ≤ uParam) :
    0 < listSensitivityRate K (Fintype.card C) uParam := by
  have hlog : 0 ≤ Real.log (Fintype.card C) := Real.log_natCast_nonneg _
  unfold listSensitivityRate
  positivity

theorem one_le_listInverseTemperature
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (γ uParam : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hu : 1 ≤ uParam) :
    1 ≤ listInverseTemperature K (Fintype.card C) γ uParam := by
  have hfactor : 8 ≤ 8 / γ := by
    rw [le_div_iff₀ hγ.1]
    nlinarith [hγ.2]
  have hlog : 0 ≤ Real.log (Fintype.card C) := Real.log_natCast_nonneg _
  have hrate : 2 ≤ listSensitivityRate K (Fintype.card C) uParam := by
    have hterm : 0 ≤ (K : ℝ) * Real.log (Fintype.card C) := by positivity
    unfold listSensitivityRate
    linarith
  have hmul := mul_le_mul hfactor hrate (by positivity) (by positivity)
  simpa [listInverseTemperature, listSensitivityRate] using
    (show (1 : ℝ) ≤ 8 * 2 by norm_num).trans hmul

theorem log_card_kList_le_listInverseTemperature
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (γ uParam : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hu : 1 ≤ uParam) :
    Real.log (Fintype.card (KList K C)) ≤
      listInverseTemperature K (Fintype.card C) γ uParam := by
  have hη := one_le_listInverseTemperature (C := C) K γ uParam hγ hu
  have hpenalty :=
    log_card_div_listInverseTemperature_le (K := K) (C := C)
      γ uParam hγ.1 hu
  have hηpos : 0 < listInverseTemperature K (Fintype.card C) γ uParam :=
    zero_lt_one.trans_le hη
  have hγ8 : γ / 8 ≤ 1 := by nlinarith [hγ.2]
  rw [div_le_iff₀ hηpos] at hpenalty
  exact hpenalty.trans (mul_le_of_le_one_left hηpos.le hγ8)

theorem deletionScale_mem_Ioc
    {V : Type u} [Fintype V] [Nonempty V]
    (hV : 2 ≤ Fintype.card V) :
    1 / (Fintype.card V : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
  have hcard : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
  constructor
  · positivity
  · exact ((div_lt_one (by positivity)).mpr hcard).le

theorem listEnergy_delete_localDrift
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (K : ℕ) (hK : 1 ≤ K)
    (voter : V) [Fintype {w : V // w ≠ voter}]
    (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {w : V // w ≠ voter} :=
      SensitivityBoundary.remainingVotersNonempty voter hV
    LocalEnergyDrift K (1 / (Fintype.card V : ℝ))
      (listEnergy σ K (Nat.zero_lt_of_lt hK))
      (listEnergy (σ.delete voter) K (Nat.zero_lt_of_lt hK)) := by
  letI : Nonempty {w : V // w ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter hV
  intro L hfinite hsmall
  have h := BiasedMetric.localProfileRatioChange_delete
    σ L hK voter hV hfinite hsmall
  simpa [listEnergy, driftPolynomial, BiasedMetric.ratioChangeCoefficient,
    div_eq_mul_inv] using h

theorem listEnergy_delete_localDrift_symmetric
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (σ : Profile V C) (K : ℕ) (hK : 1 ≤ K)
    (voter : V) [Fintype {w : V // w ≠ voter}]
    (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {w : V // w ≠ voter} :=
      SensitivityBoundary.remainingVotersNonempty voter hV
    LocalEnergyDrift K (1 / (Fintype.card V : ℝ))
      (listEnergy (σ.delete voter) K (Nat.zero_lt_of_lt hK))
      (listEnergy σ K (Nat.zero_lt_of_lt hK)) := by
  letI : Nonempty {w : V // w ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter hV
  intro L hfinite hsmall
  have h := BiasedMetric.localProfileRatioChange_delete_symmetric
    σ L hK voter hV hfinite hsmall
  simpa [listEnergy, driftPolynomial, BiasedMetric.ratioChangeCoefficient,
    div_eq_mul_inv, abs_sub_comm] using h

/-- A list on the original profile can be routed to an original optimum at
cost at most `4 (1+E) OPT`. -/
theorem originalListExpectedDistance_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    {σ : Profile V C} (d : ConsistentPseudoMetric σ)
    (K : ℕ) (hK : 0 < K) (hchar : BiasedMetric.CharacterizationAt σ)
    (o : C) (ho : candidateSocialCost d o = optimalSocialCost d)
    (L : KList K C) (hfinite : listEnergy σ K hK L ≠ ⊤) :
    Transport.candidateExpectedDistance d (L.toLottery hK) o ≤
      (4 * optimalSocialCost d) * (1 + finiteEnergy (listEnergy σ K hK) L) := by
  have hlist := BiasedMetric.listSocialCost_le_of_characterization
    hchar L hK hfinite d
  have hlist' : lotterySocialCost d (L.toLottery hK) ≤
      (1 + 2 * finiteEnergy (listEnergy σ K hK) L) *
        optimalSocialCost d := by
    simpa [listEnergy, finiteEnergy] using hlist
  have htransport := Transport.candidateExpectedDistance_le d (L.toLottery hK) o
  have hopt := optimalSocialCost_nonneg d
  have hE : 0 ≤ finiteEnergy (listEnergy σ K hK) L := ENNReal.toReal_nonneg
  calc
    Transport.candidateExpectedDistance d (L.toLottery hK) o ≤
        lotterySocialCost d (L.toLottery hK) + candidateSocialCost d o := htransport
    _ ≤ ((1 + 2 * finiteEnergy (listEnergy σ K hK) L) *
          optimalSocialCost d) + optimalSocialCost d := by
      rw [ho]
      exact add_le_add hlist' le_rfl
    _ ≤ (4 * optimalSocialCost d) *
        (1 + finiteEnergy (listEnergy σ K hK) L) := by
      nlinarith

/-- The corresponding deleted-profile routing bound, expressed in units of
the original optimum. -/
theorem deletedListExpectedDistance_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    {σ : Profile V C} (d : ConsistentPseudoMetric σ)
    (K : ℕ) (hK : 0 < K)
    (voter : V) [Fintype {w : V // w ≠ voter}]
    [Nonempty {w : V // w ≠ voter}]
    (hV : 2 ≤ Fintype.card V)
    (hchar : BiasedMetric.CharacterizationAt (σ.delete voter))
    (o : C) (ho : candidateSocialCost d o = optimalSocialCost d)
    (L : KList K C)
    (hfinite : listEnergy (σ.delete voter) K hK L ≠ ⊤) :
    Transport.candidateExpectedDistance d (L.toLottery hK) o ≤
      (4 * optimalSocialCost d) *
        (1 + finiteEnergy (listEnergy (σ.delete voter) K hK) L) := by
  have hlist := BiasedMetric.listSocialCost_le_of_characterization
    hchar L hK hfinite (d.deleteVoter voter)
  have hlist' :
      lotterySocialCost (d.deleteVoter voter) (L.toLottery hK) ≤
        (1 + 2 * finiteEnergy (listEnergy (σ.delete voter) K hK) L) *
          optimalSocialCost (d.deleteVoter voter) := by
    simpa [listEnergy, finiteEnergy] using hlist
  have htransport := Transport.candidateExpectedDistance_le
    (d.deleteVoter voter) (L.toLottery hK) o
  have hcosto := SensitivityBoundary.candidateSocialCost_deleteVoter_le
    d voter o hV
  have hoptdelete := SensitivityBoundary.deletion_opt_comparison_with_instance
    d voter o ho hV
  have hfactor :
      (Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ) ≤ 2 := by
    have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
    have hden : (0 : ℝ) < (Fintype.card V - 1 : ℕ) := by
      exact_mod_cast Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hV)
    rw [div_le_iff₀ hden]
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
    norm_num
    nlinarith
  have hcosto' : candidateSocialCost (d.deleteVoter voter) o ≤
      ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
        optimalSocialCost d := by
    simpa [ho] using hcosto
  have hopt := optimalSocialCost_nonneg d
  have hE : 0 ≤ finiteEnergy (listEnergy (σ.delete voter) K hK) L :=
    ENNReal.toReal_nonneg
  change Transport.candidateExpectedDistance (d.deleteVoter voter)
      (L.toLottery hK) o ≤ _
  calc
    Transport.candidateExpectedDistance (d.deleteVoter voter)
        (L.toLottery hK) o ≤
      lotterySocialCost (d.deleteVoter voter) (L.toLottery hK) +
        candidateSocialCost (d.deleteVoter voter) o := htransport
    _ ≤ (1 + 2 * finiteEnergy (listEnergy (σ.delete voter) K hK) L) *
          optimalSocialCost (d.deleteVoter voter) +
        candidateSocialCost (d.deleteVoter voter) o :=
      add_le_add hlist' le_rfl
    _ ≤ (1 + 2 * finiteEnergy (listEnergy (σ.delete voter) K hK) L) *
          (((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
            optimalSocialCost d) +
        ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
          optimalSocialCost d := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hoptdelete (by positivity)) hcosto'
    _ ≤ (4 * optimalSocialCost d) *
        (1 + finiteEnergy (listEnergy (σ.delete voter) K hK) L) := by
      calc
        (1 + 2 * finiteEnergy (listEnergy (σ.delete voter) K hK) L) *
              (((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
                optimalSocialCost d) +
            ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
              optimalSocialCost d =
            ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
              ((2 + 2 * finiteEnergy (listEnergy (σ.delete voter) K hK) L) *
                optimalSocialCost d) := by ring
        _ ≤ 2 *
              ((2 + 2 * finiteEnergy (listEnergy (σ.delete voter) K hK) L) *
                optimalSocialCost d) := by
          exact mul_le_mul_of_nonneg_right hfactor (by positivity)
        _ = (4 * optimalSocialCost d) *
            (1 + finiteEnergy (listEnergy (σ.delete voter) K hK) L) := by ring

/-- P055: the exact normalized small-scale chain.  The two hypotheses are the
candidate transport estimate and the weighted Gibbs-stability estimate,
respectively. -/
theorem smallScale_normalized_transport_chain
    (K : ℕ) (γ rate n movement optimum discrepancy : ℝ)
    (hγ : 0 < γ) (hn : 0 < n) (hopt : 0 < optimum)
    (htransport : movement ≤ 4 * optimum * discrepancy)
    (hweighted : discrepancy ≤
      weightedStabilityConstant K (1 - γ) *
        (8 / γ * rate) * (1 / n)) :
    movement / optimum ≤ 4 * discrepancy ∧
      4 * discrepancy ≤ smallSensitivityConstant K γ * rate / n := by
  constructor
  · rw [div_le_iff₀ hopt]
    nlinarith
  · calc
      4 * discrepancy ≤
          4 * (weightedStabilityConstant K (1 - γ) *
            (8 / γ * rate) * (1 / n)) :=
        mul_le_mul_of_nonneg_left hweighted (by norm_num)
      _ = smallSensitivityConstant K γ * rate / n := by
        simp [smallSensitivityConstant]
        field_simp
        ring

/-- P056: normalization of the two routes through the original optimum,
including the deletion factor `n/(n-1) ≤ 2`. -/
theorem crudeRouting_normalized_bounds
    (original deleted optimum ρ factor : ℝ)
    (hopt : 0 < optimum) (hρ : 0 ≤ ρ + 1)
    (hfactor : factor ≤ 2)
    (horiginal : original ≤ (ρ + 1) * optimum)
    (hdeleted : deleted ≤ factor * ((ρ + 1) * optimum)) :
    original / optimum ≤ ρ + 1 ∧
      deleted / optimum ≤ factor * (ρ + 1) ∧
      factor * (ρ + 1) ≤ 2 * (ρ + 1) := by
  constructor
  · exact (div_le_iff₀ hopt).2 (by simpa [mul_comm] using horiginal)
  constructor
  · apply (div_le_iff₀ hopt).2
    nlinarith
  · exact mul_le_mul_of_nonneg_right hfactor hρ

/-- P057: failure of the weighted-stability smallness condition gives the
stated lower bound on the manuscript rate divided by the electorate size. -/
theorem listSensitivityRate_div_card_gt_of_largeScale
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (K : ℕ) (γ uParam : ℝ) (hγ : 0 < γ)
    (hlarge : weightedStabilityThreshold K (1 - γ) <
      listInverseTemperature K (Fintype.card C) γ uParam *
        (1 / (Fintype.card V : ℝ))) :
    γ * weightedStabilityThreshold K (1 - γ) / 8 <
      listSensitivityRate K (Fintype.card C) uParam /
        (Fintype.card V : ℝ) := by
  have hfactor8 : 0 < 8 / γ := by positivity
  rw [show γ * weightedStabilityThreshold K (1 - γ) / 8 =
      weightedStabilityThreshold K (1 - γ) / (8 / γ) by field_simp]
  rw [div_lt_iff₀ hfactor8]
  rw [listInverseTemperature] at hlarge
  simpa [listSensitivityRate, div_eq_mul_inv, mul_assoc, mul_left_comm,
    mul_comm] using hlarge

/-- P058: the definition of the large-scale constant absorbs the crude
`3 (ρ+1)` transport bound. -/
theorem three_rho_le_largeSensitivity_rate
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (K : ℕ) (γ uParam : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hthreshold : 0 < weightedStabilityThreshold K (1 - γ))
    (hrate : γ * weightedStabilityThreshold K (1 - γ) / 8 <
      listSensitivityRate K (Fintype.card C) uParam /
        (Fintype.card V : ℝ)) :
    3 * ((3 - 7 * γ / 4) + 1) ≤
      largeSensitivityConstant K γ *
        listSensitivityRate K (Fintype.card C) uParam /
          (Fintype.card V : ℝ) := by
  have hden : 0 < γ * weightedStabilityThreshold K (1 - γ) :=
    mul_pos hγ.1 hthreshold
  have hρ : 0 ≤ (3 - 7 * γ / 4) + 1 := by nlinarith [hγ.2]
  calc
    3 * ((3 - 7 * γ / 4) + 1) =
        (24 * ((3 - 7 * γ / 4) + 1) /
          (γ * weightedStabilityThreshold K (1 - γ))) *
            (γ * weightedStabilityThreshold K (1 - γ) / 8) := by
      field_simp [ne_of_gt hγ.1, ne_of_gt hthreshold]
      ring
    _ ≤ (24 * ((3 - 7 * γ / 4) + 1) /
          (γ * weightedStabilityThreshold K (1 - γ))) *
            (listSensitivityRate K (Fintype.card C) uParam /
              (Fintype.card V : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hrate.le (by positivity)
    _ = largeSensitivityConstant K γ *
          listSensitivityRate K (Fintype.card C) uParam /
            (Fintype.card V : ℝ) := by
      simp [largeSensitivityConstant]
      ring

/-- Pointwise one-voter deletion bound, including both the weighted-stability
regime and the crude bounded-distortion regime. -/
theorem candidateEMD_biasedMetricGibbsOutcome_delete_le
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 1 ≤ K) (γ uParam : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hgood : UniformGoodListHypothesis.{u, v} C K
      (Nat.zero_lt_of_lt hK) γ)
    (hchar : UniformCharacterizationHypothesis.{u, v} C)
    (σ : Profile V C) (d : ConsistentPseudoMetric σ)
    (voter : V) [Fintype {w : V // w ≠ voter}]
    (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {w : V // w ≠ voter} :=
      SensitivityBoundary.remainingVotersNonempty voter hV
    Transport.candidateEMD d
        (biasedMetricGibbsOutcome σ K (Nat.zero_lt_of_lt hK)
          γ uParam (hgood σ))
        (biasedMetricGibbsOutcome (σ.delete voter) K (Nat.zero_lt_of_lt hK)
          γ uParam (hgood (σ.delete voter))) ≤
      sensitivityConstant K γ *
        listSensitivityRate K (Fintype.card C) uParam /
          (Fintype.card V : ℝ) * optimalSocialCost d := by
  letI : Nonempty {w : V // w ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter hV
  let hK0 : 0 < K := Nat.zero_lt_of_lt hK
  let E : KList K C → ENNReal := listEnergy σ K hK0
  let E' : KList K C → ENNReal := listEnergy (σ.delete voter) K hK0
  let good := hgood σ
  let good' := hgood (σ.delete voter)
  let hfinite : ∃ L, E L ≠ ⊤ :=
    exists_finite_listEnergy_of_good σ K hK0 γ good
  let hfinite' : ∃ L, E' L ≠ ⊤ :=
    exists_finite_listEnergy_of_good (σ.delete voter) K hK0 γ good'
  let η := listInverseTemperature K (Fintype.card C) γ uParam
  let Δ := 1 / (Fintype.card V : ℝ)
  let B := 1 - γ
  let rate := listSensitivityRate K (Fintype.card C) uParam
  let ρ := 3 - 7 * γ / 4
  obtain ⟨o, ho⟩ := exists_optimalCandidate d
  have hB0 : 0 ≤ B := by dsimp [B]; linarith [hγ.2]
  have hη : 1 ≤ η := by
    dsimp [η]
    exact one_le_listInverseTemperature K γ uParam hγ hu
  have hΔ : Δ ∈ Set.Ioc (0 : ℝ) 1 := by
    dsimp [Δ]
    exact deletionScale_mem_Ioc hV
  have hcard : Real.log (Fintype.card (KList K C)) ≤ η := by
    dsimp [η]
    exact log_card_kList_le_listInverseTemperature K γ uParam hγ hu
  have hB : ∃ L, E L ≠ ⊤ ∧ (E L).toReal ≤ B := by
    simpa [E, B, listEnergy] using good
  have hB' : ∃ L, E' L ≠ ⊤ ∧ (E' L).toReal ≤ B := by
    simpa [E', B, listEnergy] using good'
  have hlocal : LocalEnergyDrift K Δ E E' := by
    simpa [E, E', Δ, hK0] using
      listEnergy_delete_localDrift σ K hK voter hV
  have hlocal' : LocalEnergyDrift K Δ E' E := by
    simpa [E, E', Δ, hK0] using
      listEnergy_delete_localDrift_symmetric σ K hK voter hV
  have hopt : 0 ≤ optimalSocialCost d := optimalSocialCost_nonneg d
  by_cases hscale : η * Δ ≤ weightedStabilityThreshold K B
  · have hweighted := energyDependentWeightedGibbsStability
      K B η Δ E E' hK hB0 hη hΔ hfinite hfinite' hB hB'
        hcard hscale hlocal hlocal'
    have htransport := candidateEMD_inducedLottery_le_weightedDiscrepancy
      d η (4 * optimalSocialCost d) (4 * optimalSocialCost d)
        E E' hfinite hfinite' (fun L ↦ L.toLottery hK0) o
        (by positivity) (by positivity)
        (fun L hL ↦ by
          simpa [E, hK0] using
            originalListExpectedDistance_le d K hK0 (hchar σ) o ho L hL)
        (fun L hL ↦ by
          simpa [E', hK0] using
            deletedListExpectedDistance_le d K hK0 voter hV
              (hchar (σ.delete voter)) o ho L hL)
    change Transport.candidateEMD d
        (listCandidateLottery η E hfinite hK0)
        (listCandidateLottery η E' hfinite' hK0) ≤ _
    calc
      Transport.candidateEMD d
          (listCandidateLottery η E hfinite hK0)
          (listCandidateLottery η E' hfinite' hK0) ≤
        (4 * optimalSocialCost d) *
          (weightedPositiveDiscrepancy η E E' hfinite hfinite' +
            weightedPositiveDiscrepancy η E' E hfinite' hfinite) := by
        calc
          _ ≤ (4 * optimalSocialCost d) *
                weightedPositiveDiscrepancy η E E' hfinite hfinite' +
              (4 * optimalSocialCost d) *
                weightedPositiveDiscrepancy η E' E hfinite' hfinite := htransport
          _ = _ := by ring
      _ ≤ (4 * optimalSocialCost d) *
          (weightedStabilityConstant K B * η * Δ) :=
        mul_le_mul_of_nonneg_left hweighted (by positivity)
      _ = smallSensitivityConstant K γ * rate /
          (Fintype.card V : ℝ) * optimalSocialCost d := by
        simp [smallSensitivityConstant, η, Δ, B, rate,
          listInverseTemperature, listSensitivityRate]
        ring
      _ ≤ sensitivityConstant K γ * rate /
          (Fintype.card V : ℝ) * optimalSocialCost d := by
        have hrate0 : 0 ≤ rate := (listSensitivityRate_pos K uParam hu).le
        have hcardpos : (0 : ℝ) < Fintype.card V := by positivity
        have hcoeff : smallSensitivityConstant K γ * rate /
              (Fintype.card V : ℝ) ≤
            sensitivityConstant K γ * rate / (Fintype.card V : ℝ) := by
          rw [div_le_div_iff_of_pos_right hcardpos]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hrate0
        exact mul_le_mul_of_nonneg_right hcoeff hopt
  · have hthreshold : 0 < weightedStabilityThreshold K B :=
      weightedStabilityThreshold_pos K B hK hB0
    have hγpos : 0 < γ := hγ.1
    have hρ0 : 0 ≤ ρ := by dsimp [ρ]; nlinarith [hγ.2]
    have hqcost := lotterySocialCost_biasedMetricGibbsOutcome_le
      σ d K hK0 γ uParam hγ hu (hchar σ) good
    have hqcost' := lotterySocialCost_biasedMetricGibbsOutcome_le
      (σ.delete voter) (d.deleteVoter voter) K hK0 γ uParam hγ hu
        (hchar (σ.delete voter)) good'
    have hcosto := SensitivityBoundary.candidateSocialCost_deleteVoter_le
      d voter o hV
    have hoptdelete := SensitivityBoundary.deletion_opt_comparison_with_instance
      d voter o ho hV
    let factor := (Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)
    have hfactor : factor ≤ 2 := by
      dsimp [factor]
      have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
      have hden : (0 : ℝ) < (Fintype.card V - 1 : ℕ) := by
        exact_mod_cast Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hV)
      rw [div_le_iff₀ hden]
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
      norm_num
      nlinarith
    have hcosto' : candidateSocialCost (d.deleteVoter voter) o ≤
        factor * optimalSocialCost d := by
      simpa [factor, ho] using hcosto
    have hoptdelete' : optimalSocialCost (d.deleteVoter voter) ≤
        factor * optimalSocialCost d := by
      simpa [factor] using hoptdelete
    have horiginal :
        Transport.candidateExpectedDistance d
          (biasedMetricGibbsOutcome σ K hK0 γ uParam good) o ≤
            (ρ + 1) * optimalSocialCost d := by
      calc
        _ ≤ lotterySocialCost d
              (biasedMetricGibbsOutcome σ K hK0 γ uParam good) +
            candidateSocialCost d o :=
          Transport.candidateExpectedDistance_le d _ o
        _ ≤ ρ * optimalSocialCost d + optimalSocialCost d := by
          rw [ho]
          exact add_le_add hqcost le_rfl
        _ = (ρ + 1) * optimalSocialCost d := by ring
    have hdeleted :
        Transport.candidateExpectedDistance d
          (biasedMetricGibbsOutcome (σ.delete voter) K hK0 γ uParam good') o ≤
            2 * (ρ + 1) * optimalSocialCost d := by
      change Transport.candidateExpectedDistance (d.deleteVoter voter)
          (biasedMetricGibbsOutcome (σ.delete voter) K hK0 γ uParam good') o ≤ _
      calc
        _ ≤ lotterySocialCost (d.deleteVoter voter)
              (biasedMetricGibbsOutcome (σ.delete voter) K hK0 γ uParam good') +
            candidateSocialCost (d.deleteVoter voter) o :=
          Transport.candidateExpectedDistance_le (d.deleteVoter voter) _ o
        _ ≤ ρ * optimalSocialCost (d.deleteVoter voter) +
            candidateSocialCost (d.deleteVoter voter) o :=
          add_le_add hqcost' le_rfl
        _ ≤ ρ * (factor * optimalSocialCost d) +
            factor * optimalSocialCost d := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hoptdelete' hρ0) hcosto'
        _ = factor * ((ρ + 1) * optimalSocialCost d) := by ring
        _ ≤ 2 * ((ρ + 1) * optimalSocialCost d) := by
          exact mul_le_mul_of_nonneg_right hfactor (by positivity)
        _ = 2 * (ρ + 1) * optimalSocialCost d := by ring
    have hcrude :
        Transport.candidateEMD d
          (biasedMetricGibbsOutcome σ K hK0 γ uParam good)
          (biasedMetricGibbsOutcome (σ.delete voter) K hK0 γ uParam good') ≤
            3 * (ρ + 1) * optimalSocialCost d := by
      letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
      calc
        _ ≤ Transport.candidateExpectedDistance d
              (biasedMetricGibbsOutcome σ K hK0 γ uParam good) o +
            Transport.candidateExpectedDistance d
              (biasedMetricGibbsOutcome (σ.delete voter) K hK0 γ uParam good') o :=
          Transport.emd_le_through_point _ _ o
        _ ≤ (ρ + 1) * optimalSocialCost d +
            2 * (ρ + 1) * optimalSocialCost d := add_le_add horiginal hdeleted
        _ = 3 * (ρ + 1) * optimalSocialCost d := by ring
    have hscale' : weightedStabilityThreshold K B < η * Δ :=
      lt_of_not_ge hscale
    have hrateLower : γ * weightedStabilityThreshold K B / 8 <
        rate / (Fintype.card V : ℝ) := by
      have h := listSensitivityRate_div_card_gt_of_largeScale
        (V := V) (C := C) K γ uParam hγ.1 (by
          simpa [B, η, Δ] using hscale')
      simpa [B, rate] using h
    have hlargeCoefficient :
        3 * (ρ + 1) ≤ largeSensitivityConstant K γ *
          rate / (Fintype.card V : ℝ) := by
      have h := three_rho_le_largeSensitivity_rate
        (V := V) (C := C) K γ uParam hγ
        (by simpa [B] using hthreshold) (by simpa [B, rate] using hrateLower)
      simpa [ρ, rate] using h
    calc
      Transport.candidateEMD d
          (biasedMetricGibbsOutcome σ K hK0 γ uParam good)
          (biasedMetricGibbsOutcome (σ.delete voter) K hK0 γ uParam good') ≤
        3 * (ρ + 1) * optimalSocialCost d := hcrude
      _ ≤ (largeSensitivityConstant K γ * rate /
          (Fintype.card V : ℝ)) * optimalSocialCost d :=
        mul_le_mul_of_nonneg_right hlargeCoefficient hopt
      _ ≤ (sensitivityConstant K γ * rate /
          (Fintype.card V : ℝ)) * optimalSocialCost d := by
        have hrate0 : 0 ≤ rate := (listSensitivityRate_pos K uParam hu).le
        have hcardpos : (0 : ℝ) < Fintype.card V := by positivity
        have hc : largeSensitivityConstant K γ ≤ sensitivityConstant K γ :=
          le_max_right _ _
        have hcoeff : largeSensitivityConstant K γ * rate /
              (Fintype.card V : ℝ) ≤
            sensitivityConstant K γ * rate / (Fintype.card V : ℝ) :=
          (div_le_div_iff_of_pos_right hcardpos).2
            (mul_le_mul_of_nonneg_right hc hrate0)
        exact mul_le_mul_of_nonneg_right hcoeff hopt

/-- Size-fixed worst-case sensitivity conclusion of
`thm:gibbs-over-lists`. -/
theorem worstCaseSensitivity_biasedMetricGibbsFamily_le
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 1 ≤ K) (γ uParam : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hgood : UniformGoodListHypothesis.{0, v} C K
      (Nat.zero_lt_of_lt hK) γ)
    (hchar : UniformCharacterizationHypothesis.{0, v} C)
    (n : ℕ) (hn : 2 ≤ n) :
    Sensitivity.worstCaseSensitivity
        (biasedMetricGibbsFamily C K (Nat.zero_lt_of_lt hK)
          γ uParam hgood) n hn ≤
      ENNReal.ofReal
        (sensitivityConstant K γ *
          listSensitivityRate K (Fintype.card C) uParam / n) := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Sensitivity.worstCaseSensitivity]
  refine iSup_le fun σ ↦ ?_
  refine iSup_le fun d ↦ ?_
  refine iSup_le fun voter ↦ ?_
  letI : Fintype {w : Fin n // w ≠ voter} :=
    Sensitivity.finRemainingFintype voter
  letI : Nonempty {w : Fin n // w ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter (by simpa using hn)
  have hpoint := candidateEMD_biasedMetricGibbsOutcome_delete_le
    K hK γ uParam hγ hu hgood hchar σ d.1 voter (by simpa using hn)
  rw [Sensitivity.finNormalizedDeletionDistance,
    Sensitivity.normalizedDeletionDistance,
    extendedRatio_of_pos_denominator d.2]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ d.2).2
  simpa [biasedMetricGibbsFamily, biasedMetricGibbsOutcome,
    listSensitivityRate] using hpoint

/-- Average sensitivity inherits the same bound. -/
theorem averageSensitivity_biasedMetricGibbsFamily_le
    {C : Type v} [Fintype C] [Nonempty C]
    (K : ℕ) (hK : 1 ≤ K) (γ uParam : ℝ)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hu : 1 ≤ uParam)
    (hgood : UniformGoodListHypothesis.{0, v} C K
      (Nat.zero_lt_of_lt hK) γ)
    (hchar : UniformCharacterizationHypothesis.{0, v} C)
    (n : ℕ) (hn : 2 ≤ n) :
    Sensitivity.averageSensitivity
        (biasedMetricGibbsFamily C K (Nat.zero_lt_of_lt hK)
          γ uParam hgood) n hn ≤
      ENNReal.ofReal
        (sensitivityConstant K γ *
          listSensitivityRate K (Fintype.card C) uParam / n) := by
  exact (Sensitivity.averageSensitivity_le_worstCaseSensitivity
    (biasedMetricGibbsFamily C K (Nat.zero_lt_of_lt hK)
      γ uParam hgood) n hn).trans
    (worstCaseSensitivity_biasedMetricGibbsFamily_le
      K hK γ uParam hγ hu hgood hchar n hn)

end

end MetricVoting.Gibbs



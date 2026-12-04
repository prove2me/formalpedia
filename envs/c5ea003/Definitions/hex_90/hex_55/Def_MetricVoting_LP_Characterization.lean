-- Prove2me | Definitions.hex_90.hex_55.Def_MetricVoting_LP_Characterization
-- name    : MetricVoting_LP_Characterization
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:51:02.149512+00:00
-- url     : https://prove2.me/theorems/90554cf8-81a1-5b95-8384-cf2e0854c4da
-- title:
--   Semantic correctness of the finite metric programs
-- statement:
--   This module formalizes the positive-optimum programs `LP_o` and the
--   zero-optimum feasibility programs `ZLP_o` from `prop:lp-computation` and
--   proves that their finite family has value exactly `profileDistortion`.

import Definitions.hex_2d.hex_bb.Def_MetricVoting_FiniteProbability
import Definitions.hex_8b.hex_1a.Def_MetricVoting_LP_Distance

/-!
# Semantic correctness of the finite metric programs

This module formalizes the positive-optimum programs `LP_o` and the
zero-optimum feasibility programs `ZLP_o` from `prop:lp-computation` and
proves that their finite family has value exactly `profileDistortion`.
-/

set_option autoImplicit false

namespace MetricVoting.LP

open scoped BigOperators ENNReal

noncomputable section

universe u v

variable {V : Type u} {C : Type v} {σ : Profile V C}
variable [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]

/-- Feasibility constraints of the normalized positive-optimum program
`LP_o`. -/
def PositiveFeasible (o : C) (x : DistancePoint σ) : Prop :=
  candidateSocialCost x.toConsistentPseudoMetric o = 1 ∧
    ∀ c : C, 1 ≤ candidateSocialCost x.toConsistentPseudoMetric c

/-- Objective value of `LP_o`, represented in `ENNReal` so an unbounded
program has supremum `⊤`. -/
def positiveProgramValue (p : Lottery C) (o : C) : ENNReal :=
  ⨆ x : {x : DistancePoint σ // PositiveFeasible o x},
    ENNReal.ofReal (lotterySocialCost x.1.toConsistentPseudoMetric p)

/-- Feasibility constraints of the zero-optimum program `ZLP_o`. -/
def ZeroFeasible (p : Lottery C) (o : C) (x : DistancePoint σ) : Prop :=
  candidateSocialCost x.toConsistentPseudoMetric o = 0 ∧
    1 ≤ lotterySocialCost x.toConsistentPseudoMetric p

/-- A zero-optimum positive-cost obstruction exists. -/
def HasZeroObstruction (p : Lottery C) : Prop :=
  ∃ o : C, ∃ x : DistancePoint σ, ZeroFeasible p o x

/-- Value returned by the finite family of positive and zero-optimum
programs. -/
def finiteMetricProgramValue (p : Lottery C) : ENNReal :=
  by
    classical
    exact if HasZeroObstruction (σ := σ) p then ⊤
      else ⨆ o : C, positiveProgramValue (σ := σ) p o

theorem optimalSocialCost_eq_one_of_positiveFeasible
    {o : C} {x : DistancePoint σ} (hx : PositiveFeasible o x) :
    optimalSocialCost x.toConsistentPseudoMetric = 1 := by
  apply le_antisymm
  · simpa [hx.1] using optimalSocialCost_le x.toConsistentPseudoMetric o
  · obtain ⟨c, hc⟩ := exists_optimalCandidate x.toConsistentPseudoMetric
    rw [← hc]
    exact hx.2 c

theorem optimalSocialCost_eq_zero_of_zeroFeasible
    {p : Lottery C} {o : C} {x : DistancePoint σ}
    (hx : ZeroFeasible p o x) :
    optimalSocialCost x.toConsistentPseudoMetric = 0 := by
  apply le_antisymm
  · simpa [hx.1] using optimalSocialCost_le x.toConsistentPseudoMetric o
  · exact optimalSocialCost_nonneg _

theorem profileDistortion_eq_top_of_zeroObstruction
    (p : Lottery C) (hzero : HasZeroObstruction (σ := σ) p) :
    profileDistortion σ p = ⊤ := by
  rcases hzero with ⟨o, x, hx⟩
  apply top_unique
  apply le_iSup_of_le x.toConsistentPseudoMetric
  rw [distortionRatio,
    optimalSocialCost_eq_zero_of_zeroFeasible hx]
  exact le_of_eq (extendedRatio_pos_zero (lt_of_lt_of_le zero_lt_one hx.2)).symm

theorem positiveProgramValue_le_profileDistortion
    (p : Lottery C) (o : C) :
    positiveProgramValue (σ := σ) p o ≤ profileDistortion σ p := by
  refine iSup_le fun x ↦ ?_
  have hopt := optimalSocialCost_eq_one_of_positiveFeasible x.2
  have hcost : 0 ≤ lotterySocialCost x.1.toConsistentPseudoMetric p :=
    lotterySocialCost_nonneg _ p
  calc
    ENNReal.ofReal (lotterySocialCost x.1.toConsistentPseudoMetric p) =
        distortionRatio x.1.toConsistentPseudoMetric p := by
      rw [distortionRatio, hopt, extendedRatio_of_pos_denominator zero_lt_one]
      simp
    _ ≤ profileDistortion σ p :=
      le_iSup (fun d : ConsistentPseudoMetric σ ↦ distortionRatio d p)
        x.1.toConsistentPseudoMetric

theorem finiteMetricProgramValue_le_profileDistortion (p : Lottery C) :
    finiteMetricProgramValue (σ := σ) p ≤ profileDistortion σ p := by
  by_cases hzero : HasZeroObstruction (σ := σ) p
  · rw [finiteMetricProgramValue, if_pos hzero,
      profileDistortion_eq_top_of_zeroObstruction p hzero]
  · rw [finiteMetricProgramValue, if_neg hzero]
    exact iSup_le fun o ↦ positiveProgramValue_le_profileDistortion p o

theorem positive_normalization
    (d : ConsistentPseudoMetric σ) (p : Lottery C)
    (hopt : 0 < optimalSocialCost d) :
    ∃ o : C, ∃ x : DistancePoint σ,
      PositiveFeasible o x ∧
        lotterySocialCost x.toConsistentPseudoMetric p =
          lotterySocialCost d p / optimalSocialCost d := by
  obtain ⟨o, ho⟩ := exists_optimalCandidate d
  let base := DistancePoint.ofConsistentPseudoMetric d
  let r : ℝ := (optimalSocialCost d)⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr hopt.le
  let x := base.scale r hr
  refine ⟨o, x, ?_, ?_⟩
  · constructor
    · rw [DistancePoint.candidateSocialCost_scale]
      simp [base, r, ho, hopt.ne']
    · intro c
      rw [DistancePoint.candidateSocialCost_scale]
      have hc := optimalSocialCost_le d c
      simp only [base, DistancePoint.candidateSocialCost_to_of]
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hopt).2 (by simpa using hc)
  · rw [DistancePoint.lotterySocialCost_scale]
    simp only [base, DistancePoint.lotterySocialCost_to_of, r]
    rw [inv_mul_eq_div]

theorem zero_normalization
    (d : ConsistentPseudoMetric σ) (p : Lottery C)
    (hopt : optimalSocialCost d = 0)
    (hcost : 0 < lotterySocialCost d p) :
    HasZeroObstruction (σ := σ) p := by
  obtain ⟨o, ho⟩ := exists_optimalCandidate d
  let base := DistancePoint.ofConsistentPseudoMetric d
  let r : ℝ := (lotterySocialCost d p)⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr hcost.le
  let x := base.scale r hr
  refine ⟨o, x, ?_, ?_⟩
  · rw [DistancePoint.candidateSocialCost_scale]
    simp [base, r, ho, hopt]
  · rw [DistancePoint.lotterySocialCost_scale]
    simp [base, r, hcost.ne']

theorem distortionRatio_le_finiteMetricProgramValue
    (p : Lottery C) (d : ConsistentPseudoMetric σ) :
    distortionRatio d p ≤ finiteMetricProgramValue (σ := σ) p := by
  by_cases hzero : HasZeroObstruction (σ := σ) p
  · rw [finiteMetricProgramValue, if_pos hzero]
    exact le_top
  rw [finiteMetricProgramValue, if_neg hzero]
  have hopt0 := optimalSocialCost_nonneg d
  rcases hopt0.eq_or_lt with hopt | hopt
  · have hopt' : optimalSocialCost d = 0 := hopt.symm
    have hcost0 : lotterySocialCost d p = 0 := by
      rcases (lotterySocialCost_nonneg d p).eq_or_lt with hcost | hcost
      · exact hcost.symm
      · exact (hzero (zero_normalization d p hopt' hcost)).elim
    simp [distortionRatio, hopt', hcost0]
  · rcases positive_normalization d p hopt with ⟨o, x, hx, hobj⟩
    rw [distortionRatio, extendedRatio_of_pos_denominator hopt, ← hobj]
    exact (le_iSup_of_le o
      (le_iSup_of_le (⟨x, hx⟩ : {x : DistancePoint σ // PositiveFeasible o x})
        le_rfl))

/-- Semantic correctness of `LP_o` and `ZLP_o`: their finite family computes
the manuscript's extended profile distortion, including unbounded and
zero-optimum cases. -/
theorem profileDistortion_eq_finiteMetricProgramValue (p : Lottery C) :
    profileDistortion σ p = finiteMetricProgramValue (σ := σ) p := by
  apply le_antisymm
  · rw [profileDistortion]
    exact iSup_le fun d ↦ distortionRatio_le_finiteMetricProgramValue p d
  · exact finiteMetricProgramValue_le_profileDistortion p

/-- Exact number of `LP_o` and `ZLP_o` instances for all ordered `K`-lists. -/
def listProgramCount (K : ℕ) : ℕ :=
  2 * Fintype.card C * Fintype.card (KList K C)

theorem listProgramCount_eq (K : ℕ) :
    listProgramCount (C := C) K = 2 * Fintype.card C ^ (K + 1) := by
  simp only [listProgramCount, Fintype.card_fun, Fintype.card_fin, pow_succ]
  ring

end

end MetricVoting.LP



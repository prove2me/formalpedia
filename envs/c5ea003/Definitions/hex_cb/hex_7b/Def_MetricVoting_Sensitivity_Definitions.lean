-- Prove2me | Definitions.hex_cb.hex_7b.Def_MetricVoting_Sensitivity_Definitions
-- name    : MetricVoting_Sensitivity_Definitions
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:20:35.804682+00:00
-- url     : https://prove2.me/theorems/cb7b05f0-bbdf-59e1-9972-81b1108cd46d
-- title:
--   Size-fixed deletion sensitivity
-- statement:
--   These definitions retain deleted voters as subtypes.  The supremum is taken
--   only over positive-optimum metrics, exactly as in the manuscript; zero-optimum
--   instances are handled separately by `Sensitivity.Boundary`.

import Definitions.hex_28.hex_f1.Def_MetricVoting_Sensitivity_Boundary

/-!
# Size-fixed deletion sensitivity

These definitions retain deleted voters as subtypes.  The supremum is taken
only over positive-optimum metrics, exactly as in the manuscript; zero-optimum
instances are handled separately by `Sensitivity.Boundary`.
-/

set_option autoImplicit false

namespace MetricVoting.Sensitivity

open scoped BigOperators ENNReal Classical

noncomputable section

universe u v

variable {C : Type v}

/-- A canonical finite structure on the remaining-voter subtype.  Supplying
this structure explicitly prevents a rule family from seeing different
extensionally equal `Fintype` dictionaries in different parts of a proof. -/
@[reducible] noncomputable def finRemainingFintype {n : ℕ} (voter : Fin n) :
    Fintype {w : Fin n // w ≠ voter} :=
  Fintype.ofFinite {w : Fin n // w ≠ voter}

/-- Normalized EMD for one deletion on an explicitly supplied positive-
optimum instance. -/
def normalizedDeletionDistance
    {V : Type u} [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C]
    (F : RuleFamily.{u, v} C) (σ : Profile V C)
    (d : ConsistentPseudoMetric σ) (voter : V)
    [Fintype {w : V // w ≠ voter}]
    [Nonempty {w : V // w ≠ voter}] : ENNReal :=
  extendedRatio
    (Transport.candidateEMD d (F.outcome σ) (F.outcome (σ.delete voter)))
    (optimalSocialCost d)

/-- `Fin n` specialization, with nonemptiness of the remaining voters derived
from `n ≥ 2`. -/
def finNormalizedDeletionDistance
    [Fintype C] [Nonempty C]
    (F : RuleFamily C) (n : ℕ) (hn : 2 ≤ n)
    (σ : Profile (Fin n) C) (d : ConsistentPseudoMetric σ)
    (voter : Fin n) : ENNReal :=
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  letI : Fintype {w : Fin n // w ≠ voter} := finRemainingFintype voter
  letI : Nonempty {w : Fin n // w ≠ voter} :=
    SensitivityBoundary.remainingVotersNonempty voter (by simpa using hn)
  normalizedDeletionDistance F σ d voter

/-- Size-fixed worst-case deletion sensitivity on a fixed candidate type. -/
def worstCaseSensitivity
    [Fintype C] [Nonempty C]
    (F : RuleFamily C) (n : ℕ) (hn : 2 ≤ n) : ENNReal :=
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ⨆ σ : Profile (Fin n) C,
    ⨆ d : {d : ConsistentPseudoMetric σ // 0 < optimalSocialCost d},
      ⨆ voter : Fin n, finNormalizedDeletionDistance F n hn σ d.1 voter

/-- Average candidate EMD over all single-voter deletions, normalized by the
original optimum. -/
def averageDeletionDistance
    [Fintype C] [Nonempty C]
    (F : RuleFamily C) (n : ℕ) (hn : 2 ≤ n)
    (σ : Profile (Fin n) C) (d : ConsistentPseudoMetric σ) : ENNReal :=
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  extendedRatio
    (finiteAverage fun voter : Fin n ↦
      letI : Fintype {w : Fin n // w ≠ voter} := finRemainingFintype voter
      letI : Nonempty {w : Fin n // w ≠ voter} :=
        SensitivityBoundary.remainingVotersNonempty voter (by simpa using hn)
      Transport.candidateEMD d (F.outcome σ) (F.outcome (σ.delete voter)))
    (optimalSocialCost d)

/-- Size-fixed average deletion sensitivity on a fixed candidate type. -/
def averageSensitivity
    [Fintype C] [Nonempty C]
    (F : RuleFamily C) (n : ℕ) (hn : 2 ≤ n) : ENNReal :=
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  ⨆ σ : Profile (Fin n) C,
    ⨆ d : {d : ConsistentPseudoMetric σ // 0 < optimalSocialCost d},
      averageDeletionDistance F n hn σ d.1

/-- Pointwise average deletion movement is bounded by pointwise worst-case
movement. -/
theorem averageDeletionDistance_le_iSup
    [Fintype C] [Nonempty C]
    (F : RuleFamily C) (n : ℕ) (hn : 2 ≤ n) [Nonempty (Fin n)]
    (σ : Profile (Fin n) C) (d : ConsistentPseudoMetric σ)
    (hopt : 0 < optimalSocialCost d) :
    averageDeletionDistance F n hn σ d ≤
      ⨆ voter : Fin n, finNormalizedDeletionDistance F n hn σ d voter := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let movement : Fin n → ℝ := fun voter ↦
    letI : Fintype {w : Fin n // w ≠ voter} := finRemainingFintype voter
    letI : Nonempty {w : Fin n // w ≠ voter} :=
      SensitivityBoundary.remainingVotersNonempty voter (by simpa using hn)
    Transport.candidateEMD d (F.outcome σ) (F.outcome (σ.delete voter))
  rw [averageDeletionDistance, extendedRatio_of_pos_denominator hopt]
  let S := ⨆ voter : Fin n,
    finNormalizedDeletionDistance F n hn σ d voter
  change ENNReal.ofReal (finiteAverage movement / optimalSocialCost d) ≤ S
  by_cases hS : S = ⊤
  · rw [hS]
    exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hS]
  have havg :
      finiteAverage movement / optimalSocialCost d =
        finiteAverage fun voter : Fin n ↦
          movement voter / optimalSocialCost d := by
    calc
      finiteAverage movement / optimalSocialCost d =
          ((∑ voter : Fin n, movement voter) /
              (Fintype.card (Fin n) : ℝ)) / optimalSocialCost d := rfl
      _ = (∑ voter : Fin n, movement voter) /
          ((Fintype.card (Fin n) : ℝ) * optimalSocialCost d) := div_div _ _ _
      _ = (∑ voter : Fin n, movement voter) /
          (optimalSocialCost d * (Fintype.card (Fin n) : ℝ)) := by
        rw [mul_comm]
      _ = ((∑ voter : Fin n, movement voter) / optimalSocialCost d) /
          (Fintype.card (Fin n) : ℝ) := (div_div _ _ _).symm
      _ = (∑ voter : Fin n, movement voter / optimalSocialCost d) /
          (Fintype.card (Fin n) : ℝ) := by rw [Finset.sum_div]
      _ = finiteAverage (fun voter : Fin n ↦
          movement voter / optimalSocialCost d) := rfl
  rw [havg]
  unfold finiteAverage
  have hcardpos : (0 : ℝ) < Fintype.card (Fin n) := by positivity
  rw [div_le_iff₀ hcardpos]
  calc
    (∑ voter : Fin n, movement voter / optimalSocialCost d) ≤
        ∑ _voter : Fin n, S.toReal := by
      apply Finset.sum_le_sum
      intro voter _
      have hv := le_iSup (fun w : Fin n ↦
        finNormalizedDeletionDistance F n hn σ d w) voter
      change finNormalizedDeletionDistance F n hn σ d voter ≤ S at hv
      rw [finNormalizedDeletionDistance, normalizedDeletionDistance,
        extendedRatio_of_pos_denominator hopt] at hv
      letI : Fintype {w : Fin n // w ≠ voter} := finRemainingFintype voter
      letI : Nonempty {w : Fin n // w ≠ voter} :=
        SensitivityBoundary.remainingVotersNonempty voter (by simpa using hn)
      have hcandnonneg :
          0 ≤ Transport.candidateEMD d
            (F.outcome σ) (F.outcome (σ.delete voter)) := by
        letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
        exact Transport.emd_nonneg _ _
      have hvreal := ENNReal.toReal_mono hS hv
      have hratioNonneg :
          0 ≤ Transport.candidateEMD d
              (F.outcome σ) (F.outcome (σ.delete voter)) /
            optimalSocialCost d :=
        div_nonneg hcandnonneg hopt.le
      calc
        movement voter / optimalSocialCost d =
            Transport.candidateEMD d
                (F.outcome σ) (F.outcome (σ.delete voter)) /
              optimalSocialCost d := by rfl
        _ = (ENNReal.ofReal
            (Transport.candidateEMD d
                (F.outcome σ) (F.outcome (σ.delete voter)) /
              optimalSocialCost d)).toReal :=
          (ENNReal.toReal_ofReal hratioNonneg).symm
        _ ≤ S.toReal := hvreal
    _ = S.toReal * (Fintype.card (Fin n) : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_comm _ _

/-- The manuscript's elementary comparison
`average sensitivity ≤ worst-case sensitivity`. -/
theorem averageSensitivity_le_worstCaseSensitivity
    [Fintype C] [Nonempty C]
    (F : RuleFamily C) (n : ℕ) (hn : 2 ≤ n) :
    averageSensitivity F n hn ≤ worstCaseSensitivity F n hn := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [averageSensitivity, worstCaseSensitivity]
  refine iSup_mono fun σ ↦ ?_
  refine iSup_mono fun d ↦ ?_
  exact averageDeletionDistance_le_iSup F n hn σ d.1 d.2

end

end MetricVoting.Sensitivity



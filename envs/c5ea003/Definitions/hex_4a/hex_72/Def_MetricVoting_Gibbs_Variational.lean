-- Prove2me | Definitions.hex_4a.hex_72.Def_MetricVoting_Gibbs_Variational
-- name    : MetricVoting_Gibbs_Variational
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:28:42.168669+00:00
-- url     : https://prove2.me/theorems/4a725727-3bd4-57df-801f-73d6156a65dc
-- title:
--   Finite Gibbs variational inequality
-- statement:
--   This file verifies the manuscript's variational inequality, including its
--   infinite-energy convention.  Infinite-energy states have zero Gibbs mass and
--   therefore contribute neither energy nor entropy.

import Definitions.hex_85.hex_2b.Def_MetricVoting_Gibbs_Real
import Definitions.hex_87.hex_48.Def_MetricVoting_Gibbs_Entropy

/-!
# Finite Gibbs variational inequality

This file verifies the manuscript's variational inequality, including its
infinite-energy convention.  Infinite-energy states have zero Gibbs mass and
therefore contribute neither energy nor entropy.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

open scoped BigOperators ENNReal

noncomputable section

variable {Ω : Type*} [Fintype Ω]

theorem log_probability_of_finite (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) (hω : E ω ≠ ⊤) :
    Real.log (probability η E hfinite ω) =
      -η * (E ω).toReal - Real.log (realPartition η E) := by
  rw [probability_apply_of_finite η E hfinite ω hω]
  rw [Real.log_div (Real.exp_ne_zero _) (realPartition_pos η E hfinite).ne']
  rw [Real.log_exp]

theorem entropyTerm_probability (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) (ω : Ω) :
    entropyTerm (probability η E hfinite ω) =
      η * (probability η E hfinite ω * finiteEnergy E ω) +
        probability η E hfinite ω * Real.log (realPartition η E) := by
  by_cases hω : E ω = ⊤
  · rw [probability_apply_of_infinite η E hfinite ω hω]
    simp [finiteEnergy, entropyTerm, hω]
  · have hp := probability_pos_of_finite η E hfinite ω hω
    rw [entropyTerm, if_neg hp.ne']
    rw [log_probability_of_finite η E hfinite ω hω]
    simp only [finiteEnergy]
    ring

/-- Entropy-energy identity for the finite Gibbs distribution. -/
theorem entropy_probability_eq (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) :
    entropy (probability η E hfinite) =
      η * energyExpectation η E hfinite + Real.log (realPartition η E) := by
  calc
    entropy (probability η E hfinite) =
        ∑ ω : Ω, (η * (probability η E hfinite ω * finiteEnergy E ω) +
          probability η E hfinite ω * Real.log (realPartition η E)) := by
      apply Finset.sum_congr rfl
      intro ω _
      exact entropyTerm_probability η E hfinite ω
    _ = η * energyExpectation η E hfinite +
        (∑ ω : Ω, probability η E hfinite ω) *
          Real.log (realPartition η E) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        energyExpectation]
    _ = η * energyExpectation η E hfinite + Real.log (realPartition η E) := by
      rw [sum_probability_eq_one]
      ring

/-- The two entropy facts used together in the displayed variational
calculation: the Gibbs entropy-energy identity and the finite-cardinality
entropy upper bound. -/
theorem gibbs_entropy_identity_and_bound (η : ℝ) (E : Ω → ENNReal)
    (hfinite : ∃ ω, E ω ≠ ⊤) :
    entropy (probability η E hfinite) =
        η * energyExpectation η E hfinite + Real.log (realPartition η E) ∧
      entropy (probability η E hfinite) ≤ Real.log (Fintype.card Ω) := by
  letI : Nonempty Ω := ⟨Classical.choose hfinite⟩
  exact ⟨entropy_probability_eq η E hfinite,
    entropy_le_log_card (probability η E hfinite)
      (probability_nonneg η E hfinite) (sum_probability_eq_one η E hfinite)⟩

/-- Exact equality-and-inequality chain displayed in the proof of
`lem:gibbs-variational`. -/
theorem energyExpectation_eq_entropy_sub_logPartition_and_le
    (η : ℝ) (E : Ω → ENNReal) (hη : 0 < η)
    (hfinite : ∃ ω, E ω ≠ ⊤) :
    energyExpectation η E hfinite =
        (entropy (probability η E hfinite) -
          Real.log (realPartition η E)) / η ∧
      energyExpectation η E hfinite ≤
        (Real.log (Fintype.card Ω) -
          Real.log (realPartition η E)) / η := by
  obtain ⟨hidentity, hentropy⟩ :=
    gibbs_entropy_identity_and_bound η E hfinite
  have heq : energyExpectation η E hfinite =
      (entropy (probability η E hfinite) -
        Real.log (realPartition η E)) / η := by
    apply (eq_div_iff hη.ne').2
    linarith
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right hentropy _) hη.le

theorem exp_neg_mul_energy_le_realPartition (η : ℝ) (E : Ω → ENNReal)
    (ω : Ω) (hω : E ω ≠ ⊤) :
    Real.exp (-η * (E ω).toReal) ≤ realPartition η E := by
  have hle : rawWeight η E ω ≤ partition η E := by
    exact Finset.single_le_sum (s := Finset.univ) (f := rawWeight η E)
      (fun _ _ ↦ zero_le) (Finset.mem_univ ω)
  have hreal := ENNReal.toReal_mono (partition_ne_top η E) hle
  simpa [realPartition, rawWeight_toReal, hω] using hreal

theorem neg_mul_bound_le_log_realPartition (η B : ℝ) (E : Ω → ENNReal)
    (hη : 0 < η) (hfinite : ∃ ω, E ω ≠ ⊤)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B) :
    -η * B ≤ Real.log (realPartition η E) := by
  obtain ⟨ω, hω, hωB⟩ := hB
  have hexp : Real.exp (-η * B) ≤ Real.exp (-η * (E ω).toReal) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hle : Real.exp (-η * B) ≤ realPartition η E :=
    hexp.trans (exp_neg_mul_energy_le_realPartition η E ω hω)
  have hlog := (Real.log_le_log_iff (Real.exp_pos _) (realPartition_pos η E hfinite)).2 hle
  simpa using hlog

/-- `lem:gibbs-variational`: a finite Gibbs law whose minimum energy is at
most `B` has expected energy at most `B + log |Ω| / η`. -/
theorem gibbs_variational_inequality (η B : ℝ) (E : Ω → ENNReal)
    (hη : 0 < η) (hfinite : ∃ ω, E ω ≠ ⊤)
    (hB : ∃ ω, E ω ≠ ⊤ ∧ (E ω).toReal ≤ B) :
    energyExpectation η E hfinite ≤
      B + Real.log (Fintype.card Ω) / η := by
  obtain ⟨ω₀, hω₀, hω₀B⟩ := hB
  letI : Nonempty Ω := ⟨ω₀⟩
  have hentropy : entropy (probability η E hfinite) ≤
      Real.log (Fintype.card Ω) :=
    entropy_le_log_card (probability η E hfinite)
      (probability_nonneg η E hfinite) (sum_probability_eq_one η E hfinite)
  have hidentity := entropy_probability_eq η E hfinite
  have hpartition : -η * B ≤ Real.log (realPartition η E) :=
    neg_mul_bound_le_log_realPartition η B E hη hfinite ⟨ω₀, hω₀, hω₀B⟩
  have hdiff : energyExpectation η E hfinite - B ≤
      Real.log (Fintype.card Ω) / η := by
    apply (le_div_iff₀ hη).2
    nlinarith
  linarith

end

end MetricVoting.Gibbs



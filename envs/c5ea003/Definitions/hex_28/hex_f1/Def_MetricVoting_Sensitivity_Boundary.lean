-- Prove2me | Definitions.hex_28.hex_f1.Def_MetricVoting_Sensitivity_Boundary
-- name    : MetricVoting_Sensitivity_Boundary
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:10:46.906478+00:00
-- url     : https://prove2.me/theorems/28f13630-e5ba-5c7a-acec-cb9d2c482b8b
-- title:
--   Boundary cases for deletion sensitivity
-- statement:
--   This file verifies the zero-optimum deletion argument in
--   `app:normalization-conventions` and the comparison
--   `eq:deletion-opt-comparison`.  Deleting a voter keeps the remaining voters as
--   the subtype `{u // u ≠ v}`.

import Definitions.hex_e0.hex_22.Def_MetricVoting_SocialChoice
import Definitions.hex_b4.hex_0f.Def_MetricVoting_Stability
import Definitions.hex_de.hex_2b.Def_MetricVoting_Transport_All

/-!
# Boundary cases for deletion sensitivity

This file verifies the zero-optimum deletion argument in
`app:normalization-conventions` and the comparison
`eq:deletion-opt-comparison`.  Deleting a voter keeps the remaining voters as
the subtype `{u // u ≠ v}`.
-/

set_option autoImplicit false

namespace MetricVoting

open scoped BigOperators ENNReal Classical

noncomputable section

universe u v

namespace ConsistentPseudoMetric

variable {V : Type u} {C : Type v} {σ : Profile V C}

/-- The inclusion of the election after deleting `v` into the original
voter-candidate disjoint union. -/
def deletionEmbedding (v : V) : ({u : V // u ≠ v} ⊕ C) → V ⊕ C
  | Sum.inl w => Sum.inl w.1
  | Sum.inr c => Sum.inr c

/-- Restrict a consistent election pseudometric after deleting one voter. -/
def deleteVoter (d : ConsistentPseudoMetric σ) (v : V) :
    ConsistentPseudoMetric (σ.delete v) where
  space := PseudoMetricSpace.induced (deletionEmbedding (C := C) v) d.space
  consistent := by
    intro w a b hab
    exact d.ordinal_consistency ((Profile.ranksAbove_delete σ v w a b).mp hab)

@[simp]
theorem deleteVoter_voterCandidateDistance
    (d : ConsistentPseudoMetric σ) (v : V) (w : {u : V // u ≠ v}) (c : C) :
    (d.deleteVoter v).voterCandidateDistance w c =
      d.voterCandidateDistance w.1 c := by
  rfl

@[simp]
theorem deleteVoter_candidateDistance
    (d : ConsistentPseudoMetric σ) (v : V) (a b : C) :
    (d.deleteVoter v).candidateDistance a b = d.candidateDistance a b := by
  rfl

end ConsistentPseudoMetric

namespace SensitivityBoundary

variable {V : Type u} {C : Type v} {σ : Profile V C}

/-- The subtype of voters remaining after a deletion is nonempty when the
original voter type has cardinality at least two. -/
theorem remainingVotersNonempty [Fintype V] (v : V)
    (hV : 2 ≤ Fintype.card V) : Nonempty {u : V // u ≠ v} := by
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card
    (lt_of_lt_of_le (by decide : 1 < 2) hV) v
  exact ⟨⟨w, hw⟩⟩

/-- A rule family has finite distortion at every finite nonempty voter type. -/
def FiniteDistortionFamily [Fintype C] [Nonempty C]
    (F : RuleFamily.{u, v} C) : Prop :=
  ∀ {W : Type u} [Fintype W] [Nonempty W],
    ruleDistortion (RuleFamily.fixed (V := W) F) ≠ ⊤

/-- Candidate social cost after deletion is the average of the original
voter-candidate distances over the remaining-voter subtype. -/
theorem candidateSocialCost_deleteVoter_eq
    [Fintype V] [Fintype C] {v : V} [Nonempty {u : V // u ≠ v}]
    (d : ConsistentPseudoMetric σ) (c : C) :
    candidateSocialCost (d.deleteVoter v) c =
      (∑ w : {u : V // u ≠ v}, d.voterCandidateDistance w.1 c) /
        (Fintype.card {u : V // u ≠ v} : ℝ) := by
  rfl

/-- Deleting one voter can increase the average cost of a fixed candidate by
at most the factor `n / (n - 1)`. -/
theorem candidateSocialCost_deleteVoter_le
    [Fintype V] [Nonempty V] [Fintype C]
    (d : ConsistentPseudoMetric σ) (v : V)
    [remainingFintype : Fintype {u : V // u ≠ v}]
    [Nonempty {u : V // u ≠ v}] (c : C)
    (hV : 2 ≤ Fintype.card V) :
    candidateSocialCost (d.deleteVoter v) c ≤
      ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
        candidateSocialCost d c := by
  have hremainingFintype : remainingFintype =
      Subtype.fintype (fun u : V ↦ u ≠ v) := Subsingleton.elim _ _
  cases hremainingFintype
  classical
  have hremaining : 0 < Fintype.card {u : V // u ≠ v} := by
    rw [card_subtype_ne]
    omega
  letI : Nonempty {u : V // u ≠ v} := Fintype.card_pos_iff.mp hremaining
  have hsum :
      ∑ w : {u : V // u ≠ v}, d.voterCandidateDistance w.1 c ≤
        ∑ w : V, d.voterCandidateDistance w c := by
    rw [Fintype.sum_eq_add_sum_subtype_ne
      (fun w : V ↦ d.voterCandidateDistance w c) v]
    exact le_add_of_nonneg_left (d.voterCandidateDistance_nonneg v c)
  change
    (∑ w : {u : V // u ≠ v}, d.voterCandidateDistance w.1 c) /
          (Fintype.card {u : V // u ≠ v} : ℝ) ≤
      ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
        ((∑ w : V, d.voterCandidateDistance w c) /
          (Fintype.card V : ℝ))
  rw [card_subtype_ne]
  have hden : (0 : ℝ) < (Fintype.card V - 1 : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hV)
  calc
    (∑ w : {u : V // u ≠ v}, d.voterCandidateDistance w.1 c) /
          (Fintype.card V - 1 : ℕ) ≤
        (∑ w : V, d.voterCandidateDistance w c) /
          (Fintype.card V - 1 : ℕ) :=
      (div_le_div_iff_of_pos_right hden).2 hsum
    _ = ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
          ((∑ w : V, d.voterCandidateDistance w c) /
            (Fintype.card V : ℝ)) := by
      field_simp

/-- `eq:deletion-opt-comparison`: an original optimal candidate remains a
feasible comparison candidate after deletion. -/
theorem deletion_opt_comparison_with_instance
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) (v : V)
    [Fintype {u : V // u ≠ v}]
    [Nonempty {u : V // u ≠ v}] (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d)
    (hV : 2 ≤ Fintype.card V) :
    optimalSocialCost (d.deleteVoter v) ≤
      ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
        optimalSocialCost d := by
  classical
  have hremaining : 0 < Fintype.card {u : V // u ≠ v} := by
    rw [card_subtype_ne]
    omega
  letI : Nonempty {u : V // u ≠ v} := Fintype.card_pos_iff.mp hremaining
  calc
    optimalSocialCost (d.deleteVoter v) ≤
        candidateSocialCost (d.deleteVoter v) o :=
      optimalSocialCost_le (d.deleteVoter v) o
    _ ≤ ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
          candidateSocialCost d o :=
      candidateSocialCost_deleteVoter_le d v o hV
    _ = ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
      optimalSocialCost d := by rw [ho]

/-- `eq:deletion-opt-comparison`, with nonemptiness of the deleted voter type
derived from `n ≥ 2` rather than exposed as an assumption. -/
theorem deletion_opt_comparison
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) (v : V) (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d)
    (hV : 2 ≤ Fintype.card V) :
    letI : Nonempty {u : V // u ≠ v} := remainingVotersNonempty v hV
    optimalSocialCost (d.deleteVoter v) ≤
      ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
        optimalSocialCost d := by
  letI : Nonempty {u : V // u ≠ v} := remainingVotersNonempty v hV
  exact deletion_opt_comparison_with_instance d v o ho hV

/-- Candidate EMD is unchanged when the election pseudometric is restricted
to the remaining voters, because its candidate restriction is unchanged. -/
theorem candidateEMD_deleteVoter
    [Fintype V] [Fintype C] (d : ConsistentPseudoMetric σ) (v : V)
    (p q : Lottery C) :
    Transport.candidateEMD (d.deleteVoter v) p q =
      Transport.candidateEMD d p q := by
  rfl

/-- If two lottery costs vanish for the original and deleted profiles,
respectively, and the original optimum is zero, then their candidate EMD is
zero. -/
theorem candidateEMD_zero_of_deletion_zero_costs
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric σ) (v : V)
    [Nonempty {u : V // u ≠ v}] (p q : Lottery C)
    (hV : 2 ≤ Fintype.card V)
    (hopt : optimalSocialCost d = 0)
    (hp : lotterySocialCost d p = 0)
    (hq : lotterySocialCost (d.deleteVoter v) q = 0) :
    Transport.candidateEMD d p q = 0 := by
  classical
  have hremaining : 0 < Fintype.card {u : V // u ≠ v} := by
    rw [card_subtype_ne]
    omega
  letI : Nonempty {u : V // u ≠ v} := Fintype.card_pos_iff.mp hremaining
  obtain ⟨o, ho⟩ := exists_optimalCandidate d
  obtain ⟨o', ho'⟩ := exists_optimalCandidate (d.deleteVoter v)
  have hozero : candidateSocialCost d o = 0 := by rw [ho, hopt]
  have hodelete : candidateSocialCost (d.deleteVoter v) o = 0 := by
    apply le_antisymm
    · calc
        candidateSocialCost (d.deleteVoter v) o ≤
            ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
              candidateSocialCost d o :=
          candidateSocialCost_deleteVoter_le d v o hV
        _ = 0 := by rw [hozero, mul_zero]
    · exact candidateSocialCost_nonneg (d.deleteVoter v) o
  have hoptdelete : optimalSocialCost (d.deleteVoter v) = 0 := by
    apply le_antisymm
    · exact (optimalSocialCost_le (d.deleteVoter v) o).trans_eq hodelete
    · exact optimalSocialCost_nonneg (d.deleteVoter v)
  have ho'zero : candidateSocialCost (d.deleteVoter v) o' = 0 := by
    rw [ho', hoptdelete]
  have hpo : Transport.candidateEMD d p (PMF.pure o) = 0 := by
    letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
    apply le_antisymm
    · calc
        Transport.candidateEMD d p (PMF.pure o) ≤
            Transport.candidateExpectedDistance d p o :=
          Transport.emd_le_pure_right p o
        _ ≤ lotterySocialCost d p + candidateSocialCost d o :=
          Transport.candidateExpectedDistance_le d p o
        _ = 0 := by rw [hp, hozero, zero_add]
    · exact Transport.emd_nonneg p (PMF.pure o)
  have hoo' : Transport.candidateEMD d (PMF.pure o) (PMF.pure o') = 0 := by
    letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
    apply le_antisymm
    · calc
        Transport.candidateEMD d (PMF.pure o) (PMF.pure o') =
            d.candidateDistance o o' := by
          exact Transport.emd_pure o o'
        _ = (d.deleteVoter v).candidateDistance o o' := by
          rw [ConsistentPseudoMetric.deleteVoter_candidateDistance]
        _ ≤ candidateSocialCost (d.deleteVoter v) o +
              candidateSocialCost (d.deleteVoter v) o' :=
          Transport.candidateDistance_le_socialCost_add (d.deleteVoter v) o o'
        _ = 0 := by rw [hodelete, ho'zero, zero_add]
    · exact Transport.emd_nonneg (PMF.pure o) (PMF.pure o')
  have ho'q : Transport.candidateEMD d (PMF.pure o') q = 0 := by
    rw [← candidateEMD_deleteVoter d v]
    letI : PseudoMetricSpace C :=
      Transport.candidatePseudoMetric (d.deleteVoter v)
    apply le_antisymm
    · calc
        Transport.candidateEMD (d.deleteVoter v) (PMF.pure o') q ≤
            Transport.candidateExpectedDistance (d.deleteVoter v) q o' :=
          Transport.emd_le_pure_left q o'
        _ ≤ lotterySocialCost (d.deleteVoter v) q +
              candidateSocialCost (d.deleteVoter v) o' :=
          Transport.candidateExpectedDistance_le (d.deleteVoter v) q o'
        _ = 0 := by rw [hq, ho'zero, zero_add]
    · exact Transport.emd_nonneg (PMF.pure o') q
  letI : PseudoMetricSpace C := Transport.candidatePseudoMetric d
  apply le_antisymm
  · calc
      Transport.candidateEMD d p q ≤
          Transport.candidateEMD d p (PMF.pure o) +
            Transport.candidateEMD d (PMF.pure o) q :=
        Transport.emd_triangle p (PMF.pure o) q
      _ ≤ Transport.candidateEMD d p (PMF.pure o) +
            (Transport.candidateEMD d (PMF.pure o) (PMF.pure o') +
              Transport.candidateEMD d (PMF.pure o') q) := by
        gcongr
        exact Transport.emd_triangle (PMF.pure o) (PMF.pure o') q
      _ = 0 := by rw [hpo, hoo', ho'q]; norm_num
  · exact Transport.emd_nonneg p q

/-- The manuscript's zero-optimum deletion claim for a finite-distortion rule
family at the original and deleted voter types. -/
theorem zero_optimum_deletion_candidateEMD_of_sizewise_finite
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : RuleFamily C) (σ : Profile V C) (d : ConsistentPseudoMetric σ)
    (v : V) [Nonempty {u : V // u ≠ v}] (hV : 2 ≤ Fintype.card V)
    (hfinite : ruleDistortion (RuleFamily.fixed (V := V) F) ≠ ⊤)
    (hfiniteDelete : ruleDistortion
      (RuleFamily.fixed (V := {u : V // u ≠ v}) F) ≠ ⊤)
    (hopt : optimalSocialCost d = 0) :
    Transport.candidateEMD d (F.outcome σ) (F.outcome (σ.delete v)) = 0 := by
  classical
  have hremaining : 0 < Fintype.card {u : V // u ≠ v} := by
    rw [card_subtype_ne]
    omega
  letI : Nonempty {u : V // u ≠ v} := Fintype.card_pos_iff.mp hremaining
  have hp : lotterySocialCost d (F.outcome σ) = 0 :=
    finiteDistortion_zero_cost_of_zero_optimum
      (RuleFamily.fixed (V := V) F) hfinite σ d hopt
  have hoptDelete : optimalSocialCost (d.deleteVoter v) = 0 := by
    obtain ⟨o, ho⟩ := exists_optimalCandidate d
    apply le_antisymm
    · calc
        optimalSocialCost (d.deleteVoter v) ≤
            ((Fintype.card V : ℝ) / (Fintype.card V - 1 : ℕ)) *
              optimalSocialCost d :=
          deletion_opt_comparison_with_instance d v o ho hV
        _ = 0 := by rw [hopt, mul_zero]
    · exact optimalSocialCost_nonneg (d.deleteVoter v)
  have hq : lotterySocialCost (d.deleteVoter v) (F.outcome (σ.delete v)) = 0 :=
    finiteDistortion_zero_cost_of_zero_optimum
      (RuleFamily.fixed (V := {u : V // u ≠ v}) F) hfiniteDelete
      (σ.delete v) (d.deleteVoter v) hoptDelete
  exact candidateEMD_zero_of_deletion_zero_costs d v
    (F.outcome σ) (F.outcome (σ.delete v)) hV hopt hp hq

/-- The zero-optimum deletion claim with a single global finite-distortion
hypothesis for the rule family.  Nonemptiness after deletion follows from
`n ≥ 2`. -/
theorem zero_optimum_deletion_candidateEMD
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (F : RuleFamily.{u, v} C) (σ : Profile V C)
    (d : ConsistentPseudoMetric σ) (v : V) (hV : 2 ≤ Fintype.card V)
    (hfinite : FiniteDistortionFamily F)
    (hopt : optimalSocialCost d = 0) :
    letI : Nonempty {u : V // u ≠ v} := remainingVotersNonempty v hV
    Transport.candidateEMD d (F.outcome σ) (F.outcome (σ.delete v)) = 0 := by
  letI : Nonempty {u : V // u ≠ v} := remainingVotersNonempty v hV
  exact zero_optimum_deletion_candidateEMD_of_sizewise_finite
    F σ d v hV hfinite hfinite hopt

end SensitivityBoundary

end

end MetricVoting



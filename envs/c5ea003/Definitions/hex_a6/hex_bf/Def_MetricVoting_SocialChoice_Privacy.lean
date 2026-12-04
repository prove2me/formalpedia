-- Prove2me | Definitions.hex_a6.hex_bf.Def_MetricVoting_SocialChoice_Privacy
-- name    : MetricVoting_SocialChoice_Privacy
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:35:14.086988+00:00
-- url     : https://prove2.me/theorems/a6bf043d-6b36-5d94-a229-6b917b088025
-- title:
--   Released-winner differential privacy
-- statement:
--   Privacy is stated for the single candidate sampled from the rule's lottery and
--   for replacement adjacency of reported preference profiles.

import Definitions.hex_a7.hex_ba.Def_MetricVoting_SocialChoice_Metric

/-!
# Released-winner differential privacy

Privacy is stated for the single candidate sampled from the rule's lottery and
for replacement adjacency of reported preference profiles.
-/

set_option autoImplicit false

namespace MetricVoting

universe u v

noncomputable section

variable {V : Type u} {C : Type v}

/-- The real probability that the released winner belongs to `S`. -/
def releasedWinnerProbability [Fintype C] (p : Lottery C) (S : Set C) : ℝ :=
  Lottery.eventProbability p S

/-- Approximate differential privacy under one-voter replacement. -/
def ApproxDifferentiallyPrivate [Fintype C]
    (F : VotingRule V C) (ε δ : ℝ) : Prop :=
  0 ≤ ε ∧ 0 ≤ δ ∧
    ∀ σ τ : Profile V C, σ.ReplacementAdjacent τ → ∀ S : Set C,
      releasedWinnerProbability (F σ) S ≤
        Real.exp ε * releasedWinnerProbability (F τ) S + δ

theorem approxDifferentiallyPrivate_comm [Fintype C]
    {F : VotingRule V C} {ε δ : ℝ} (h : ApproxDifferentiallyPrivate F ε δ)
    {σ τ : Profile V C} (hadj : σ.ReplacementAdjacent τ) (S : Set C) :
    releasedWinnerProbability (F τ) S ≤
      Real.exp ε * releasedWinnerProbability (F σ) S + δ := by
  exact h.2.2 τ σ (Profile.replacementAdjacent_symm hadj) S

/-- Approximate DP for a polymorphic rule family, restricted to one voter type. -/
def RuleFamily.ApproxDifferentiallyPrivate [Fintype V] [Nonempty V]
    [Fintype C] [Nonempty C] (F : RuleFamily C) (ε δ : ℝ) : Prop :=
  _root_.MetricVoting.ApproxDifferentiallyPrivate
    (RuleFamily.fixed (V := V) F) ε δ

end

end MetricVoting



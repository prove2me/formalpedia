-- Prove2me | Definitions.hex_69.hex_8e.Def_MetricVoting_LowerBounds_UniversalPrivacy
-- name    : MetricVoting_LowerBounds_UniversalPrivacy
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:09:51.433009+00:00
-- url     : https://prove2.me/theorems/698e094a-49b9-50bc-90b4-11722a75d10d
-- title:
--   Universal approximate-DP lower bound
-- statement:
--   This module combines two-candidate unanimity with the exact finite affine
--   recurrence along the canonical replacement path.

import Definitions.hex_7a.hex_68.Def_MetricVoting_LowerBounds_PrivacyRecurrence
import Definitions.hex_76.hex_ed.Def_MetricVoting_LowerBounds_TwoCandidate

/-!
# Universal approximate-DP lower bound

This module combines two-candidate unanimity with the exact finite affine
recurrence along the canonical replacement path.
-/

set_option autoImplicit false

namespace MetricVoting

open LowerBounds.PrivacyRecurrence

noncomputable section

namespace AAAI

/-- P126: applying approximate DP to the event `{true}` along one edge of
the canonical replacement chain gives the manuscript recurrence. -/
theorem universalPrivacy_chain_event_recurrence
    (n : ℕ) (F : VotingRule (Fin n) Bool) (ε δ : ℝ)
    (hDP : ApproxDifferentiallyPrivate F ε δ) :
    ∀ t (ht : t < n),
      releasedWinnerProbability
          (F (TwoCandidate.chainProfile n
            ⟨t + 1, Nat.succ_lt_succ ht⟩)) ({true} : Set Bool) ≤
        Real.exp ε *
          releasedWinnerProbability
            (F (TwoCandidate.chainProfile n
              ⟨t, ht.trans (Nat.lt_succ_self n)⟩)) ({true} : Set Bool) +
          δ := by
  intro t ht
  let i : Fin n := ⟨t, ht⟩
  have hadj := TwoCandidate.chainProfile_adjacent n i
  have h := approxDifferentiallyPrivate_comm hDP hadj ({true} : Set Bool)
  simpa [i] using h

/-- `prop:privacy-lower` (source line 2317) on canonical voter and candidate
types.  `Fin n` and `Bool` represent an arbitrary labelled set of `n` voters
and two candidates. -/
theorem universalApproximatePrivacyLowerBound
    (n : ℕ) [Nonempty (Fin n)]
    (F : VotingRule (Fin n) Bool) (hfinite : ruleDistortion F ≠ ⊤)
    (ε δ : ℝ) (hDP : ApproxDifferentiallyPrivate F ε δ) :
    (exponentialSum n ε)⁻¹ ≤ δ ∧
      ∀ c : ℝ, 0 ≤ c → ε ≤ c / (n : ℝ) →
        Real.exp (-c) / (n : ℝ) ≤ δ := by
  have hn : 1 ≤ n := by
    have hnpos : 0 < n := by
      simpa using (Fintype.card_pos : 0 < Fintype.card (Fin n))
    omega
  let p : Fin (n + 1) → ℝ := fun t ↦
    releasedWinnerProbability (F (TwoCandidate.chainProfile n t)) ({true} : Set Bool)
  have hFzero : F (TwoCandidate.chainProfile n 0) = PMF.pure false :=
    twoCandidateUnanimityFromFiniteDistortion F hfinite false true (by decide)
      (fun c ↦ by cases c <;> simp) (TwoCandidate.chainProfile n 0)
      (TwoCandidate.chainProfile_zero_unanimous n)
  have hFlast : F (TwoCandidate.chainProfile n (Fin.last n)) = PMF.pure true :=
    twoCandidateUnanimityFromFiniteDistortion F hfinite true false (by decide)
      (fun c ↦ by cases c <;> simp) (TwoCandidate.chainProfile n (Fin.last n))
      (TwoCandidate.chainProfile_last_unanimous n)
  have hp0 : p ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
    rw [show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 by rfl]
    simp [p, hFzero, releasedWinnerProbability,
      Lottery.eventProbability_eq_toOuterMeasure]
  have hpn : p ⟨n, Nat.lt_succ_self n⟩ = 1 := by
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n by rfl]
    simp [p, hFlast, releasedWinnerProbability,
      Lottery.eventProbability_eq_toOuterMeasure]
  have hstep : ∀ t (ht : t < n),
      p ⟨t + 1, Nat.succ_lt_succ ht⟩ ≤
        Real.exp ε * p ⟨t, ht.trans (Nat.lt_succ_self n)⟩ + δ := by
    intro t ht
    simpa [p] using universalPrivacy_chain_event_recurrence n F ε δ hDP t ht
  constructor
  · exact delta_ge_inv_exponentialSum hn p ε δ hp0 hpn hstep
  · intro c hc hεc
    exact delta_ge_exp_neg_div hn p hDP.1 hDP.2.1 hc hp0 hpn hstep hεc

end AAAI

end

end MetricVoting



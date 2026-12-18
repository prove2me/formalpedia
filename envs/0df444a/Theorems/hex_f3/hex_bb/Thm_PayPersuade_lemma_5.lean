-- Prove2me | Theorems.hex_f3.hex_bb.Thm_PayPersuade_lemma_5
-- name    : PayPersuade.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:48.925352+00:00
-- url     : https://prove2.me/theorems/f3bbe9d6-e81c-5982-b51e-0325fea93694
-- title:
--   Lemma 5 (Garbled Pullback Lemma) — the maximal experiment with the same state–action laws at marginal cost k
-- statement:
--   In the limited-experimentation model, take i.i.d. states and S a set of μ₀-Bayes-plausible laws with Blackwell maximum ρ̄ ∈ S. Deviations are punished by a least-informative ρ_ ∈ S. Fix a contract σ using only experiments in S, and a period τ. There is a contract σ^ρ̄ that uses only experiments in S and agrees with σ before τ. At every on-path h_τ, with u = U(h_τ | σ), the continuation of σ^ρ̄ is obedient and has these properties. (1) The experiment is ρ̄ at almost every on-path h_ς ≿ h_τ. (2) Q_ς(· | h_τ) is unchanged for every ς ≥ τ. (3) U = u_ρ̄ and V = V(h_τ | σ) − k(u_ρ̄ − u). (4) The continuations form one jointly Borel contract.
--
--   Differences from the source:
--   - encoding: the i.i.d. base model of §2 (no exogenous public signal) → an environment with signal space Unit and M̄(θ) = μ₀ for every θ; reason: with a one-point signal space the Bayes-rule version is forced to be the identity, so this is exactly the base model
--   - encoding: continuation contract σ*_{hτ} → one contract σ* agreeing with σ before τ, whose continuation at every on-path hτ is σ*_{hτ}; reason: a jointly Borel family of continuations is the same thing as one contract on the histories succeeding period τ
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Lemma 5, p. 45

import Definitions.hex_b1.hex_f6.Def_PayPersuade_Robust

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Lemma 5 (Garbled Pullback Lemma; arXiv:2503.06007v6, p. 45). In the limited-experimentation model
(i.i.d. states, `S` a bounded poset of `μ₀`-Bayes-plausible laws with maximum `ρ̄`, deviations
punished by a least-informative `ρ_`), fix a contract `σ` using only experiments in `S` and a period
`τ`. There is a contract `σ^ρ̄` using only experiments in `S`, agreeing with `σ` before `τ`, whose
continuation at every on-path `h_τ` (with `u = U(h_τ | σ)`) is obedient and satisfies
(1) `ρ(h_ς) = ρ̄` at almost every on-path `h_ς ≿ h_τ`; (2) `Q^{σ^ρ̄}_ς(· | h_τ) = Q^σ_ς(· | h_τ)` for
every `ς ≥ τ`; (3) `U = u_ρ̄` and `V = V(h_τ | σ) - k (u_ρ̄ - u)`; (4) the continuations form one
jointly Borel contract. -/
theorem lemma_5 {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀)
    (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (hBP : ∀ ρ ∈ Sx, IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀)
    (ρbar : ProbabilityMeasure (Belief Θ)) (hbar : IsBoundedPosetWith Sx ρbar)
    (ρlow : ProbabilityMeasure (Belief Θ)) (hlow : IsLeastInformative E Sx ρlow)
    (σ : Contract E μ₀) (hσ : UsesOnly Sx σ) (τ : ℕ) :
    ∃ σbar : Contract E μ₀, UsesOnly Sx σbar ∧
      (∀ n < τ, ∀ h : Hist Θ A Unit n, SameProfileAt σbar σ h) ∧
      ∀ h : Hist Θ A Unit τ, ¬ Deviated h →
        ObedientFrom σbar (constPenal ρlow) τ h ∧
        (∀ ς, τ ≤ ς → ∀ᵐ x ∂contLaw σbar (constPenal ρlow) RStrategy.obey τ h,
          σbar.experiment ς (x.hist ς) = (ρbar : Measure (Belief Θ))) ∧
        (∀ ς, τ ≤ ς → outcomeLawFrom σbar (constPenal ρlow) τ h ς =
          outcomeLawFrom σ (constPenal ρlow) τ h ς) ∧
        recValueAt σbar (constPenal ρlow) RStrategy.obey τ h =
          E.noTransferValue (ρbar : Measure (Belief Θ)) ∧
        senValueAt σbar (constPenal ρlow) τ h = senValueAt σ (constPenal ρlow) τ h -
          E.k * (E.noTransferValue (ρbar : Measure (Belief Θ)) -
            recValueAt σ (constPenal ρlow) RStrategy.obey τ h) := by sorry

end PayPersuade

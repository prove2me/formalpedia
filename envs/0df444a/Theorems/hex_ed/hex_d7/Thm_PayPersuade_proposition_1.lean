-- Prove2me | Theorems.hex_ed.hex_d7.Thm_PayPersuade_proposition_1
-- name    : PayPersuade.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:02.386783+00:00
-- url     : https://prove2.me/theorems/edd737ec-176f-5164-912f-9851fb8022d7
-- title:
--   Proposition 1 (Optimal Loyalty Contracts) — existence, bifurcation, deterministic promotion, transfers iff λ* = k, and uniqueness
-- statement:
--   In the rideshare game, let m be the marginal ride and λ* = min{c_m, k}, and suppose incentives are balanced. There is an optimal contract σ* that is a loyalty contract (stopping times T_1 ≤ ⋯ ≤ T_n) and at which transfers are a last resort, with four further properties. (1) Before T_i, ride i gets ρ^BP_i if c_i < λ* and ρ^∅_i if c_i > λ*. (2) T_i is almost surely constant whenever c_i ≠ λ*. (3) Expected discounted transfers T(σ*) are positive if and only if λ* = k. (4) Every optimal σ has the same expected discounted transfers as σ*, and for every ride with c_i ≠ λ* the same joint law of (θ_i, a_i) in every period.
--
--   Differences from the source:
--   - encoding: ride i, its experiment ρ_i(h), "θ_i = a_i" → rides indexed by Fin n (ride i+1 is index i); ρ_i(h) is the law of the posterior probability μ^i that ride i is good under ρ(h); states and actions in Fin n → Fin 2; reason: notation only
--   - encoding: Sender commits to a signal structure S : Θ → Δ(S) and Receiver best-responds; histories record signals and actions (pp. 7–9) → a contract is a Borel kernel giving, at every history, a joint law of (posterior, recommended action) whose posterior marginal is Bayes-plausible at the current prior, plus a Borel transfer rule into [0, C]; histories record posterior, recommendation, action, public signal and the public draw; reason: the paper itself adopts this belief-plus-recommendation representation (p. 7 and footnote 17); public draws are part of histories (footnote 9)
--   - encoding: for every τ and Pσ-almost all hτ, for on-path recommendations (μ, a) and almost all on-path successors hς → for every pair τ < ς, almost surely along the trajectory law; reason: the nested almost-sure statements are equivalent by disintegration of the trajectory law; the quantifier over the countably many ς commutes with almost-surely
--   - encoding: "T_i is deterministic" → T_i is almost surely equal to a constant in ℕ ∪ {∞}; reason: promotion may never occur (T_i = ∞), as for rides above λ* when λ* < k
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Proposition 1, p. 14

import Definitions.hex_d4.hex_c6.Def_PayPersuade_Loyalty

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Proposition 1 (Optimal Loyalty Contracts; arXiv:2503.06007v6, p. 14). Suppose incentives are
balanced (`m` the marginal ride, `λ* = min {c_m, k}`). There is an optimal loyalty contract `σ*`
at which transfers are a last resort, such that (1) before `Tᵢ`, ride `i` gets `ρᵢ^BP` if
`cᵢ < λ*` and `ρᵢ^∅` if `cᵢ > λ*`; (2) `Tᵢ` is deterministic whenever `cᵢ ≠ λ*`; (3) expected
discounted transfers are positive iff `λ* = k`; (4) every optimal `σ` has the same expected
discounted transfers as `σ*`, and the same joint law of `(θᵢ, aᵢ)` in every period for every ride
with `cᵢ ≠ λ*`. -/
theorem proposition_1 {n : ℕ} (E : Env (Rides n) (Rides n) Unit) (μ₀ : Belief (Rides n))
    (cost q : Fin n → ℝ) (hR : IsRideshare E μ₀ cost q) (m : Fin n)
    (hm : IsMarginalRide cost q E.δ m) (hbal : Balanced cost q E.δ E.k m) :
    ∃ σ : Contract E μ₀, ∃ T : Fin n → Path (Rides n) (Rides n) Unit → WithTop ℕ,
      Optimal σ ∧ IsLoyaltyContract q σ T ∧ TransfersLastResort σ ∧
      (∀ τ : ℕ, ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey, ∀ i, (τ : WithTop ℕ) < T i x →
        (cost i < clearingPrice cost E.k m → rideExpAt σ x τ i = expBP q i) ∧
        (clearingPrice cost E.k m < cost i → rideExpAt σ x τ i = expNone q i)) ∧
      (∀ i, cost i ≠ clearingPrice cost E.k m → ∃ t : WithTop ℕ,
        ∀ᵐ x ∂pathLaw σ (E.noInfoPenal μ₀) RStrategy.obey, T i x = t) ∧
      (0 < transferValue σ (E.noInfoPenal μ₀) ↔ clearingPrice cost E.k m = E.k) ∧
      ∀ σ' : Contract E μ₀, Optimal σ' →
        transferValue σ' (E.noInfoPenal μ₀) = transferValue σ (E.noInfoPenal μ₀) ∧
        ∀ i, cost i ≠ clearingPrice cost E.k m → ∀ τ : ℕ,
          (outcomeLaw σ' (E.noInfoPenal μ₀) τ).map (fun p => (p.1 i, p.2 i)) =
            (outcomeLaw σ (E.noInfoPenal μ₀) τ).map (fun p => (p.1 i, p.2 i)) := by sorry

end PayPersuade

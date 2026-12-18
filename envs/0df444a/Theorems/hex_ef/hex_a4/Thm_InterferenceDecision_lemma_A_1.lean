-- Prove2me | Theorems.hex_ef.hex_a4.Thm_InterferenceDecision_lemma_A_1
-- name    : InterferenceDecision.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:21.497638+00:00
-- url     : https://prove2.me/theorems/efa43755-ba1f-54ba-aba0-a0a4bd433b34
-- title:
--   Lemma A.1 — increment identities (43)-(45) for the value function of the arrival chain, and v(k,1|z) = 1 + v(k+1,0|z) (corrected: ρ and π sum over k = 0, …, K)
-- statement:
--   For a platform satisfying the standing assumptions and $z\in\{0,1\}$, the value function $v(\cdot|z)$ of the arrival chain (reward $g(k,y)=y$) satisfies
--   $$v(K,0|z)-v(K-1,0|z)=-\frac{\lambda\rho_z}{\tau(K)}\ (43),\qquad v(1,0|z)-v(0,0|z)=\frac{\rho_z-p_z(0)}{p_z(0)}\ (45),$$
--   $$v(k+1,0|z)-v(k,0|z)=\frac{\rho_z-p_z(k)}{p_z(k)}+\frac{\tau(k)}{\lambda p_z(k)}\big(v(k,0|z)-v(k-1,0|z)\big)\quad(0<k<K)\ (44),$$
--   and $v(k,1|z)=1+v(k+1,0|z)$ for every $k<K$.
--
--   Differences from the source:
--   - encoding: customer types γ with rates λ_γ and booking probabilities p_{γ,z}(k) → the aggregate rate λ and p_z(k) = λ⁻¹ Σ_γ λ_γ p_{γ,z}(k) are the data of the platform; Assumption 3.1 is imposed on p_0, p_1; reason: only λ and p_z enter the model (p. 10-11); every typed model gives such p_z satisfying Assumption 3.1, and any p_z is the one-type model
--   - reading: K homogeneous listings; Assumption 3.1 p(0) > ⋯ > p(K−1) > p(K) = 0 → 1 ≤ K; reason: the chain p(0) > ⋯ > p(K−1) presupposes at least one listing
--   - encoding: p_z(k) a booking probability → p_z(k) ≤ 1 stated in BookingAssumption (nonnegativity follows from Assumption 3.1); reason: p_z(k) is a probability; excludes nothing
--   - reading: Assumption 3.2: 0 < τ(k) ≤ τ(k+1) for k = 1, …, K−1 → τ(0) = 0, τ(k) > 0 for every k ≥ 1, τ nondecreasing on {0,…,K}; reason: τ(0) = 0 is stated on p. 59; τ(K) > 0 for K = 1 because τ(k) is the parameter of an exponential holding time (p. 10)
--   - encoding: π the unique distribution with πQ = 0 (p. 10) → ctmcStationary: the unique solution of πQ = 0, Σ_k π(k) = 1 (value 0 if not unique); reason: the solution is unique under the standing assumptions (irreducible finite birth-death chain), so the default value is never reached
--   - correction: ρ = Σ_{k=1}^{K} π(k)p(k) (2) and the normalization Σ_{k=1}^{K} π(k) = 1 (p. 10-11) → sums over the state space k = 0, …, K; reason: typo: the state space is {0,…,K}; ρ_z = Σ_k π_z(k)p_z(k) on p. 12 and Σ_{k=0}^{K−1} λp_1(k)π_1(k) in the proof of Proposition 3.1 (p. 59) include k = 0
--   - generalization: "Fix K": the K-th system of the scaled family of Theorem 5.3 (λ^{(K)}, τ^{(K)}, p_z^{(K)}) → every platform satisfying the standing assumptions (λ, τ, p_z); reason: the identities use only the platform structure; each K-th system is such a platform (Theorem 5.3, first clause), so the statement specializes to the source's
--   - encoding: v(x|z) = Σ_{t≥1} E[g(X_t, Z_t) − ρ_z | X_1 = x] (39) → the fundamental-matrix solution (I − P_z + Φ_z)⁻¹(g − ρ_z e); reason: p. 52: this solution of Poisson's equation has Σ φ_z v = 0, as (39) does; it is the form the paper computes
--   - encoding: arrival-chain kernel P((k,0),(k',y')|z) with the first product 'interpreted as zero if k' = k' (proof, p. 57) → M(k + y, k') with the empty product equal to 1; reason: typo: k' = k means no departure before the next arrival, probability λ/(λ + τ(k)); with 0 the rows would not sum to 1
--   - encoding: the state (K,1) (unreachable) → its row is that of (K,0); reason: p_z(K) = 0, so (K,1) has probability 0; v on the other states does not depend on this row, and the identities do not involve v(K,1|z)
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Lemma A.1, p. 56

import Mathlib
import Definitions.hex_49.hex_a3.Def_InterferenceDecision_CramerRao

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Lemma A.1** (arXiv:2410.06580v4, Lemma A.1, p. 56). The value function `v(·|z)` of the arrival
chain of a platform satisfies
`v(K, 0|z) − v(K − 1, 0|z) = −λρ_z / τ(K)` (43);
`v(k + 1, 0|z) − v(k, 0|z) = (ρ_z − p_z(k))/p_z(k) + (τ(k)/(λ p_z(k)))(v(k, 0|z) − v(k − 1, 0|z))`
for `0 < k < K` (44); `v(1, 0|z) − v(0, 0|z) = (ρ_z − p_z(0))/p_z(0)` (45); and
`v(k, 1|z) = 1 + v(k + 1, 0|z)` for every `k < K`. -/
theorem lemma_A_1 {K : ℕ} (P : Platform K) (hP : P.Valid) (z : Bool) :
    P.vAt z K false - P.vAt z (K - 1) false = -(P.lam * P.rho z) / P.tau (stateOf K K) ∧
    (∀ k : ℕ, 0 < k → k < K →
      P.vAt z (k + 1) false - P.vAt z k false =
        (P.rho z - P.p z (stateOf K k)) / P.p z (stateOf K k) +
          P.tau (stateOf K k) / (P.lam * P.p z (stateOf K k)) *
            (P.vAt z k false - P.vAt z (k - 1) false)) ∧
    P.vAt z 1 false - P.vAt z 0 false = (P.rho z - P.p z (stateOf K 0)) / P.p z (stateOf K 0) ∧
    ∀ k : ℕ, k < K → P.vAt z k true = 1 + P.vAt z (k + 1) false := by sorry

end InterferenceDecision

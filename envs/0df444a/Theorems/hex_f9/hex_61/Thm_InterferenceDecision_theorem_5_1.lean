-- Prove2me | Theorems.hex_f9.hex_61.Thm_InterferenceDecision_theorem_5_1
-- name    : InterferenceDecision.theorem_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:21.864487+00:00
-- url     : https://prove2.me/theorems/f9612d7f-3d52-5d11-9d2c-c1f894750396
-- title:
--   Theorem 5.1 — finite-sample bias: strictly positive ⇒ E[ĜTE_N|Z] > GTE > 0, strictly negative ⇒ reversed, so |E[ĜTE_N|N₀,N₁ > 0]| > |GTE| (corrected: ρ and π sum over k = 0, …, K)
-- statement:
--   For the platform under the standing assumptions, with the first customer seeing $\nu_1=\pi_0$ (Assumption 5.1):
--   1. if the treatment is strictly positive, then $E[\widehat{GTE}_N\mid Z]>GTE>0$ for every $N$ and every $Z\in\{0,1\}^N$ with $N_0>0$, $N_1>0$; and, for $Z_i$ i.i.d. Bernoulli($a$) with $0<a<1$ and $N\ge2$, $E[\widehat{GTE}_N\mid N_0>0,N_1>0]>GTE>0$;
--   2. if the treatment is strictly negative, these inequalities are reversed: $E[\widehat{GTE}_N\mid Z]<GTE<0$ and $E[\widehat{GTE}_N\mid N_0>0,N_1>0]<GTE<0$;
--   3. hence for every strictly sign-consistent treatment, $0<a<1$ and $N\ge2$, $|E[\widehat{GTE}_N\mid N_0>0,N_1>0]|>|GTE|$.
--
--   Differences from the source:
--   - encoding: customer types γ with rates λ_γ and booking probabilities p_{γ,z}(k) → the aggregate rate λ and p_z(k) = λ⁻¹ Σ_γ λ_γ p_{γ,z}(k) are the data of the platform; Assumption 3.1 is imposed on p_0, p_1; reason: only λ and p_z enter the model (p. 10-11); every typed model gives such p_z satisfying Assumption 3.1, and any p_z is the one-type model
--   - reading: K homogeneous listings; Assumption 3.1 p(0) > ⋯ > p(K−1) > p(K) = 0 → 1 ≤ K; reason: the chain p(0) > ⋯ > p(K−1) presupposes at least one listing
--   - encoding: p_z(k) a booking probability → p_z(k) ≤ 1 stated in BookingAssumption (nonnegativity follows from Assumption 3.1); reason: p_z(k) is a probability; excludes nothing
--   - reading: Assumption 3.2: 0 < τ(k) ≤ τ(k+1) for k = 1, …, K−1 → τ(0) = 0, τ(k) > 0 for every k ≥ 1, τ nondecreasing on {0,…,K}; reason: τ(0) = 0 is stated on p. 59; τ(K) > 0 for K = 1 because τ(k) is the parameter of an exponential holding time (p. 10)
--   - encoding: π the unique distribution with πQ = 0 (p. 10) → ctmcStationary: the unique solution of πQ = 0, Σ_k π(k) = 1 (value 0 if not unique); reason: the solution is unique under the standing assumptions (irreducible finite birth-death chain), so the default value is never reached
--   - correction: ρ = Σ_{k=1}^{K} π(k)p(k) (2) and the normalization Σ_{k=1}^{K} π(k) = 1 (p. 10-11) → sums over the state space k = 0, …, K; reason: typo: the state space is {0,…,K}; ρ_z = Σ_k π_z(k)p_z(k) on p. 12 and Σ_{k=0}^{K−1} λp_1(k)π_1(k) in the proof of Proposition 3.1 (p. 59) include k = 0
--   - encoding: the continuous-time platform (Poisson arrivals, exponential holding times) observed through the first N customers → the law of (X_i, Z_i, Y_i)_{i≤N}: X_1 ∼ ν₁, Y_i ∼ Bernoulli(p_{Z_i}(X_i)), X_{i+1} ∼ M(X_i + Y_i, ·) with M = λ(λI − D)⁻¹ written as an explicit product; reason: this is the paper's own characterization (48)-(50) (p. 62-64); every statistic of the theorem is a function of (Z_i, Y_i)_{i≤N}
--   - encoding: E[ĜTE_N | Z] → the expectation of ĜTE_N(Z, Y) under the law of (X_i, Y_i)_{i≤N} for the deterministic assignment Z (pathWeight); reason: conditioning on Z = ζ in the experiment is the experiment with fixed assignment ζ
--   - encoding: E[ĜTE_N | N_0 > 0, N_1 > 0] with Bernoulli(a) assignments → stated for 0 < a < 1 and N ≥ 2; reason: the event {N_0 > 0, N_1 > 0} has positive probability iff 0 < a < 1 and N ≥ 2; outside, the conditional expectation is undefined
--   - reading: "If the treatment is strictly negative, these inequalities are reversed" → Assumption 5.1 (ν₁ = π₀) is kept for the strictly negative case; reason: as printed: the assumption is imposed before the theorem
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Theorem 5.1, p. 26

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Theorem 5.1** (arXiv:2410.06580v4, Theorem 5.1, p. 26). Suppose the treatment is strictly
positive (Definition 3.1) and Assumption 5.1 holds (`ν₁ = π₀`). For all `Z` with `N₀ > 0` and `N₁ > 0`,
`E[ĜTE_N | Z] > GTE > 0`. In particular `E[ĜTE_N | N₀ > 0, N₁ > 0] > GTE > 0` (`Z_i` i.i.d.
Bernoulli(`a`), `0 < a < 1`, `N ≥ 2`, so that the event has positive probability). If the treatment
is strictly negative, these inequalities are reversed. Thus for any strictly sign-consistent
intervention, `|E[ĜTE_N | N₀ > 0, N₁ > 0]| > |GTE|`. -/
theorem theorem_5_1 {K : ℕ} (P : Platform K) (hP : P.Valid) :
    (P.StrictlyPositive →
      (∀ (N : ℕ) (Z : Fin N → Bool), 0 < nCtrl Z → 0 < nTreat Z →
        P.GTE < P.condExpGTE (P.piZ false) Z ∧ 0 < P.GTE) ∧
      (∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, 2 ≤ N →
        P.GTE < condExpOf (P.expWeight a (P.piZ false) N) (fun ω : Platform.ExpOutcome K N => 0 < nCtrl ω.2.1 ∧ 0 < nTreat ω.2.1) (fun ω => ExpGTE ω) ∧
          0 < P.GTE)) ∧
    (P.StrictlyNegative →
      (∀ (N : ℕ) (Z : Fin N → Bool), 0 < nCtrl Z → 0 < nTreat Z →
        P.condExpGTE (P.piZ false) Z < P.GTE ∧ P.GTE < 0) ∧
      (∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, 2 ≤ N →
        condExpOf (P.expWeight a (P.piZ false) N) (fun ω : Platform.ExpOutcome K N => 0 < nCtrl ω.2.1 ∧ 0 < nTreat ω.2.1) (fun ω => ExpGTE ω) < P.GTE ∧
          P.GTE < 0)) ∧
    (P.StrictlySignConsistent →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, 2 ≤ N →
        |P.GTE| < |condExpOf (P.expWeight a (P.piZ false) N) (fun ω : Platform.ExpOutcome K N => 0 < nCtrl ω.2.1 ∧ 0 < nTreat ω.2.1) (fun ω => ExpGTE ω)|) := by sorry

end InterferenceDecision

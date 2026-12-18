-- Prove2me | Theorems.hex_fa.hex_c6.Thm_PriorAgnosticIC_lemma_5_1
-- name    : PriorAgnosticIC.lemma_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:04.563612+00:00
-- url     : https://prove2.me/theorems/fac6b512-b59d-5746-a14c-e66963973c6b
-- title:
--   Lemma 5.1 — approximate incentive compatibility is preserved under mixtures of an agent's temporal beliefs
-- statement:
--   Fix an algorithm and an agent $i$ with reward belief $\mathcal P$ (and reward model). If, with all other agents compliant, compliance is an $\epsilon$-best response for agent $i$ under each temporal belief $\mathcal D_k$, $k\in[m]$, then it is also under every mixture $\bar{\mathcal D}=\sum_k\lambda_k\mathcal D_k$ with nonnegative weights summing to 1, with the same $\epsilon$.
--
--   Differences from the source:
--   - reading: A implements an IC ε-BNE for the instance where agent i has belief D^i_k (other agents unchanged) → agent i's ε-IC condition at the compliant profile under (P, κ, D_k); reason: only agent i's condition depends on her temporal belief; the other agents' conditions are unchanged between the instances (Remark 3.1)
--   - encoding: mixture weights λ = {λ_k} → w : Fin m → ℝ, w_k ≥ 0, Σ w_k = 1; reason: Lean name; λ is reserved syntax
--   - encoding: given µ, the reward of a on day t is drawn independently each day from a distribution with mean µ_{t,a} → the agent's reward model is a Markov kernel κ sending µ ∈ ([0,1]^A)^T to a product over rounds of laws on [0,1]^A with means µ_t (any such laws); reason: the paper fixes only the means; the kernel quantifies over every choice of laws, measurable in µ so that the expectation over µ ∼ P is defined
--   - encoding: a randomized recommendation algorithm with bandit feedback → behavioural conditionals prob t (past recommendations) (past observed rewards) : a probability vector on A, measurable in the observed rewards; reason: every randomized algorithm induces such conditionals against rewards fixed in advance; measurability makes the expectations over random rewards defined
--   - encoding: rounds t ∈ [T] = {1, …, T} → rounds t : Fin T = {0, …, T−1}; reason: index shift; only differences |t − s| and the order enter
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Lemma 5.1, pp. 18-19 (PDF 18-19)

import Mathlib
import Definitions.hex_e5.hex_ec.Def_PriorAgnosticIC_IsTemporalBelief
import Definitions.hex_c4.hex_76.Def_PriorAgnosticIC_IsRewardModel
import Definitions.hex_d8.hex_4d.Def_PriorAgnosticIC_IsApproxICAgent

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace PriorAgnosticIC

/-- **Lemma 5.1 (mixtures of temporal beliefs).** Fix an algorithm and an agent with reward
belief `P` and reward model `κ`. If compliance is an `ε`-best response for the agent (other agents
compliant) under each temporal belief `D_k`, `k ∈ [m]`, then it is under every mixture
`D̄ = Σ_k λ_k D_k` with `λ_k ≥ 0`, `Σ_k λ_k = 1` (same `ε`).

arXiv:2602.20465v1, Lemma 5.1, pp. 18-19 (PDF 18-19). -/
theorem lemma_5_1 {A : Type*} [Fintype A] [DecidableEq A] {T m : ℕ} (alg : BanditAlg A)
    (P : Measure (Fin T → A → ℝ)) (κ : Kernel (Fin T → A → ℝ) (Fin T → A → ℝ))
    (hP : IsRewardBelief P) (hκ : IsRewardModel κ)
    (Dk : Fin m → Fin T → ℝ) (hDk : ∀ k, IsTemporalBelief (Dk k))
    (w : Fin m → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) (ε : ℝ)
    (hIC : ∀ k, IsApproxICAgent alg P κ (Dk k) ε) :
    IsApproxICAgent alg P κ (fun t => ∑ k, w k * Dk k t) ε := by sorry

end PriorAgnosticIC

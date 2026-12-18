-- Prove2me | Theorems.hex_e1.hex_a6.Thm_SelDisclosure_claim_24
-- name    : SelDisclosure.claim_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:07.931209+00:00
-- url     : https://prove2.me/theorems/e1a6f54f-6d18-5256-bed4-ac2f42f31ba3
-- title:
--   Claim 24 — the imitation outcome is the receiver's optimal pure-commitment outcome
-- statement:
--   **Claim 24.** The imitation equilibrium outcome is the optimal outcome for the receiver under commitment to pure strategies: the direct mechanism $t\mapsto u_{\sigma^*}(t)$ is incentive compatible, and every incentive-compatible direct pure-strategy mechanism $a$ ($t\subseteq t'\Rightarrow a(t')\ge a(t)$) gives the receiver an ex-ante expected utility $\mathbb E_q[u_r(a(t),\theta)]$ no larger than that of $u_{\sigma^*}$.
--
--   Differences from the source:
--   - encoding: optimal outcome under commitment to pure strategies → the outcome is an IC direct mechanism and maximizes E_q[u_r(a(t), θ)] over all IC direct mechanisms a; reason: the revelation principle invoked on PDF 42 reduces pure-strategy commitment to IC direct mechanisms
--   - encoding: the receiver's payoff E_{a,θ}[u_r(a)] with u_r single-peaked at the posterior mean → `eqReceiverPayoff`: ∫ u_r(E_{β(·|m)}[θ], θ) d(q ⊗ σ), with `IsReceiverUtility G ur` (differentiable, strictly single-peaked expected utility); reason: the receiver best-responds with the posterior mean; u_r is a parameter satisfying the standing assumption (pp. 4–5), not only squared loss
--   - encoding: the imitation equilibrium σ* (essentially unique, Theorem 3) → every imitation equilibrium `(σ, β)` of the game (`IsImitationEq`); reason: the statement depends only on the outcome, which is the same for all imitation equilibria; quantifying over all of them adds no case
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Claim 24, p. 41 (PDF 42)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_0b.hex_fe.Def_SelDisclosure_IsReceiverUtility
import Definitions.hex_43.hex_3e.Def_SelDisclosure_eqReceiverPayoff
import Definitions.hex_55.hex_13.Def_SelDisclosure_IsICMechanism

open MeasureTheory ProbabilityTheory Filter Topology

namespace SelDisclosure

/-- **Claim 24** (Gao, arXiv:2204.07191v3, Claim 24, p. 41 (PDF 42), with the revelation
principle and (IC) stated there). The imitation equilibrium outcome is the receiver's optimal
outcome under commitment to pure strategies: the direct mechanism `t ↦ u_σ*(t)` is incentive
compatible, and every incentive-compatible direct mechanism `a` (`t ⊆ t' ⇒ a(t) ≤ a(t')`) gives
the receiver at most the ex-ante expected utility `E_q[u_r(u_σ*(t), θ)]`. -/
theorem claim_24 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (ur : ℝ → ℝ → ℝ) (hur : IsReceiverUtility G ur)
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq G σ β) :
    IsICMechanism G (fun t => outcomeAt G β (dataset G t)) ∧
    ∀ a : ℝ × Fin J → ℝ, IsICMechanism G a →
      mechValue G ur a ≤ mechValue G ur (fun t => outcomeAt G β (dataset G t)) := by sorry

end SelDisclosure

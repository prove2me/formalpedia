-- Prove2me | Theorems.hex_e2.hex_b4.Thm_RobustTechReg_proposition_6
-- name    : RobustTechReg.proposition_6
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:59.665548+00:00
-- url     : https://prove2.me/theorems/e2b47cfc-9e3a-5c70-8344-979d053f8e26
-- title:
--   Proposition 6 (Robust regulation with revenue motives) — $\varphi^R$ is learning-robust (corrected: revenue weight $\lambda$)
-- statement:
--   **Proposition 6 (Robust regulation with revenue motives).** With principal payoff $V(\mu_\ell,\ell)+\lambda\varphi_\ell$, $\lambda>0$, and a known $U\in\mathcal U$, the revenue sandbox $\varphi^R$ solves $\sup_{\varphi\in\Phi}\inf_{\mathcal F}E[V(\mu_{\ell^*},\ell^*(\varphi,\mathcal F,U))+\lambda\varphi_{\ell^*}]$.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - correction: the display maximizes E[V + φ_{ℓ*}] → E[V + λ·φ_{ℓ*}] for every λ > 0; reason: the principal's payoff and φ^R are defined with λ (p. OA-19) and the proof uses λ·φ; the display is the case λ = 1, which the statement contains
--   - reading: the participation stage of §2.5 → the agent participates when (O) is worth at least U(µ₀, 0); otherwise payoff 0; reason: the proof's participation constraint compares with U(µ₀, 0)
--   - reading: "ℓ_R solves sup E[V + λU]" → ℓ_R the largest solution; reason: the selection convention for ℓ̄ (largest solution)
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Proposition 6, p. 20

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_83.hex_9c.Def_RobustTechReg_revenueSandbox

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Proposition 6 (Robust regulation with revenue motives)** (arXiv:2408.17398v2, Online Appendix
Proposition 6, p. OA-20; corrected: revenue weight `λ`). With principal payoff `V(µ_ℓ,ℓ) + λ·φ_ℓ`,
`λ > 0`, and a known `U ∈ 𝓤`, the revenue sandbox `φ^R` solves
`sup_{φ ∈ Φ} inf_{F ∈ 𝓕} E[V(µ_{ℓ*}, ℓ*(φ,F,U)) + λ·φ_{ℓ*}]`.

**Formalization Note** The display prints `V + φ`; the principal's payoff and `φ^R` are defined with
`V + λ·φ` on p. OA-19 and the proof uses `λ·φ`, so the display is the case `λ = 1` of the statement.
`ℓ_R` is the largest `G`-stopping level maximizing `E[V + λ·U]`. The agent participates when (O) is
worth at least `U(µ₀, 0)`, the payoff of not developing, which is the participation constraint of the
proof. -/
theorem proposition_6 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v)
    (lam : ℝ) (hlam : 0 < lam) (ℓR : Ω → L.Lvl) (hℓR : IsRevBoundary S u lam ℓR) :
    SolvesRevL S u lam (revenueSandbox S u ℓR) := by sorry

end RobustTechReg

-- Prove2me | Theorems.hex_fc.hex_cd.Thm_RobustTechReg_proposition_9
-- name    : RobustTechReg.proposition_9
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:40.101665+00:00
-- url     : https://prove2.me/theorems/fccd4502-8117-515f-94f8-7fcb1a310595
-- title:
--   Proposition 9 — robustness and the limit-with-option or floor-quota characterization under adversarial selection (corrected)
-- statement:
--   **Proposition 9.** $\varphi^*$ is learning-robust and dually-robust under adversarial selection of optimal stopping levels (solves (L-ADV) and (D-ADV)). A mechanism $\varphi\in\Phi$ solves (D-ADV) if and only if it is a limit-with-option mechanism induced by $\bar\ell$ or is equivalent to the exceptional floor quota.
--
--   Differences from the source:
--   - reading: the probability space Ω is abstract but "sufficiently rich" (Appendix A.1) → Setting.rich: a uniform random variable independent of θ and of the principal's information G_L; reason: the constructions of agent learning processes in the proofs (e.g. Lemmas 3–5, Theorem 2) need extra randomness; an independent uniform variable generates every such extension
--   - encoding: the right-continuous posterior martingale µ_l = E[θ|F_l] evaluated at a stopping level ℓ → belief = E[θ | F_ℓ] for the stopped σ-algebra F_ℓ; reason: optional sampling for the right-continuous posterior martingale; the two agree a.s.
--   - reading: expectations E[U(µ_ℓ,ℓ) − φ_ℓ] of extended-real payoffs (not defined in the paper) → E[X⁺] − E[X⁻] if E[X⁻] < ∞, and −∞ otherwise; reason: a level prohibited by a +∞ tax with positive probability gives the agent −∞
--   - encoding: ℓ*(φ,F,U), the largest solution of (O), exists (Online Appendix VI.1) → a choice of the a.s.-unique largest solution; payoff 0 (no development) if none exists; reason: the fallback is never used when the existence claim of Online Appendix VI.1 holds
--   - reading: "increasing convex g" (Assumption 1) → strictly increasing convex g; reason: "increasing" read as strictly increasing; the constructed preferences of the proofs (U = εV, piecewise-linear g) are strictly increasing, and l*_{g∘V}(1) = L needs it
--   - reading: the agent first decides whether to participate (§2.5) → the payoff E[V(µ_ℓ*, ℓ*(φ,F,U))] at the largest solution of (O), as displayed in (L), (D) and the dominance criterion; reason: the displayed objectives contain no participation stage; it enters only the revenue extension (Proposition 6)
--   - reading: conditions (i)–(ii) on the state laws P_θ of the principal's signal → imposed when 0 < µ_{0−} < 1, with (ii) for levels l' > l of L in place of l + ε and log Λ < −M written Λ < e^{−M}; reason: P_θ = P(·|θ) is determined by P only when both states have positive probability; for a discrete L the later levels play the role of l + ε
--   - reading: "to ease exposition, we will assume ℓ̄ is the unique solution" (§3, p. 16) → hypothesis UniquePrincipalOpt S; reason: the standing assumption of §3, used in the proof of this result
--   - correction: "φ is dually-robust if and only if it is a limit with option mechanism induced by ℓ̄" → φ solves (D-ADV) iff it is limit-with-option or equivalent to the exceptional floor quota; reason: Proposition 9 extends Proposition 1, and the paper itself (p. 55) identifies exactly that quota equivalence class as the floor-robust exception; retaining it preserves the full mechanism domain
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix, Proposition 9, p. 26

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_1c.hex_cd.Def_RobustTechReg_SolvesDAdv

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

/-- **Proposition 9** (arXiv:2408.17398v2, Online Appendix Proposition 9, p. OA-26; corrected by
the floor-quota exception). The adaptive sandbox `φ*` is learning-robust and
dually-robust under adversarial selection of optimal stopping levels (it solves (L-ADV) and
(D-ADV)). An adaptive mechanism `φ` is dually-robust under adversarial selection iff it is a limit
with option mechanism induced by `ℓ̄` (the "only if" direction for `φ > −∞` at all `G`-stopping
levels), apart from the exceptional floor-quota equivalence class.

**Formalization Note** As for Proposition 1, Appendix A.4 identifies and then sets aside the unique
floor-quota equivalence class. Retaining it as a second branch repairs the printed iff without
narrowing the mechanism domain. -/
theorem proposition_9 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar)
    (huniq : UniquePrincipalOpt S) :
    (∀ u ∈ AgentPrefs M.v, SolvesLAdv S u (sandbox ℓbar)) ∧ SolvesDAdv S (sandbox ℓbar) ∧
      ∀ φ, InPhi S φ →
        (SolvesDAdv S φ ↔ IsLimitWithOption S φ ℓbar ∨ IsFloorQuota S φ ℓbar) := by sorry

end RobustTechReg

-- Prove2me | Theorems.hex_e6.hex_4d.Thm_RobustTechReg_corollary1_finite_v2
-- name    : RobustTechReg.corollary1_finite_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:48:11.568678+00:00
-- url     : https://prove2.me/theorems/e64d6cf8-7786-55bb-ac87-2227511f4561
-- title:
--   Corollary 1 (finite $\mathcal L$): hard limit $\ell^*(\varphi,\mathcal F,U)\le\bar\ell$
-- statement:
--   **Corollary 1 (hard limit, finite technology space).** Let $\mathcal L$ be a finite technology space, let $\bar\ell$ be the largest solution of the principal's direct experimentation problem $\sup_{\ell}\mathbb E[V(\mu_\ell,\ell)]$ over $\mathcal G$-stopping levels, and assume this solution is a.s. unique. Suppose both states have positive prior probability, $0<\mu_{0-}<1$. Let $\varphi$ be a dually-robust adaptive mechanism ($\varphi\in\Phi^*$, with $\Phi$ the class of adaptive mechanisms for which the agent's problem (O) always has a largest solution) that gives no infinite subsidy: $\varphi_s>-\infty$ a.s. at every $\mathcal G$-stopping level $s$. Then:
--
--   1. **Pathwise limit.** Almost surely, $\varphi_l=+\infty$ for every level $l>\bar\ell$:
--   $$\mathbb P\bigl(\varphi_l=+\infty\ \text{ for all } l\in\mathcal L \text{ with } l>\bar\ell\bigr)=1.$$
--   2. **The agent never develops past $\bar\ell$.** For every agent learning process $\mathcal F$ (finer than the principal's $\mathcal G$) and every agent preference $U\in\mathcal U$, the agent's largest optimal stopping level satisfies
--   $$\ell^*(\varphi,\mathcal F,U)\le\bar\ell\quad\text{almost surely.}$$
--
--   This is the hard-limit half of the paper's characterization of dually-robust mechanisms (Proposition 1), and the second claim is exactly Corollary 1. Together with the option property it is what Lemma 8 and Theorems 2 and 3 use to compare a dually-robust mechanism with the adaptive sandbox $\varphi^*$.
--
--   **Formalization Note** The source derives Corollary 1 from Lemma 4 (limit at $\mathcal G$-stopping levels) and a début $\hat\ell=\inf\{l>\bar\ell:\varphi_l<\infty\}\wedge L$, which is not $\mathcal G$-adapted in general, and Lemma 4 is stated only for the agent with no extra information. This statement restricts to a finite $\mathcal L$, where the pathwise claim follows from the limit at each constant level $\max(\bar\ell,l)$. The hypotheses $0<\mu_{0-}<1$, no infinite subsidy, and a.s. uniqueness of $\bar\ell$ are the standing assumptions under which the paper's appendix argues.
-- source:
--   Koh and Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, https://arxiv.org/abs/2408.17398, Appendix A.4: Lemma 4 (pp. 55-57) and Corollary 1 (p. 58); hard limit of Proposition 1 (Section 3.2)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

theorem corollary1_finite_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1)
    (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ) (hninf : NoInfSubsidy S φ) :
    (∀ᵐ ω ∂M.P, ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤) ∧
      ∀ (F : Learning S) (u : StatePayoff), u ∈ AgentPrefs M.v →
        ∀ᵐ ω ∂M.P, lstar S F u φ ω ≤ ℓbar ω := by sorry

end RobustTechReg

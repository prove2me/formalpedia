-- Prove2me | Theorems.hex_ea.hex_01.Thm_RobustTechReg_theorem2_undominated_finite_all_v2
-- name    : RobustTechReg.theorem2_undominated_finite_all_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:11:43.302278+00:00
-- url     : https://prove2.me/theorems/ea0138d4-c887-5d72-ad72-1c131a3cd00a
-- title:
--   Theorem 2 (first part, finite $L$, any $\bar\ell$): the sandbox is undominated
-- statement:
--   First half of Theorem 2 for a finite technology space, among mechanisms without infinite subsidies, with no assumption on the position of $\bar\ell$.
--
--   Let $L$ be finite, let both states have positive prior probability ($0<p<1$), and let $\bar\ell$ be the a.s. unique solution of the principal's direct-experimentation problem. Then no adaptive mechanism $\varphi\in\Phi$ with $\varphi_s>-\infty$ for every stopping level $s$ dominates the adaptive sandbox $\varphi^*$. That is, there is no such $\varphi$ with
--
--   $$
--   \mathbb E\big[V(\mu_{\ell^*(\varphi^*,F,U)},\ell^*(\varphi^*,F,U))\big]\le\mathbb E\big[V(\mu_{\ell^*(\varphi,F,U)},\ell^*(\varphi,F,U))\big]\quad\text{for all }(F,U)
--   $$
--
--   and strict inequality for some $(F,U)$.
--
--   This extends [the version with $\bar\ell\neq\max L$](p2m:theorem/7b1c2ba7-7de0-51da-a9dd-d55a76546b3f) (Theorem 2, Step 2 of the proof, pp. 65–67) to the case $\bar\ell=\max L$ a.s. In that case a dominating mechanism either has a finite transfer at $\bar\ell$, and the same argument applies, or it is $+\infty$ at every level on an event of positive probability. In the latter case the agent always develops the largest level, so $\varphi$ yields exactly the direct-experimentation payoff, which $\varphi^*$ always matches or improves.
--
--   **Formalization Note** Dominance is `Dominates`, and $\Phi$ is `InPhi_v2`; `NoInfSubsidy` excludes $\varphi=-\infty$.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Theorem 2 (p. 21), proof Step 2 in Appendix A.5 (pp. 65-67)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem2_undominated_finite_all_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) :
    ¬ ∃ φ, InPhi_v2 S φ ∧ NoInfSubsidy S φ ∧ Dominates S φ (sandbox ℓbar) := by sorry
end RobustTechReg

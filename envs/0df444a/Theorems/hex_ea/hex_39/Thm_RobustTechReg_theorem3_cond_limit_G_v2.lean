-- Prove2me | Theorems.hex_ea.hex_39.Thm_RobustTechReg_theorem3_cond_limit_G_v2
-- name    : RobustTechReg.theorem3_cond_limit_G_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:46:52.365379+00:00
-- url     : https://prove2.me/theorems/ea394cfa-7e4f-595c-ad1d-1fe9ee10ca57
-- title:
--   Time-consistency: a conditionally dominating deviation imposes the limit $\bar\ell$ (conditional Lemma 4)
-- statement:
--   This is the conditional analogue of Lemma 4 (necessity of the hard limit), used in the proof that the adaptive sandbox is time-consistent (Theorem 3).
--
--   Let $L$ be finite and let both states have positive prior probability, in the sense $\mu_{0-}>0$. Assume the principal's optimal stopping problem has an a.s. unique solution, whose largest version is $\bar\ell$, and let $\varphi^*=\varphi^*(\bar\ell)$ be the sandbox. Let $h$ be a $\mathcal G$-stopping level and let $\varphi'$ be an adaptive mechanism with the following properties:
--
--   1. $\varphi'\in\Phi$;
--   2. its continuation problems are well posed;
--   3. it gives no infinite subsidy, i.e. $\varphi'_s>-\infty$ a.s. for every $\mathcal G$-stopping level $s$.
--
--   **Continuation case.** Suppose $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the continuation event $\{\ell^*(\varphi^*)>h\}$. Then for every $\mathcal G$-stopping level $s$ and every $\mathcal G_{\bar\ell}$-measurable event $A\subseteq\{h<\bar\ell<s\}$ with $P(A)>0$,
--   $$
--   E\big[(\varphi'_s)^+\,\mathbf 1_A\big]=+\infty .
--   $$
--
--   **Stopping case.** The same conclusion holds for events $A\subseteq\{h=\bar\ell<s\}$ when $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the stopping event $\{\ell^*(\varphi^*)=h\}$.
--
--   In words, conditionally on the principal's information at $\bar\ell$, the deviation must make developing technology beyond the direct-experimentation level infinitely costly, at least along the principal's stopping levels. This is the first half of the hard limit $\varphi'_l=+\infty$ for $l>\bar\ell$ that a conditionally dominating deviation must impose. It parallels the unconditional Lemma 4.
--
--   **Formalization Note** The conditional dominance hypotheses are `CondWeakDom S (sandbox ℓbar) φ h (contEvent …)` and `CondWeakDom S (sandbox ℓbar) φ h (stopEvent …)`. The expectation of the positive part is the lower Lebesgue integral of `(φ (s ω) ω).toENNReal` over `A`.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3), Case A, pp. 68-69 (the argument of Step 2 of Theorem 2 / Lemma 4, pp. 55-57, applied after level l0); Lemma 9 (p. 69)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cond_limit_G_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hprior : 0 < M.prior) (h : Ω → L.Lvl) (hh : IsStopLevel S.G h)
    (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ) (hwp : ContWellPosed S φ)
    (hninf : NoInfSubsidy S φ) :
    (CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h) →
      ∀ s : Ω → L.Lvl, IsStopLevel S.G s → ∀ A : Set Ω, MeasurableSet[stopSigma S.G ℓbar] A →
        (∀ ω ∈ A, h ω < ℓbar ω ∧ ℓbar ω < s ω) → M.P A ≠ 0 →
          ∫⁻ ω in A, (φ (s ω) ω).toENNReal ∂M.P = ⊤) ∧
    (CondWeakDom S (sandbox ℓbar) φ h (stopEvent S (sandbox ℓbar) h) →
      ∀ s : Ω → L.Lvl, IsStopLevel S.G s → ∀ A : Set Ω, MeasurableSet[stopSigma S.G ℓbar] A →
        (∀ ω ∈ A, h ω = ℓbar ω ∧ ℓbar ω < s ω) → M.P A ≠ 0 →
          ∫⁻ ω in A, (φ (s ω) ω).toENNReal ∂M.P = ⊤)
 := by sorry
end RobustTechReg

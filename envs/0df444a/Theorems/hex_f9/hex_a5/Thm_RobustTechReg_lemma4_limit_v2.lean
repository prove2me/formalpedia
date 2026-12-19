-- Prove2me | Theorems.hex_f9.hex_a5.Thm_RobustTechReg_lemma4_limit_v2
-- name    : RobustTechReg.lemma4_limit_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:56:53.697816+00:00
-- url     : https://prove2.me/theorems/f9a540c1-bee1-5a64-9976-0fa7e33bf231
-- title:
--   Lemma 4: a dually-robust mechanism makes foreseeable continuation beyond $\bar\ell$ infinitely costly
-- statement:
--   This is Lemma 4 (necessity of the limit) of the paper.
--
--   Let $\bar\ell$ be the principal's direct-experimentation level: the largest solution of $\sup_\ell\mathbb E[V(\mu_\ell,\ell)]$ over $\mathcal G$-stopping levels. Assume this solution is almost surely unique and the prior satisfies $\mu_{0-}=P(\theta=1)>0$. Let $\varphi\in\Phi$ be dually robust (it solves (D)) and grant no infinite subsidy ($\varphi_s>-\infty$ a.s. for every $\mathcal G$-stopping level $s$). Then for every $\mathcal G$-stopping level $s$,
--
--   $$
--   \mathbb E\big[\varphi_s\mid\mathcal G_{\bar\ell}\big]=+\infty\quad\text{almost surely on }\{s>\bar\ell\}.
--   $$
--
--   Equivalently: for every event $A\in\mathcal G_{\bar\ell}$ with $A\subseteq\{s>\bar\ell\}$ and $P(A)>0$,
--
--   $$
--   \mathbb E\big[\varphi_s^+\,\mathbf 1_A\big]=+\infty .
--   $$
--
--   In words, a dually-robust mechanism must make every continuation beyond the hard limit $\bar\ell$ that the principal can foresee at $\bar\ell$ prohibitively costly in expectation. This is the first step towards the limit part of Proposition 1 (dually-robust mechanisms are limit-with-option mechanisms). It is used in the proofs of Theorems 2 and 3.
--
--   **Formalization Note** The conditional statement is written in its equivalent integral form over $\mathcal G_{\bar\ell}$-events: `stopSigma S.G ℓbar` is $\mathcal G_{\bar\ell}$, and `(φ (s ω) ω).toENNReal` is $\varphi_s^+$. Without $\mu_{0-}>0$ the statement fails: if $\theta=0$ almost surely, $\varphi\equiv0$ is dually robust.
-- source:
--   Koh and Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.4, Lemma 4 (Necessity of limit) and its proof, pp. 55-57

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

theorem lemma4_limit_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hprior : 0 < M.prior) (φ : L.Lvl → Ω → EReal) (hφ : SolvesD_v2 S φ)
    (hninf : NoInfSubsidy S φ) (s : Ω → L.Lvl) (hs : IsStopLevel S.G s) (A : Set Ω)
    (hA : MeasurableSet[stopSigma S.G ℓbar] A) (hAs : ∀ ω ∈ A, ℓbar ω < s ω)
    (hpos : M.P A ≠ 0) :
    ∫⁻ ω in A, (φ (s ω) ω).toENNReal ∂M.P = ⊤ := by sorry

end RobustTechReg

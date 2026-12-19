-- Prove2me | Theorems.hex_e0.hex_9d.Thm_RobustTechReg_theorem3_cont_reach_flat_v2
-- name    : RobustTechReg.theorem3_cont_reach_flat_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:05:10.068979+00:00
-- url     : https://prove2.me/theorems/e09d51b7-6a35-533a-babe-f8ae2ec47fae
-- title:
--   Time-consistency, continuation case: $\varphi'_{\bar\ell}\le\varphi'_h$ when infinite subsidies are out of the principal's reach
-- statement:
--   This is a step in the proof that the adaptive sandbox is time-consistent upon continuing (Theorem 3). It is the conditional flatness property (conditional analogue of Lemma 5, the necessity of the option) for a deviation whose infinite subsidies cannot be reached with the principal's information.
--
--   Let $L$ be finite and $0<\mu_{0-}<1$. Assume the principal's optimal stopping problem over $\mathcal G$-stopping levels has an a.s. unique solution, and let $\bar\ell$ be its largest version. Let $\varphi^*$ be the adaptive sandbox induced by $\bar\ell$. Let $h$ be a $\mathcal G$-stopping level, and let $\varphi'\in\Phi$ be a mechanism whose continuation problems are well posed. Assume:
--
--   1. almost surely some level $l\ge h$ is not prohibited by $\varphi'$;
--   2. $\varphi'$ weakly conditionally dominates $\varphi^*$ at $h$ on the continuation event $\{\ell^*(\varphi^*,\mathcal F,U)>h\}$;
--   3. almost surely on $\{h<\bar\ell\}$, $\varphi'_{\bar\ell}<+\infty$ and $\varphi'_l=+\infty$ for every level $l>\bar\ell$;
--   4. no $\mathcal G$-stopping level $c\ge h$ with finite transfers a.s. ($\varphi'_c<+\infty$ a.s.) has $P(\varphi'_c=-\infty)>0$.
--
--   Then
--
--   $$
--   \varphi'_{\bar\ell}\le\varphi'_h\qquad\text{almost surely on }\{h<\bar\ell\}.
--   $$
--
--   Under assumption 4, an agent who learns more than the principal only on $\{h<\bar\ell\}$ cannot reach an infinite subsidy either. Against such agents the deviation behaves like a mechanism without infinite subsidies, so the option argument of the finite case applies: if $\bar\ell$ were strictly more expensive than $h$, an agent who would continue under the sandbox stops at $h$, which the principal strictly dislikes.
--
--   **Formalization Note** Infinite subsidies are the value $\bot$ of `EReal`; prohibited levels are $\top$. Weak conditional dominance is `CondWeakDom` with the event `contEvent`.
-- source:
--   Robust Technology Regulation, arXiv:2408.17398v2, Appendix A.6 (Proof of Theorem 3, 'time-consistent upon continuing', pp. 70-71, applying the arguments of Lemma 4 (hard limit), Lemma 5 (option, p. 58) and Lemma 9 / Corollary 2 (pp. 69-70) after level ℓ0)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_40.hex_e3.Def_RobustTechReg_TimeConsistent
import Definitions.hex_35.hex_38.Def_RobustTechReg_outcome_v2
import Definitions.hex_ef.hex_ee.Def_RobustTechReg_TimeConsistent_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem theorem3_cont_reach_flat_v2 {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}
    (S : Setting M L) (ℓbar : Ω → L.Lvl) (hℓbar : IsLBar S ℓbar) (huniq : UniquePrincipalOpt S)
    (hfin : L.carrier.Finite) (hp0 : 0 < M.prior) (hp1 : M.prior < 1) (h : Ω → L.Lvl)
    (hh : IsStopLevel S.G h) (φ : L.Lvl → Ω → EReal) (hφ : InPhi_v2 S φ)
    (hwp : ContWellPosed S φ)
    (hQ : M.P {ω | ∀ l : L.Lvl, h ω ≤ l → φ l ω = ⊤} = 0)
    (hW : CondWeakDom S (sandbox ℓbar) φ h (contEvent S (sandbox ℓbar) h))
    (hstr : ∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≠ ⊤ ∧ ∀ l : L.Lvl, ℓbar ω < l → φ l ω = ⊤)
    (hN : ∀ c : Ω → L.Lvl, IsStopLevel S.G c → (∀ᵐ ω ∂M.P, h ω ≤ c ω) →
      (∀ᵐ ω ∂M.P, φ (c ω) ω ≠ ⊤) → M.P {ω | φ (c ω) ω = ⊥} = 0) :
    ∀ᵐ ω ∂M.P, h ω < ℓbar ω → φ (ℓbar ω) ω ≤ φ (h ω) ω := by sorry
end RobustTechReg
